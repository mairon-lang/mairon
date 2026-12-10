//! Sufficient integer proofs over resolved source, including effectful
//! functions. Inconclusive intervals and offsets keep their Forge obligations.
use crate::{
    check::{
        native::{Arithmetic, Comparison},
        typed::{Body, Contract, End, Instruction, Term, TermKind, TypedProject},
        Type,
    },
    council::interval::{domain, Domain, Range, WORD},
    lexer::Token,
    Diagnostic,
};
use std::collections::{HashMap, HashSet};

#[derive(serde::Serialize)]
struct Obligation {
    function: usize,
    offset: usize,
    kind: &'static str,
}

#[derive(Default, serde::Serialize)]
pub(crate) struct Coverage {
    proved: Vec<Obligation>,
    forge_checked: Vec<Obligation>,
    trusted_returns: Vec<Obligation>,
}

type Locals = HashMap<usize, Word>;

/// A checked word may also equal one immutable local value plus an offset.
/// A missing origin denotes a constant; a missing offset denotes a range only.
#[derive(Clone, Copy)]
struct Offset {
    origin: Option<usize>,
    delta: i64,
}

impl Offset {
    fn arithmetic(self, op: Arithmetic, right: Self) -> Option<Self> {
        let origin = match (op, self.origin, right.origin) {
            (Arithmetic::Add, None, origin)
            | (Arithmetic::Add | Arithmetic::Subtract, origin, None) => origin,
            (Arithmetic::Subtract, left, right) if left == right => None,
            _ => return None,
        };
        let delta = match op {
            Arithmetic::Add => self.delta.checked_add(right.delta)?,
            Arithmetic::Subtract => self.delta.checked_sub(right.delta)?,
            _ => return None,
        };
        Some(Self { origin, delta })
    }
}

#[derive(Clone, Copy)]
struct Word {
    range: Range,
    offset: Option<Offset>,
}

impl Word {
    fn ranged(range: Range) -> Self {
        Self {
            range,
            offset: None,
        }
    }

    fn literal(value: u16) -> Self {
        Self {
            range: Range::literal(value),
            offset: Some(Offset {
                origin: None,
                delta: value.into(),
            }),
        }
    }

    fn bound_to(mut self, id: usize) -> Self {
        self.offset.get_or_insert(Offset {
            origin: Some(id),
            delta: 0,
        });
        self
    }

    fn arithmetic(self, op: Arithmetic, right: Self) -> Option<Self> {
        let offset = self
            .offset
            .and_then(|left| left.arithmetic(op, right.offset?));
        let range = match offset {
            Some(Offset {
                origin: None,
                delta,
            }) => Range::literal(u16::try_from(delta).ok()?),
            _ => self.range.arithmetic(op, right.range)?,
        };
        Some(Self { range, offset })
    }
}

pub(crate) fn check(ir: &TypedProject<'_>) -> Result<Coverage, Diagnostic> {
    let domains = ir
        .refinements
        .iter()
        .map(|(_, ty)| {
            if ty.base.text != "u16" || ty.conditions.is_empty() {
                return Err(ty
                    .name
                    .error("Council numeric replay: invalid refinement declaration"));
            }
            let domain = domain(ty).ok_or_else(|| {
                ty.name
                    .error("Council numeric replay: empty refinement domain")
            })?;
            Ok((ty.name.offset, domain))
        })
        .collect::<Result<_, Diagnostic>>()?;
    let mut replay = Replay {
        ir,
        domains,
        established_returns: HashSet::new(),
        coverage: Coverage::default(),
    };
    let mut order: Vec<_> = ir.functions.iter().collect();
    order.sort_unstable_by_key(|f| std::cmp::Reverse(ir.bounds[&f.contract.name.offset].0));
    for f in order {
        let c = &f.contract;
        let mut locals = c
            .parameters
            .iter()
            .filter_map(|(p, _)| {
                let id = p.name.offset;
                replay
                    .start_range(p.ty)
                    .map(|range| (id, Word::ranged(range).bound_to(id)))
            })
            .collect();
        let fallback_before = replay.coverage.forge_checked.len();
        let trusted_before = replay.coverage.trusted_returns.len();
        replay.block(&f.body, c, &mut locals);
        if replay.coverage.forge_checked.len() == fallback_before
            && replay.coverage.trusted_returns.len() == trusted_before
        {
            replay.established_returns.insert(c.name.offset);
        }
    }
    Ok(replay.coverage)
}

struct Replay<'a, 'r> {
    ir: &'r TypedProject<'a>,
    domains: HashMap<usize, Domain>,
    established_returns: HashSet<usize>,
    coverage: Coverage,
}

impl Replay<'_, '_> {
    fn start_range(&self, ty: Type<'_>) -> Option<Range> {
        match ty {
            Type::Integer(None) => Some(WORD),
            Type::Integer(Some(ty)) => Some(self.domains[&ty.name.offset].range),
            _ => None,
        }
    }

    fn note(&mut self, c: &Contract<'_>, site: Token<'_>, kind: &'static str, proved: bool) {
        let entry = Obligation {
            function: c.name.offset,
            offset: site.offset,
            kind,
        };
        if proved {
            self.coverage.proved.push(entry);
        } else {
            self.coverage.forge_checked.push(entry);
        }
    }

    fn contract(
        &mut self,
        c: &Contract<'_>,
        site: Token<'_>,
        kind: &'static str,
        expect: Type<'_>,
        word: Option<Word>,
    ) -> bool {
        let proved = match expect {
            Type::Integer(None) => word.is_some(),
            Type::Integer(Some(ty)) => {
                word.is_some_and(|w| self.domains[&ty.name.offset].contains(w.range))
            }
            _ => return true,
        };
        self.note(c, site, kind, proved);
        proved
    }

    fn term(&mut self, term: &Term<'_>, c: &Contract<'_>, locals: &Locals) -> Option<Word> {
        match &term.kind {
            TermKind::Word(value) => Some(Word::literal(*value)),
            TermKind::Bool(_) | TermKind::Borrow(..) => None,
            TermKind::Read(local) => locals.get(&local.declaration.name.offset).copied(),
            TermKind::Compare(_, left, right) => {
                self.term(left, c, locals);
                self.term(right, c, locals);
                None
            }
            TermKind::Acquire(inner) => {
                self.term(inner, c, locals);
                None
            }
            TermKind::Wrap(inner) => {
                let word = self.term(inner, c, locals);
                if matches!(inner.ty, Type::Integer(_)) {
                    self.contract(
                        c,
                        inner.site,
                        "protected_constructor",
                        Type::Integer(None),
                        word,
                    );
                }
                None
            }
            TermKind::Arithmetic(op, left, right) => {
                let a = self.term(left, c, locals);
                let b = self.term(right, c, locals);
                let result = a.zip(b).and_then(|(a, b)| a.arithmetic(*op, b));
                self.note(c, term.site, "arithmetic", result.is_some());
                result
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                let callee = &self.ir.functions[*target].contract;
                let mut covered = true;
                for (arg, (parameter, _)) in arguments.iter().zip(&callee.parameters) {
                    let word = self.term(arg, c, locals);
                    covered &= self.contract(c, arg.site, "argument", parameter.ty, word);
                }
                // Independent downstream proofs may only use a named
                // postcondition when its callee and this call both proved it.
                match callee.result {
                    Type::Integer(_)
                        if covered && self.established_returns.contains(&callee.name.offset) =>
                    {
                        self.start_range(callee.result).map(Word::ranged)
                    }
                    Type::Integer(_) if covered => Some(Word::ranged(WORD)),
                    _ => None,
                }
            }
        }
    }

    fn block(&mut self, body: &Body<'_>, c: &Contract<'_>, locals: &mut Locals) {
        for statement in &body.statements {
            if let Instruction::Bind(binding, value) = statement {
                if let Some(word) = self.term(value, c, locals) {
                    let id = binding.name.offset;
                    locals.insert(id, word.bound_to(id));
                }
            }
        }
        match &body.exit {
            End::Return { value, trusted } => {
                let word = self.term(value, c, locals);
                if let Some(site) = trusted {
                    self.coverage.trusted_returns.push(Obligation {
                        function: c.name.offset,
                        offset: site.offset,
                        kind: "return",
                    });
                    if matches!(c.result, Type::Integer(_)) {
                        self.contract(c, value.site, "return_word", Type::Integer(None), word);
                    }
                } else {
                    self.contract(c, value.site, "return", c.result, word);
                }
            }
            End::Open {
                success, failure, ..
            } => {
                self.block(success, c, locals);
                self.block(failure, c, locals);
            }
            End::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => {
                self.branches(
                    [yes, no],
                    c,
                    locals,
                    Some((local.declaration.name.offset, *comparison, *bound)),
                );
            }
            End::When { condition, yes, no } => {
                self.term(condition, c, locals);
                let guard = match &condition.kind {
                    TermKind::Compare(op, left, right) => match (&left.kind, &right.kind) {
                        (TermKind::Read(l), TermKind::Word(k)) => {
                            Some((l.declaration.name.offset, *op, (*k).into()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                self.branches([yes, no], c, locals, guard);
            }
        }
        for statement in &body.statements {
            if let Instruction::Bind(binding, _) = statement {
                locals.remove(&binding.name.offset);
            }
        }
    }

    fn branches(
        &mut self,
        arms: [&Body<'_>; 2],
        c: &Contract<'_>,
        locals: &mut Locals,
        guard: Option<(usize, Comparison, u64)>,
    ) {
        let narrowed = guard.and_then(|(id, op, k)| locals.get(&id).map(|&r| (id, op, k, r)));
        for (arm, outcome) in arms.into_iter().zip([true, false]) {
            if let Some((id, op, k, original)) = narrowed {
                // Infeasible branches keep their original range for coverage.
                // This rule makes no separate claim of dead-code proof.
                let range = original
                    .range
                    .branch(op, k, outcome)
                    .unwrap_or(original.range);
                locals.insert(id, Word { range, ..original });
            }
            self.block(arm, c, locals);
        }
        if let Some((id, _, _, original)) = narrowed {
            locals.insert(id, original);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offsets_require_the_same_evaluated_origin_and_checked_operands() {
        let text = "
            type BelowMax = u16 where itself < 65535
            function id(n:u16) -> u16 { return n }
            function separate(a:u16, b:u16) -> u16 { return a - b }
            function overflow(n:u16) -> u16 { return (n + 1) - (n + 1) }
            function underflow(n:BelowMax) -> u16 { return n - (n + 1) }
            function calls(a:u16, b:u16) -> u16 { return id(a) - id(b) }
            function reuse(n:u16) -> u16 { bind a to id(n) return a - a }";
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        let coverage = check(&ir).unwrap();
        for expression in ["- b", "- (n + 1)", "- id(b)"] {
            let sites: Vec<_> = text
                .match_indices(expression)
                .map(|(offset, _)| offset)
                .collect();
            assert!(!sites.is_empty());
            for site in sites {
                assert!(
                    coverage
                        .forge_checked
                        .iter()
                        .any(|entry| { entry.offset == site && entry.kind == "arithmetic" }),
                    "{expression} at {site}"
                );
            }
        }
        assert!(coverage.proved.iter().any(|entry| {
            entry.offset == text.find("- a").unwrap() && entry.kind == "arithmetic"
        }));
    }

    #[test]
    fn refuses_to_reuse_a_named_postcondition_from_shadow() {
        let text = "
            type Positive = u16 where itself > 0
            function assume(n:u16) -> Positive ! {Shadow} { shadow { return n } }
            function use(n:u16) -> u16 ! {Shadow} { return 7 / assume(n) }";
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        // Coverage on this fixture does not grant authorization. Normal
        // source admission establishes that separately before replay.
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        let coverage = check(&ir).unwrap();
        assert_eq!(coverage.trusted_returns.len(), 1);
        assert!(coverage.forge_checked.iter().any(|entry| {
            entry.offset == text.find("/ assume").unwrap() && entry.kind == "arithmetic"
        }));
    }
}
