//! Sufficient integer proofs over resolved source, including effectful
//! functions. Inconclusive ranges and comparisons keep their Forge obligations.
use crate::{
    check::{
        native::{Arithmetic, Comparison, IntRep, NumFamily},
        typed::{Body, Contract, End, Instruction, Term, TermKind, TypedProject},
        Type,
    },
    council::interval::{domain, Domain, Range, ValueFacts},
    lexer::Token,
    Diagnostic,
};
use std::collections::{HashMap, HashSet};

mod identities;
mod relations;
mod residues;
use identities::ArithmeticOrigins;
use relations::Relations;
use residues::Residue;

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
    #[serde(skip)]
    inferred_returns: HashMap<usize, crate::check::native::Bounds>,
    #[serde(skip)]
    unproved_binding: Option<Diagnostic>,
}

impl Coverage {
    pub(crate) fn inferred_returns(&self) -> &HashMap<usize, crate::check::native::Bounds> {
        &self.inferred_returns
    }

    pub(crate) fn require_binding_proofs(&mut self) -> Result<(), Diagnostic> {
        self.unproved_binding.take().map_or(Ok(()), Err)
    }
}

type Locals = ValueFacts<Word>;

#[derive(Clone, Copy)]
enum Guard {
    Literal(usize, Comparison, i128),
    Difference(Difference, Comparison),
}

/// A mathematical difference between two distinct word origins, adjusted by
/// a constant. Each operand has previously been checked as a word.
#[derive(Clone, Copy)]
struct Difference {
    origins: (Origin, Origin),
    delta: i64,
}

impl Difference {
    fn between(left: Word, right: Word) -> Option<Self> {
        let (left, right) = (left.offset?, right.offset?);
        let origins = (left.origin?, right.origin?);
        (origins.0 != origins.1).then_some(Self {
            origins,
            delta: left.delta.checked_sub(right.delta)?,
        })
    }
}

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Origin {
    Local(usize),
    Arithmetic(usize),
}

/// A checked word may also equal an immutable word origin plus an offset.
/// A missing origin denotes a constant. Without an offset, the word carries
/// only its range and residue.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Offset {
    origin: Option<Origin>,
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
    family: NumFamily,
    range: Range,
    offset: Option<Offset>,
    residue: Residue,
    contract: Option<usize>,
    excluded: Option<i128>,
}

impl Word {
    fn ranged(family: NumFamily, range: Range) -> Self {
        Self {
            family,
            range,
            offset: None,
            residue: range.singleton().map_or(Residue::ANY, Residue::literal),
            contract: None,
            excluded: None,
        }
    }

    fn literal(family: NumFamily, value: i128) -> Self {
        Self {
            family,
            range: Range::literal(value),
            offset: i64::try_from(value).ok().map(|delta| Offset {
                origin: None,
                delta,
            }),
            residue: Residue::literal(value),
            contract: None,
            excluded: None,
        }
    }

    fn with_origin(mut self, origin: Origin) -> Self {
        self.offset.get_or_insert(Offset {
            origin: Some(origin),
            delta: 0,
        });
        self
    }

    fn negate(self) -> Option<Self> {
        if self.family != NumFamily::Integer {
            return None;
        }
        let range = self.range.negate()?;
        let offset = match self.offset {
            Some(Offset {
                origin: None,
                delta,
            }) => delta.checked_neg().map(|delta| Offset {
                origin: None,
                delta,
            }),
            _ => None,
        };
        Some(Self {
            family: NumFamily::Integer,
            range,
            offset,
            residue: range
                .singleton()
                .map_or_else(|| self.residue.negate(), Residue::literal),
            contract: None,
            excluded: None,
        })
    }

    fn arithmetic(self, op: Arithmetic, right: Self, relations: &mut Relations) -> Option<Self> {
        if self.family != right.family {
            return None;
        }
        let family = self.family;
        let offset = self
            .offset
            .and_then(|left| left.arithmetic(op, right.offset?));
        let range = match offset {
            Some(Offset {
                origin: None,
                delta,
            }) => {
                let v = i128::from(delta);
                if family == NumFamily::Natural && v < 0 {
                    return None;
                }
                let r = Range::literal(v);
                r.fits_native().then_some(r)?
            }
            _ if matches!(op, Arithmetic::Subtract) => {
                let bounds = Difference::between(self, right)
                    .map(|difference| {
                        let r = relations.bounds(difference);
                        i128::from(*r.start())..=i128::from(*r.end())
                    })
                    .unwrap_or(i128::MIN..=i128::MAX);
                self.range.subtract(right.range, bounds, family)?
            }
            _ => self.range.arithmetic(op, right.range, family)?,
        };
        let residue = range.singleton().map_or_else(
            || {
                let alias_delta = self.offset.zip(right.offset).and_then(|(left, right)| {
                    if left.origin.is_some() && left.origin == right.origin {
                        right.delta.checked_sub(left.delta)
                    } else {
                        None
                    }
                });
                self.residue.arithmetic(op, right.residue, alias_delta)
            },
            Residue::literal,
        );
        Some(Self {
            family,
            range,
            offset,
            residue,
            contract: None,
            excluded: None,
        })
    }
}

pub(crate) fn check(ir: &TypedProject<'_>) -> Result<Coverage, Diagnostic> {
    let mut domains = HashMap::new();
    for (_, ty) in &ir.refinements {
        if NumFamily::from_name(ty.base.text).is_none() || ty.conditions.is_empty() {
            return Err(ty
                .name
                .error("Council numeric replay: invalid refinement declaration"));
        }
        if let Some(d) = domain(ty) {
            domains.insert(ty.name.offset, d);
        }
    }
    let mut replay = Replay {
        ir,
        domains,
        established_returns: HashSet::new(),
        inferred_returns: HashMap::new(),
        relations: Relations::default(),
        arithmetic_origins: ArithmeticOrigins::default(),
        coverage: Coverage::default(),
    };
    let mut order: Vec<_> = ir.functions.iter().collect();
    order.sort_unstable_by_key(|f| std::cmp::Reverse(ir.bounds[&f.contract.name.offset].0));
    for f in order {
        let c = &f.contract;
        let mut locals = Locals::default();
        for (p, _) in &c.parameters {
            let id = p.name.offset;
            if let Type::Num(family, Some(refinement)) = p.ty {
                if let Some(word) = replay.refined_word(family, refinement.name.offset) {
                    locals.define(id, None, word.with_origin(Origin::Local(id)));
                }
            }
        }
        let fallback_before = replay.coverage.forge_checked.len();
        let trusted_before = replay.coverage.trusted_returns.len();
        let mut ret_range = None;
        replay.block(&f.body, c, &mut locals, &mut ret_range);
        if replay.coverage.forge_checked.len() == fallback_before
            && replay.coverage.trusted_returns.len() == trusted_before
        {
            replay.established_returns.insert(c.name.offset);
            if let Some(r) = ret_range {
                replay.inferred_returns.insert(c.name.offset, r);
                replay
                    .coverage
                    .inferred_returns
                    .insert(c.name.offset, r.bounds());
            }
        }
    }
    Ok(replay.coverage)
}

struct Replay<'a, 'r> {
    ir: &'r TypedProject<'a>,
    domains: HashMap<usize, Domain>,
    established_returns: HashSet<usize>,
    inferred_returns: HashMap<usize, Range>,
    relations: Relations,
    arithmetic_origins: ArithmeticOrigins,
    coverage: Coverage,
}

impl Replay<'_, '_> {
    fn arithmetic(&mut self, op: Arithmetic, left: Word, right: Word) -> Option<Word> {
        let mut result = left.arithmetic(op, right, &mut self.relations)?;
        if let (None, Some(left_off), Some(right_off)) = (result.offset, left.offset, right.offset)
        {
            if let Some(exact) = self
                .arithmetic_origins
                .exact_division(op, left_off, right_off)
            {
                if exact.origin.is_none() {
                    let v = i128::from(exact.delta);
                    if result.family == NumFamily::Natural && v < 0 {
                        return None;
                    }
                    return IntRep::for_bounds(crate::check::native::Bounds::singleton(v))
                        .map(|_| Word::literal(result.family, v));
                }
                result.offset = Some(exact);
            } else {
                result =
                    result.with_origin(self.arithmetic_origins.origin(op, left_off, right_off));
            }
        }
        Some(result)
    }

    fn refined_word(&self, family: NumFamily, contract: usize) -> Option<Word> {
        let domain = self.domains.get(&contract)?;
        Some(Word {
            contract: Some(contract),
            ..Word::ranged(family, domain.range)
        })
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
            Type::Num(family, None) => {
                word.is_some_and(|w| w.family == family && w.range.fits_native())
            }
            Type::Num(family, Some(ty)) => word.is_some_and(|w| {
                w.family == family
                    && self.domains.get(&ty.name.offset).is_some_and(|d| {
                        d.contains_where(w.range, |k| {
                            w.excluded != Some(k)
                                && w.residue.allows(k)
                                && w.contract.is_none_or(|id| self.domains[&id].permits(k))
                        })
                    })
            }),
            _ => return true,
        };
        self.note(c, site, kind, proved);
        proved
    }

    fn term(&mut self, term: &Term<'_>, c: &Contract<'_>, locals: &Locals) -> Option<Word> {
        match &term.kind {
            TermKind::Literal(value) => {
                let family = match term.ty {
                    Type::Num(f, _) => f,
                    _ => NumFamily::Natural,
                };
                Some(Word::literal(family, *value))
            }
            TermKind::Negate(inner) => {
                let val = self.term(inner, c, locals);
                let result = val.and_then(Word::negate);
                self.note(c, term.site, "arithmetic", result.is_some());
                result
            }
            TermKind::Bool(_) | TermKind::Unit | TermKind::Borrow(..) => None,
            TermKind::Read(local) => locals.get(&local.version).copied(),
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
                if let Type::Num(family, _) = inner.ty {
                    self.contract(
                        c,
                        inner.site,
                        "protected_constructor",
                        Type::Num(family, None),
                        word,
                    );
                }
                None
            }
            TermKind::Arithmetic(op, left, right) => {
                let a = self.term(left, c, locals);
                let b = self.term(right, c, locals);
                let result = a.zip(b).and_then(|(a, b)| self.arithmetic(*op, a, b));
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
                match callee.result {
                    Type::Num(family, Some(ty))
                        if covered && self.established_returns.contains(&callee.name.offset) =>
                    {
                        self.refined_word(family, ty.name.offset)
                    }
                    Type::Num(family, None)
                        if covered && self.established_returns.contains(&callee.name.offset) =>
                    {
                        self.inferred_returns
                            .get(&callee.name.offset)
                            .map(|&r| Word::ranged(family, r))
                    }
                    _ => None,
                }
            }
        }
    }

    fn guard(&mut self, condition: &Term<'_>, c: &Contract<'_>, locals: &Locals) -> Option<Guard> {
        let TermKind::Compare(op, left, right) = &condition.kind else {
            self.term(condition, c, locals);
            return None;
        };
        let a = self.term(left, c, locals);
        let b = self.term(right, c, locals);
        match (&left.kind, &right.kind) {
            (TermKind::Read(l), TermKind::Literal(k)) => Some(Guard::Literal(l.version, *op, *k)),
            _ => Some(Guard::Difference(Difference::between(a?, b?)?, *op)),
        }
    }

    fn induction(
        &mut self,
        condition: &Term,
        body: &Body,
        strides: &[Option<i128>],
        stop: Option<crate::parser::Stop>,
        c: &Contract,
        locals: &mut Locals,
    ) -> Option<(Range, Locals)> {
        let TermKind::Compare(op, left, right) = &condition.kind else {
            return None;
        };
        let TermKind::Read(driver) = left.kind else {
            return None;
        };
        let initial = locals.get(&driver.version)?.range;
        let limit = match right.kind {
            TermKind::Literal(n) => Range::literal(n),
            TermKind::Read(limit) if !limit.declaration.writable => {
                locals.get(&limit.version)?.range
            }
            _ => return None,
        };
        if !limit.fits_native() || body.statements.len() != strides.len() {
            return None;
        }
        let mut updates = Vec::new();
        let mut seen = HashSet::new();
        let mut step = None;
        let mut driver_output = None;
        for (index, (statement, &stride)) in body.statements.iter().zip(strides).enumerate() {
            let Instruction::Set(target, value) = statement else {
                return None;
            };
            let TermKind::Arithmetic(operation, lhs, rhs) = &value.kind else {
                return None;
            };
            let TermKind::Read(input) = &lhs.kind else {
                return None;
            };
            if input.version != target.version || !seen.insert(target.declaration.name.offset) {
                return None;
            }
            if index + 1 == strides.len() && stop.is_some_and(|s| s.skips()) {
                if stride.is_some()
                    || *operation != Arithmetic::Add
                    || *op != Comparison::Less
                    || !matches!(rhs.kind,TermKind::Read(x) if Some(x.version)==driver_output)
                {
                    return None;
                }
                updates.push((target, None, false));
                continue;
            }
            let stride = stride?;
            let TermKind::Literal(n) = &rhs.kind else {
                return None;
            };
            if !Range::literal(*n).fits_native()
                || match operation {
                    Arithmetic::Add => *n != stride,
                    Arithmetic::Subtract => n.checked_neg() != Some(stride),
                    _ => true,
                }
            {
                return None;
            }
            let controls = input.version == driver.version;
            if controls {
                step = Some(stride);
                driver_output = Some(target.site.offset);
            }
            updates.push((target, Some(stride), controls));
        }
        let progress = crate::council::interval::Progress::verify(initial, *op, limit, step?)?;
        let mut invariant = locals.clone();
        let mut driver_range = None;
        for (target, stride, controls) in updates {
            let word = *locals.get(&target.version)?;
            let (header, exit) = match stride {
                Some(d) => progress.bounds(word.range, d, controls, word.family)?,
                None => progress.accumulation(word.range, word.family)?,
            };
            if controls {
                crate::check::native::compare_strategy(header.bounds(), limit.bounds())?;
                driver_range = Some(header);
                if let Some(stop) = stop {
                    if word.family == NumFamily::Natural && stop.bound < 0
                        || (stop.returns()
                            && !matches!(c.result,Type::Num(f,None) if f==word.family))
                    {
                        return None;
                    }
                    crate::check::native::compare_strategy(
                        header.bounds(),
                        crate::check::native::Bounds::singleton(stop.bound),
                    )?;
                }
            }
            if !self.contract(
                c,
                target.site,
                "loop assignment",
                target.declaration.ty,
                Some(Word::ranged(word.family, header)),
            ) {
                return None;
            }
            let id = target.site.offset;
            let current = Word::ranged(word.family, header).with_origin(Origin::Local(id));
            invariant.define(id, None, current);
            invariant.define(target.version, Some(id), current);
            locals.define(
                id,
                None,
                Word::ranged(
                    word.family,
                    if stop.is_some_and(|s| !s.returns() && !s.skips()) {
                        header
                    } else {
                        exit
                    },
                )
                .with_origin(Origin::Local(id)),
            );
        }
        Some((driver_range?, invariant))
    }

    fn block(
        &mut self,
        body: &Body<'_>,
        c: &Contract<'_>,
        locals: &mut Locals,
        ret_range: &mut Option<Range>,
    ) -> bool {
        for statement in &body.statements {
            let (id, binding, value, obligation) = match statement {
                Instruction::Bind(binding, value) => (
                    binding.name.offset,
                    *binding,
                    value,
                    binding.annotation.map(|_| (binding.name, "binding")),
                ),
                Instruction::Set(target, value) => (
                    target.site.offset,
                    target.declaration,
                    value,
                    Some((target.site, "assignment")),
                ),
                Instruction::Loop {
                    site,
                    condition,
                    body,
                    strides,
                    prefix,
                    stop,
                } => {
                    if let Some((driver, mut invariant)) =
                        self.induction(condition, body, strides, *stop, c, locals)
                    {
                        if let Some(prefix) = prefix {
                            self.block(prefix, c, &mut invariant, ret_range);
                        }
                        if stop.is_some_and(|s| s.returns()) {
                            *ret_range = Some(ret_range.map_or(driver, |r| r.join(driver)));
                        }
                    } else {
                        self.coverage.unproved_binding.get_or_insert_with(|| site.property("F1105","bounds","cannot establish finite inductive bounds or preserve the loop binding contracts"));
                        return false;
                    }
                    continue;
                }
                Instruction::Close { .. } => continue,
                Instruction::Branch {
                    site,
                    branch,
                    joins,
                } => {
                    let edges = self.branch(branch, c, locals, ret_range);
                    match &edges {
                        [None, None] => return false,
                        [Some(edge), None] | [None, Some(edge)] => locals.retain_refinements(edge),
                        _ => {}
                    }
                    for join in joins {
                        let Some(family) = join.family else { continue };
                        let mut range: Option<Range> = None;
                        let mut known = true;
                        for (edge, incoming) in edges.iter().zip(join.incoming) {
                            let Some(edge) = edge else { continue };
                            match incoming.and_then(|id| edge.get(&id)) {
                                Some(word) if word.family == family => {
                                    range = Some(range.map_or(word.range, |r| r.join(word.range)));
                                }
                                _ => known = false,
                            }
                        }
                        if let Some(range) = range.filter(|range| known && range.fits_native()) {
                            let word = Word::ranged(family, range)
                                .with_origin(Origin::Local(join.version));
                            let word = Word {
                                contract: edges
                                    .iter()
                                    .zip(join.incoming)
                                    .filter_map(|(edge, version)| {
                                        edge.as_ref().map(|edge| {
                                            version
                                                .and_then(|id| edge.get(&id))
                                                .and_then(|word| word.contract)
                                        })
                                    })
                                    .reduce(|left, right| if left == right { left } else { None })
                                    .flatten(),
                                ..word
                            };
                            locals.define(join.version, None, word);
                        } else if self.coverage.unproved_binding.is_none() {
                            self.coverage.unproved_binding = Some(site.property(
                                "F1105",
                                "bounds",
                                "Council cannot independently establish a finite numerical domain for a joined binding",
                            ));
                        }
                    }
                    continue;
                }
            };
            let before = self.coverage.forge_checked.len();
            let word = self.term(value, c, locals);
            if let Some((site, kind)) = obligation {
                let contract = self.contract(c, site, kind, binding.ty, word);
                if (!contract || before != self.coverage.forge_checked.len())
                    && self.coverage.unproved_binding.is_none()
                {
                    self.coverage.unproved_binding = Some(site.property(
                        "F1105",
                        "bounds",
                        format!(
                            "Council cannot independently establish finite bounds, arithmetic safety or the declared contract for {kind} '{}'",
                            site.text
                        ),
                    ));
                }
            }
            if let Some(word) = word {
                let source = match value.kind {
                    TermKind::Read(local) => Some(local.version),
                    _ => None,
                };
                locals.define(id, source, word.with_origin(Origin::Local(id)));
            }
        }
        match &body.exit {
            End::Cycle {
                site,
                body,
                input,
                output,
                invariant,
                ..
            } => {
                let mut header = locals.clone();
                let initialized = match (invariant, locals.get(&input.version)) {
                    (None, None) => matches!(input.declaration.ty, Type::Bool),
                    (Some(b), Some(word)) => {
                        let r = Range::from_bounds(*b);
                        header.define(input.version, None, Word::ranged(word.family, r));
                        r.fits_native()
                            && r.join(word.range) == r
                            && (word.family != NumFamily::Natural || r.0 >= 0)
                    }
                    _ => false,
                };
                let valid = initialized
                    && self.block(body, c, &mut header, ret_range)
                    && match (invariant, header.get(output)) {
                        (None, None) => true,
                        (Some(b), Some(w)) => {
                            Range::from_bounds(*b).join(w.range) == Range::from_bounds(*b)
                        }
                        _ => false,
                    };
                if !valid {
                    self.coverage.unproved_binding.get_or_insert_with(|| {
                        site.property(
                            "F1105",
                            "bounds",
                            "cycle initialization or backedge escapes its inductive domain",
                        )
                    });
                }
                return false;
            }
            End::Repeat(_) => return false,
            End::Fallthrough { .. } => return true,
            End::Return { value, trusted } => {
                let word = self.term(value, c, locals);
                if let Some(w) = word {
                    *ret_range = Some(ret_range.map_or(w.range, |r| r.join(w.range)));
                }
                if let Some(site) = trusted {
                    self.coverage.trusted_returns.push(Obligation {
                        function: c.name.offset,
                        offset: site.offset,
                        kind: "return",
                    });
                    if let Type::Num(family, _) = c.result {
                        self.contract(c, value.site, "return_word", Type::Num(family, None), word);
                    }
                } else {
                    self.contract(c, value.site, "return", c.result, word);
                }
            }
            branch => {
                self.branch(branch, c, locals, ret_range);
            }
        }
        false
    }

    fn branch(
        &mut self,
        branch: &End<'_>,
        c: &Contract<'_>,
        locals: &Locals,
        ret_range: &mut Option<Range>,
    ) -> [Option<Locals>; 2] {
        let Some(arms) = branch.arms() else {
            return [None, None];
        };
        let guard = match branch {
            End::If {
                local,
                comparison,
                bound,
                ..
            } => Some(Guard::Literal(local.version, *comparison, *bound)),
            End::When { condition, .. } => self.guard(condition, c, locals),
            _ => None,
        };
        let narrowed = match guard {
            Some(Guard::Literal(id, op, k)) => locals.get(&id).map(|&w| (id, op, k, w)),
            _ => None,
        };
        let mut edges = [None, None];
        for (index, arm) in arms.into_iter().enumerate() {
            let outcome = index == 0;
            let mut locals = locals.clone();
            if let Some((id, op, k, original)) = narrowed {
                let range = original
                    .range
                    .branch(op, k, outcome)
                    .unwrap_or(original.range);
                let residue = range.singleton().map_or(original.residue, Residue::literal);
                let comparison = if outcome { op } else { op.negated() };
                let excluded = if comparison == Comparison::Unequal {
                    Some(k)
                } else {
                    original.excluded
                };
                *locals.get_mut(&id).unwrap() = Word {
                    range,
                    residue,
                    excluded,
                    ..original
                };
            }
            let outer = self.relations.len();
            if let Some(Guard::Difference(difference, op)) = guard {
                let op = if outcome { op } else { op.negated() };
                self.relations.assume(difference, op);
            }
            if self.block(arm, c, &mut locals, ret_range)
                && branch.literal_arm().is_none_or(|taken| taken == index)
            {
                edges[index] = Some(locals);
            }
            self.relations.restore(outer);
        }
        edges
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn replay(text: &str) -> Coverage {
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        // Coverage on these fixtures does not grant authorization or replace
        // the other source checks that run before numeric replay.
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        check(&ir).unwrap()
    }

    #[test]
    fn comparison_facts_stay_with_their_operands_and_arm() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            function sibling(a:MaxU64, b:MaxU64) -> natural {
                if a >= b { return a - b } else { return a - b }
            }
            function distinct(a:MaxU64, b:MaxU64, c:MaxU64) -> natural {
                if a >= b { return a - c } else { return 0 }
            }
            function unchecked(a:MaxU64, b:MaxU64) -> natural {
                if a + 1 <= b { return b - a } else { return 0 }
            }";
        let coverage = replay(text);
        let has = |entries: &[Obligation], offset| {
            entries
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic")
        };
        assert!(has(&coverage.proved, text.find("- b").unwrap()));
        for site in [text.rfind("- b"), text.find("- c"), text.find("- a")] {
            let site = site.unwrap();
            assert!(has(&coverage.forge_checked, site));
            assert!(!has(&coverage.proved, site));
        }
    }

    #[test]
    fn chained_bounds_do_not_escape_or_turn_disequality_into_order() {
        let text = "
            type Word = natural where itself <= 65535
            function sibling(a:Word, b:Word, c:Word) -> natural {
                if a >= b {
                    if b >= c { return a - c } else { return a - c }
                } else { return 0 }
            }
            function unordered(x:Word, y:Word, z:Word) -> natural {
                if x >= y {
                    if y != z { return x - z } else { return 0 }
                } else { return 0 }
            }
            function contradictory(p:Word, q:Word, r:Word) -> natural {
                if p >= q {
                    if q >= r {
                        if r > p { return p - r } else { return 0 }
                    } else { return 0 }
                } else { return 0 }
            }";
        let coverage = replay(text);
        let has = |entries: &[Obligation], offset| {
            entries
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic")
        };
        assert!(has(&coverage.proved, text.find("- c").unwrap()));
        for site in [text.rfind("- c"), text.find("- z"), text.find("- r")] {
            let site = site.unwrap();
            assert!(has(&coverage.forge_checked, site));
            assert!(!has(&coverage.proved, site));
        }
    }

    #[test]
    fn residue_coverage_requires_the_correct_class_and_safe_intermediates() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            type EvenSample = natural where itself <= 5 && itself != 1 && itself != 3 && itself != 5
            function independent(n:MaxU64, m:MaxU64) -> EvenSample {
                bind a to n % 3
                bind b to m % 3
                return a + b
            }
            function shifted(n:MaxU64) -> EvenSample {
                bind a to n % 3
                bind b to a + 1
                return a + b
            }
            function divide(n:MaxU64) -> EvenSample { return (n % 3) * 2 / 2 }
            function overflow(n:MaxU64) -> EvenSample { return (n + n) - (n + n) }";
        let coverage = replay(text);
        for expression in ["+ b", "/ 2", "- (n + n)"] {
            for (offset, _) in text.match_indices(expression) {
                assert!(coverage
                    .forge_checked
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "return" }));
                assert!(!coverage
                    .proved
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "return" }));
            }
        }
    }

    #[test]
    fn repeated_arithmetic_requires_the_same_operator_and_checked_inputs() {
        let text = "
            type Word = natural where itself <= 65535
            function operands(a:Word, b:Word) -> natural { return (a % 3) - (b % 3) }
            function operator(n:Word) -> natural { return (n % 3) - (n / 3) }
            function unchecked(n:Word, d:Word) -> natural { return (n % d) - (n % d) }
            function source_value(n:Word) -> natural { return n % 3 }
            function calls(n:Word) -> natural { return source_value(n) - source_value(n) }";
        let coverage = replay(text);
        let sites = ["- (b", "- (n /", "- (n % d)", "% d", "- source_value"];
        for site in sites {
            assert!(text.contains(site));
            for (offset, _) in text.match_indices(site) {
                assert!(coverage
                    .forge_checked
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "arithmetic" }));
                assert!(!coverage
                    .proved
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "arithmetic" }));
            }
        }
    }

    #[test]
    fn operand_order_only_disappears_for_checked_commutative_operations() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            type Positive = natural where itself > 0 && itself <= 65535
            function quotients(a:Positive, b:Positive) -> natural {
                return (a / b) - (b / a)
            }
            function remainders(a:Positive, b:Positive) -> natural {
                return (a % b) - (b % a)
            }
            function overflow(n:MaxU64) -> natural { return (n * 2) - (2 * n) }";
        let coverage = replay(text);
        for site in ["/ b", "/ a", "% b", "% a"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
        for site in ["- (b /", "- (b %", "* 2", "* n", "- (2"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .forge_checked
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
            assert!(!coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
    }

    #[test]
    fn grouping_preserves_multiplicity_and_intermediate_checks() {
        let text = "
            type Small = natural where itself <= 3
            function different_terms(a:Small, b:Small, c:Small) -> natural {
                return ((a + b) + b) - (a + (b + c))
            }
            function unsafe_group() -> natural { return ((18446744073709551615 * 2) * 0) - (18446744073709551615 * (2 * 0)) }";
        let coverage = replay(text);
        for site in ["- (a", "* 2", "- (18446744073709551615"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .forge_checked
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
            assert!(!coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
        let offset = text.find("* (2 * 0)").unwrap();
        assert!(coverage
            .proved
            .iter()
            .any(|e| e.offset == offset && e.kind == "arithmetic"));
    }

    #[test]
    fn distribution_keeps_coefficients_and_written_overflow_checks() {
        let text = "
            type Small = natural where itself <= 3
            function different_polynomials(a:Small, b:Small, c:Small) -> natural {
                return (a * (b + c)) - ((a * b) + (a * b))
            }
            function overflow() -> natural { return (18446744073709551615 * (2 - 1)) - ((18446744073709551615 * 2) - 18446744073709551615) }";
        let coverage = replay(text);
        for site in ["- ((a", "* 2", "- ((18446744073709551615"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .forge_checked
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
            assert!(!coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
        let offset = text.find("* (2 - 1)").unwrap();
        assert!(coverage
            .proved
            .iter()
            .any(|e| e.offset == offset && e.kind == "arithmetic"));
    }

    #[test]
    fn offsets_require_the_same_evaluated_origin_and_checked_operands() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            type BelowMax = natural where itself < 65535
            function id(n:MaxU64) -> natural { return n }
            function separate(a:MaxU64, b:MaxU64) -> natural { return a - b }
            function overflow(n:MaxU64) -> natural { return (n + 1) - (n + 1) }
            function underflow(n:BelowMax) -> natural { return n - (n + 1) }
            function calls(a:MaxU64, b:MaxU64) -> natural { return id(a) - id(b) }
            function reuse(n:MaxU64) -> natural { bind a to id(n) return a - a }";
        let coverage = replay(text);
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
            type Word = natural where itself <= 65535
            type Positive = natural where itself > 0 && itself <= 65535
            function assume(n:Word) -> Positive ! {Shadow} { shadow { return n } }
            function use(n:Word) -> natural ! {Shadow} { return 7 / assume(n) }";
        let coverage = replay(text);
        assert_eq!(coverage.trusted_returns.len(), 1);
        assert!(coverage.forge_checked.iter().any(|entry| {
            entry.offset == text.find("/ assume").unwrap() && entry.kind == "arithmetic"
        }));
    }
}
