//! Collection syntax belongs to a single admitted module. Subtrees are
//! indexed by original source sites, just as generic applications are.
use super::*;
use std::collections::BTreeMap;

#[derive(Debug, Default)]
pub(crate) struct Syntax<'a> {
    pub assignments: BTreeMap<usize, (Token<'a>, Token<'a>)>,
    pub annotations: BTreeMap<usize, (Token<'a>, Token<'a>)>,
    pub literals: BTreeMap<usize, Vec<(Token<'a>, Expression<'a>)>>,
    pub accesses: BTreeMap<usize, Access<'a>>,
}

#[derive(Debug)]
pub(crate) enum Access<'a> {
    Length(Token<'a>),
    Index(Token<'a>, Expression<'a>),
}

pub(crate) fn detect<'a>(tokens: &[Token<'a>]) -> Option<Token<'a>> {
    tokens.iter().find(|t| t.text == "[").copied().or_else(|| {
        tokens
            .windows(7)
            .find(|w| {
                matches!(w[0].text, ":" | "->")
                    && w[1].text == "Array"
                    && w[2].text == "<"
                    && w[4].text == ","
                    && w[5].kind == "number"
                    && w[6].text == ">"
            })
            .map(|w| w[1])
    })
}

impl<'a> Parser<'a, '_> {
    pub(super) fn array_annotation(&mut self, root: Token<'a>) -> Result<(), Diagnostic> {
        let element = self.name()?;
        if self.take_if("<") {
            return Err(element
                .error("nested arrays or protected element types are unsupported (type nesting)"));
        }
        self.symbol(",")?;
        let n = self.expect("decimal array length", |t| {
            t.kind == "number" && t.text.bytes().all(|b| b.is_ascii_digit())
        })?;
        self.symbol(">")?;
        self.accesses
            .as_mut()
            .unwrap()
            .annotations
            .insert(root.offset, (element, n));
        Ok(())
    }

    pub(super) fn array_access(
        &mut self,
        owner: Token<'a>,
        depth: usize,
    ) -> Result<usize, Diagnostic> {
        let (access, height) = if let Some(open) = self.tokens.next_if(|t| t.text == "[") {
            let (index, h) = self.sized_expression(0, depth + 1)?;
            self.symbol("]")?;
            (Access::Index(open, index), h + 1)
        } else if self.take_if(".") {
            (Access::Length(self.contextual("length")?), 2)
        } else {
            return Ok(1);
        };
        if height > 64 {
            return Err(owner.error("expression nesting exceeds 64 levels"));
        }
        self.accesses
            .as_mut()
            .unwrap()
            .accesses
            .insert(owner.offset, access);
        Ok(height)
    }

    pub(super) fn initializer(&mut self) -> Result<Expression<'a>, Diagnostic> {
        if self.accesses.is_some() {
            if let Some(open) = self.tokens.next_if(|t| t.text == "[") {
                let mut items = vec![];
                if !self.take_if("]") {
                    loop {
                        let first = self
                            .tokens
                            .peek()
                            .copied()
                            .ok_or_else(|| open.error("missing array element"))?;
                        items.push((first, self.expression(0, 1)?));
                        if !self.take_if(",") {
                            break;
                        }
                    }
                    self.symbol("]")?;
                }
                self.accesses
                    .as_mut()
                    .unwrap()
                    .literals
                    .insert(open.offset, items);
                return Ok(Expression::Atom(open));
            }
        }
        self.expression(0, 0)
    }
}

pub(crate) fn parse<'a>(tokens: &[Token<'a>], end: usize) -> Result<Program<'a>, Diagnostic> {
    if tokens.len() > crate::budget::TOKENS {
        return Err(Diagnostic(0, 1, "project token budget exhausted".into()));
    }
    for t in tokens {
        if t.kind == "keyword"
            && matches!(
                t.text,
                "lend" | "show" | "shadow" | "linear" | "import" | "export" | "bundle" | "either"
            )
        {
            return Err(
                t.error("array modules require public scalar elements and pure local functions")
            );
        }
    }
    let mut p = Parser {
        accesses: Some(Syntax::default()),
        templates: None,
        owner: None,
        tokens: tokens.iter().copied().peekable(),
        end,
        structural: false,
        qualified_calls: Default::default(),
        constructors: Default::default(),
        predicate: false,
        enclosing_loop: None,
    };
    let mut program = Program::default();
    while let Some(t) = p.tokens.next() {
        match (t.kind, t.text) {
            ("keyword", "type") => program.types.push(p.refinement()?),
            ("keyword", "function") => {
                let f = p.function(false)?;
                if !f.effects.is_empty()
                    || f.result.name.text == "unit"
                    || p.accesses
                        .as_ref()
                        .unwrap()
                        .annotations
                        .contains_key(&f.result.name.offset)
                {
                    return Err(f
                        .name
                        .error("array functions require a public scalar return and no effects"));
                }
                program.functions.push(f)
            }
            _ => return Err(t.error("expected a refinement or local function in array module")),
        }
    }
    program.arrays = p.accesses;
    capacity(&program)?;
    Ok(program)
}

// Bound source work across all functions before resolving or forking scopes.
// Lengths are never expansion factors. Predicates are charged for each
// explicit initializer that will have to establish an annotated contract.
fn capacity(program: &Program<'_>) -> Result<(), Diagnostic> {
    let Some(s) = &program.arrays else {
        return Ok(());
    };
    let mut budget = crate::budget::TOKENS;
    let mut relations = crate::budget::GENERIC_WORK;
    let mut bytes = crate::budget::SOURCE_BYTES;
    let costs: BTreeMap<_, _> = program
        .types
        .iter()
        .map(|r| (r.name.text, r.conditions.len()))
        .collect();
    let mut blocks = Vec::new();
    let exhausted = |t: Token<'_>| {
        t.property(
            "F1502",
            "resource-limit",
            "array proof expansion budget exhausted",
        )
    };
    for function in &program.functions {
        for (site, ty) in &function.parameters {
            let element = s.annotations.get(&ty.name.offset).map_or(ty.name, |a| a.0);
            let cost = costs.get(element.text).copied().unwrap_or_default();
            relations = relations
                .checked_sub(cost)
                .ok_or_else(|| exhausted(*site))?;
        }
        blocks.push((&function.body, function.parameters.len()));
    }
    for access in s.accesses.values() {
        if let Access::Index(open, _) = access {
            relations = relations.checked_sub(1).ok_or_else(|| exhausted(*open))?;
        }
    }
    // Both representations fork one retained frame. Reserve one fact for
    // the comparison and carry it into the arms and any continuation.
    let fork = |scope: &mut usize, remaining: &mut usize, site: Token<'_>| {
        *scope = scope.checked_add(1).ok_or_else(|| exhausted(site))?;
        *remaining = remaining
            .checked_sub(*scope)
            .ok_or_else(|| exhausted(site))?;
        Ok::<_, Diagnostic>(())
    };
    while let Some((block, mut scope)) = blocks.pop() {
        for stmt in &block.statements {
            match stmt {
                Statement::Bind {
                    name,
                    annotation,
                    value,
                    ..
                } => {
                    let n = s.literals.get(&value.site().offset).map_or(0, Vec::len);
                    budget = budget
                        .checked_sub(4)
                        .and_then(|b| b.checked_sub(n.checked_mul(4)?))
                        .ok_or_else(|| exhausted(*name))?;
                    if let Some(t) = annotation {
                        let element = s.annotations.get(&t.name.offset).map_or(t.name, |a| a.0);
                        let uses = n.max(1);
                        bytes = bytes
                            .checked_sub(
                                element
                                    .width
                                    .checked_mul(uses)
                                    .ok_or_else(|| exhausted(*name))?,
                            )
                            .ok_or_else(|| exhausted(*name))?;
                        let cost = costs.get(element.text).copied().unwrap_or_default();
                        relations = relations
                            .checked_sub(cost.checked_mul(uses).ok_or_else(|| exhausted(*name))?)
                            .ok_or_else(|| exhausted(*name))?;
                    }
                    // Explicit initializer equations are retained in solver
                    // frames. A parameter never expands into individual slots.
                    scope = scope
                        .checked_add(1)
                        .and_then(|v| v.checked_add(n))
                        .ok_or_else(|| exhausted(*name))?;
                }
                Statement::Set { name, value } => {
                    let n = s.literals.get(&value.site().offset).map_or(0, Vec::len);
                    let work = n.checked_add(1).ok_or_else(|| exhausted(*name))?;
                    budget = budget
                        .checked_sub(work.checked_mul(4).ok_or_else(|| exhausted(*name))?)
                        .ok_or_else(|| exhausted(*name))?;
                    relations = relations
                        .checked_sub(work)
                        .ok_or_else(|| exhausted(*name))?;
                    scope = scope.checked_add(work).ok_or_else(|| exhausted(*name))?;
                }
                Statement::While { site, body, .. } => {
                    fork(&mut scope, &mut relations, *site)?;
                    blocks.push((body, scope));
                }
                Statement::Branch { site, branch } => {
                    fork(&mut scope, &mut relations, *site)?;
                    if let Some(arms) = branch.arms() {
                        blocks.extend(arms.map(|b| (b, scope)))
                    }
                }
                _ => {}
            }
        }
        if let Some(arms) = block.exit.arms() {
            let site = match &block.exit {
                Exit::When { condition, .. } => condition.site(),
                Exit::If { name, .. } => *name,
                Exit::Open { disk, .. } => *disk,
                _ => return Err(Diagnostic(0, 1, "unsupported array conditional".into())),
            };
            fork(&mut scope, &mut relations, site)?;
            blocks.extend(arms.map(|b| (b, scope)))
        }
    }
    Ok(())
}
