//! Collection syntax belongs to a single admitted module. Subtrees are
//! indexed by original source sites, just as generic applications are.
use super::*;
use std::collections::BTreeMap;

#[derive(Debug, Default)]
pub(crate) struct Syntax<'a> {
    pub substituted_parameters: std::collections::BTreeSet<usize>,
    pub assignments: BTreeMap<usize, (Token<'a>, Token<'a>)>,
    pub annotations: BTreeMap<usize, (Token<'a>, Token<'a>)>,
    pub literals: BTreeMap<usize, Vec<(Token<'a>, Expression<'a>)>>,
    pub accesses: BTreeMap<usize, Access<'a>>,
    pub suffixes: BTreeMap<usize, Vec<Access<'a>>>,
    pub dimensions: BTreeMap<usize, std::sync::OnceLock<Vec<u128>>>,
}

#[derive(Debug)]
pub(crate) enum Access<'a> {
    Field(Token<'a>),
    Length(Token<'a>),
    Index(Token<'a>, Expression<'a>),
}
impl<'a> Syntax<'a> {
    pub(crate) fn extra_indices(&self, id: usize) -> impl Iterator<Item = &Expression<'a>> {
        self.suffixes
            .get(&id)
            .into_iter()
            .flatten()
            .filter_map(|a| match a {
                Access::Index(_, e) => Some(e),
                _ => None,
            })
    }
}

pub(crate) fn detect<'a>(tokens: &[Token<'a>]) -> Option<Token<'a>> {
    if let Some(open) = tokens.iter().find(|t| t.text == "[") {
        return Some(*open);
    }
    let annotation = tokens
        .windows(3)
        .any(|w| w[0].text == "," && w[1].kind == "number" && w[2].text == ">");
    let candidate = tokens.windows(3).find(|w| {
        (annotation && w[0].text == "Array" && w[1].text == "<" && w[2].kind == "identifier")
            || (w[0].kind == "identifier" && w[1].text == "." && w[2].text == "length")
    })?;
    // A caller can see only the length of an imported result. Prefer a
    // valid scalar reading for fields, qualified calls and comparisons
    // such as `Array < limit, 3 > x`.
    if tokens.len() > crate::budget::TOKENS {
        return Some(candidate[0]);
    }
    let end = tokens.last()?.offset + tokens.last()?.width;
    super::parse_module(tokens.to_vec(), end, has_templates(tokens))
        .is_err()
        .then_some(candidate[0])
}

impl<'a> Parser<'a, '_> {
    pub(super) fn array_annotation(
        &mut self,
        root: Token<'a>,
        depth: usize,
    ) -> Result<(), Diagnostic> {
        if depth >= 64 {
            return Err(root.property("F1502", "resource-limit", "type nesting exceeds 64 levels"));
        }
        let element = self.name()?;
        if element.text == "Array" && self.take_if("<") {
            self.array_annotation(element, depth + 1)?;
        } else if self.take_if("<") {
            return Err(element.error("unsupported array element type"));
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
        let mut height = 1;
        while self
            .tokens
            .peek()
            .is_some_and(|t| matches!(t.text, "[" | "."))
        {
            let access = if let Some(open) = self.tokens.next_if(|t| t.text == "[") {
                let (index, h) = self.sized_expression(0, depth + 1)?;
                self.symbol("]")?;
                height = height.max(h) + 1;
                Access::Index(open, index)
            } else {
                self.symbol(".")?;
                height += 1;
                let field = self.name()?;
                if field.text == "length" {
                    Access::Length(field)
                } else {
                    Access::Field(field)
                }
            };
            if height > 64 {
                return Err(owner.error("expression nesting exceeds 64 levels"));
            }
            let s = self.accesses.as_mut().unwrap();
            if let std::collections::btree_map::Entry::Vacant(e) = s.accesses.entry(owner.offset) {
                e.insert(access);
            } else {
                s.suffixes.entry(owner.offset).or_default().push(access);
            }
        }
        Ok(height)
    }

    pub(super) fn initializer(&mut self) -> Result<Expression<'a>, Diagnostic> {
        self.expression(0, 0)
    }

    pub(super) fn array_literal(
        &mut self,
        depth: usize,
    ) -> Result<(Expression<'a>, usize), Diagnostic> {
        let open = self.expect("[", |t| t.text == "[")?;
        let mut height = 1;
        let mut items = vec![];
        if !self.take_if("]") {
            loop {
                let first = self
                    .tokens
                    .peek()
                    .copied()
                    .ok_or_else(|| open.error("missing array element"))?;
                let (e, h) = self.sized_expression(0, depth + 1)?;
                height = height.max(h + 1);
                items.push((first, e));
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
        Ok((Expression::Atom(open), height))
    }
}

pub(crate) fn parse<'a>(tokens: &[Token<'a>], end: usize) -> Result<Program<'a>, Diagnostic> {
    parse_templates(tokens, end).map(|(p, _)| p)
}

pub(crate) fn parse_templates<'a>(
    tokens: &[Token<'a>],
    end: usize,
) -> Result<(Program<'a>, Templates<'a>), Diagnostic> {
    if tokens.len() > crate::budget::TOKENS {
        return Err(Diagnostic(0, 1, "project token budget exhausted".into()));
    }
    for t in tokens {
        if t.kind == "keyword" && matches!(t.text, "lend" | "show" | "shadow" | "linear") {
            return Err(t.error("array modules require public copyable values and pure functions"));
        }
    }
    let empty: std::collections::HashSet<_> = tokens
        .windows(4)
        .filter(|w| {
            w[0].kind == "keyword" && w[0].text == "bundle" && w[2].text == "{" && w[3].text == "}"
        })
        .map(|w| w[1].text)
        .collect();
    let mut p = Parser {
        accesses: Some(Syntax::default()),
        templates: has_templates(tokens).then(Templates::default),
        owner: None,
        tokens: tokens.iter().copied().peekable(),
        end,
        structural: tokens.iter().any(|t| matches!(t.text, "bundle" | "either")),
        qualified_calls: tokens
            .windows(4)
            .filter(|w| w[1].text == "." && w[3].text == "(")
            .map(|w| w[0].offset)
            .collect(),
        constructors: tokens
            .windows(3)
            .filter(|w| w[0].text == "{" && w[1].kind == "identifier" && w[2].text == ":")
            .map(|w| w[0].offset)
            .chain(
                tokens
                    .windows(3)
                    .filter(|w| empty.contains(w[0].text) && w[1].text == "{" && w[2].text == "}")
                    .map(|w| w[1].offset),
            )
            .collect(),
        predicate: false,
        enclosing_loop: None,
    };
    let mut program = Program::default();
    while let Some(t) = p.tokens.next() {
        match (t.kind, t.text) {
            ("keyword", "import") => program.imports.push(p.name()?),
            ("keyword", "type") => program.types.push(p.refinement()?),
            ("keyword", "bundle" | "either") => {
                program.composites.push(p.composite(t.text == "either")?)
            }
            ("keyword", "export") => {
                p.expect("'function'", |tok| {
                    tok.kind == "keyword" && tok.text == "function"
                })?;
                let f = p.function(true)?;
                if !f.effects.is_empty() || f.result.name.text == "unit" {
                    return Err(f
                        .name
                        .error("array functions require a public value and no effects"));
                }
                if p.templates
                    .as_ref()
                    .is_some_and(|tpl| tpl.parameters.contains_key(&f.name.offset))
                {
                    return Err(f
                        .name
                        .error("generic functions cannot be exported across modules"));
                }
                program.functions.push(f);
            }
            ("keyword", "function") => {
                let f = p.function(false)?;
                if !f.effects.is_empty() || f.result.name.text == "unit" {
                    return Err(f
                        .name
                        .error("array functions require a public value and no effects"));
                }
                program.functions.push(f)
            }
            _ => {
                return Err(t.error(
                    "expected an import, refinement, composite, or function in array module",
                ))
            }
        }
    }
    if let Some(s) = &mut p.accesses {
        s.dimensions = s
            .literals
            .keys()
            .chain(s.annotations.keys())
            .map(|&id| (id, Default::default()))
            .collect();
    }
    program.arrays = p.accesses;
    capacity(std::iter::once(&program))?;
    Ok((program, p.templates.unwrap_or_default()))
}

// Bound source work across all functions before resolving or forking scopes.
// Lengths are never expansion factors. Predicates are charged for each
// explicit initializer that will have to establish an annotated contract.
pub(crate) fn capacity<'a, 's: 'a>(
    programs: impl Iterator<Item = &'a Program<'s>> + Clone,
) -> Result<(), Diagnostic> {
    // Every function's SMT state declares the entire project's field and tag maps.
    let functions = programs.clone().map(|p| p.functions.len()).sum::<usize>();
    let mut remaining = (
        crate::budget::TOKENS,
        crate::budget::GENERIC_WORK,
        crate::budget::SOURCE_BYTES,
    );
    for program in programs {
        if let Some(s) = &program.arrays {
            charge_module(program, s, functions, &mut remaining)?;
        }
    }
    Ok(())
}

fn charge_module(
    program: &Program<'_>,
    s: &Syntax<'_>,
    functions: usize,
    remaining: &mut (usize, usize, usize),
) -> Result<(), Diagnostic> {
    let (mut budget, mut relations, mut bytes) = *remaining;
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
    for items in s.literals.values() {
        if let Some(item) = items.first() {
            budget = budget
                .checked_sub(
                    items
                        .len()
                        .checked_mul(4)
                        .ok_or_else(|| exhausted(item.0))?,
                )
                .ok_or_else(|| exhausted(item.0))?;
        }
    }
    for d in &program.composites {
        let maps =
            crate::check::typed::records::members(d).count() + usize::from(!d.variants.is_empty());
        relations = relations
            .checked_sub(
                maps.checked_mul(functions)
                    .ok_or_else(|| exhausted(d.name))?,
            )
            .ok_or_else(|| exhausted(d.name))?;
    }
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
    for access in s.accesses.values().chain(s.suffixes.values().flatten()) {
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
                    budget = budget.checked_sub(4).ok_or_else(|| exhausted(*name))?;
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
                    budget = budget.checked_sub(4).ok_or_else(|| exhausted(*name))?;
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
    *remaining = (budget, relations, bytes);
    Ok(())
}
