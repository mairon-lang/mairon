//! Source-level token specialization for generic array modules, shared by source
//! checking and standalone Council replay. Reconstructs each body from original
//! tokens; a request can choose type arguments, never replacement expressions.
use crate::{
    instance::{ArrayArgument, ArrayInstance, ConcreteType},
    lexer::Token,
    parser::{Program, Templates},
    Diagnostic,
};
use std::collections::{BTreeMap, BTreeSet};
mod inference;

pub(crate) struct Expansion<'a>(Vec<(Token<'a>, String)>, BTreeSet<usize>, usize);

struct Inventory<'a> {
    templates: &'a Templates<'a>,
    names: BTreeMap<&'a str, ConcreteType>,
    spellings: BTreeMap<ConcreteType, &'a str>,
    keys: BTreeMap<(usize, Vec<ArrayArgument>), usize>,
    pending: Vec<ArrayInstance>,
    fuel: usize,
    slots: usize,
}
fn capacity(t: Token<'_>) -> Diagnostic {
    t.property(
        "F1502",
        "resource-limit",
        "aggregate specialization budget exhausted",
    )
}
impl Inventory<'_> {
    fn charge(&mut self, t: Token<'_>, n: usize) -> Result<(), Diagnostic> {
        self.fuel = self.fuel.checked_sub(n).ok_or_else(|| capacity(t))?;
        Ok(())
    }
    fn validate(
        &mut self,
        t: Token<'_>,
        arg: &ArrayArgument,
        depth: usize,
    ) -> Result<(), Diagnostic> {
        let rank = depth
            .checked_add(arg.dimensions.len())
            .filter(|&n| n < 64)
            .ok_or_else(|| capacity(t))?;
        self.charge(t, arg.dimensions.len() + 1)?;
        let arity = match arg.leaf {
            ConcreteType::Composite(d) => self.templates.parameters.get(&d).map_or(0, Vec::len),
            _ => 0,
        };
        if !self.spellings.contains_key(&arg.leaf) || arity != arg.arguments.len() {
            return Err(t.error("invalid concrete type argument"));
        }
        for child in &arg.arguments {
            self.validate(t, child, rank + 1)?;
        }
        Ok(())
    }
    fn resolve(
        &mut self,
        t: Token<'_>,
        subst: &BTreeMap<&str, &ArrayArgument>,
    ) -> Result<ArrayArgument, Diagnostic> {
        self.charge(t, 1)?;
        if let Some(&v) = subst.get(t.text) {
            if self.templates.arguments.contains_key(&t.offset) {
                return Err(t.error("type variable cannot take arguments"));
            }
            self.validate(t, v, 0)?;
            return Ok(v.clone());
        }
        let mut args = vec![];
        if let Some(xs) = self.templates.arguments.get(&t.offset) {
            for &x in xs {
                args.push(self.resolve(x, subst)?)
            }
        }
        if let Some(n) = self.templates.dimensions.get(&t.offset) {
            let mut arg = args.pop().ok_or_else(|| t.error("missing element"))?;
            arg.dimensions
                .insert(0, n.text.parse().map_err(|_| capacity(*n))?);
            return Ok(arg);
        }
        let leaf = *self
            .names
            .get(t.text)
            .ok_or_else(|| t.error("unsupported array substitution"))?;
        Ok(ArrayArgument {
            dimensions: vec![],
            leaf,
            arguments: args,
        })
    }
    fn symbol(&mut self, t: Token<'_>, arg: &ArrayArgument) -> Result<String, Diagnostic> {
        self.validate(t, arg, 0)?;
        if let ConcreteType::Composite(d) = arg.leaf {
            let mut children = vec![];
            for child in &arg.arguments {
                self.symbol(t, child)?;
                children.push(child.clone());
            }
            let key = (d, children);
            let i = if let Some(&i) = self.keys.get(&key) {
                i
            } else {
                if !key.1.is_empty() {
                    self.slots = self.slots.checked_sub(1).ok_or_else(|| capacity(t))?;
                }
                self.charge(t, self.templates.composite_tokens[&d])?;
                let i = self.pending.len();
                self.pending.push(ArrayInstance {
                    declaration: d,
                    arguments: key.1.clone(),
                    calls: BTreeMap::new(),
                });
                self.keys.insert(key, i);
                i
            };
            if !arg.arguments.is_empty() {
                return Ok(format!("#T{i}"));
            }
        }
        Ok(self.spellings[&arg.leaf].into())
    }
}

impl Expansion<'_> {
    // Synthetic token sites must be disjoint from raw byte offsets and
    // other modules' expansions, including their end-of-input sites.
    pub fn in_module(mut self, index: usize, count: usize) -> Self {
        if count > 1 {
            self.2 = crate::budget::SOURCE_BYTES + 1 + index * (crate::budget::TOKENS + 1);
        }
        self
    }

    pub fn contains(&self, site: usize) -> bool {
        (self.2..=self.2 + self.0.len()).contains(&site)
    }

    pub fn parse(&self) -> Result<Program<'_>, Diagnostic> {
        let mut program = crate::parser::arrays::parse(&self.tokens(), self.2 + self.0.len())?;
        let syntax = program
            .arrays
            .as_mut()
            .ok_or_else(|| self.0[0].0.error("missing array syntax"))?;
        for f in &program.functions {
            for (name, _) in &f.parameters {
                if self.1.contains(&self.0[name.offset - self.2].0.offset) {
                    syntax.substituted_parameters.insert(name.offset);
                }
            }
        }
        Ok(program)
    }
    pub fn tokens(&self) -> Vec<Token<'_>> {
        self.0
            .iter()
            .enumerate()
            .map(|(offset, (t, text))| Token {
                offset: self.2 + offset,
                text,
                ..*t
            })
            .collect()
    }
    pub fn original(&self, mut e: Diagnostic) -> Diagnostic {
        if let Some(details) = e.2.details.as_deref_mut() {
            for key in ["owner", "access"] {
                if let Some(value) = details.get_mut(key) {
                    if let Some((t, _)) = value
                        .as_u64()
                        .and_then(|n| usize::try_from(n).ok())
                        .and_then(|i| i.checked_sub(self.2))
                        .and_then(|i| self.0.get(i))
                    {
                        *value = serde_json::json!(t.offset);
                    }
                }
            }
        }
        if let Some((t, _)) = self.0.get(e.0 - self.2) {
            e.0 = t.offset;
            e.1 = t.width
        } else if let Some((t, _)) = self.0.last() {
            e.0 = t.offset;
            e.1 = t.width
        }
        e
    }
}

#[cfg(test)]
pub(crate) fn expand<'a>(
    tokens: &[Token<'a>],
    p: &Program<'a>,
    s: &Templates<'a>,
    rows: &[ArrayInstance],
) -> Result<Expansion<'a>, Diagnostic> {
    let mut slots = crate::instance::MAX_SPECIALIZATIONS;
    let mut fuel = crate::budget::GENERIC_WORK;
    let mut remaining_tokens = crate::budget::TOKENS;
    let mut remaining_bytes = crate::budget::SOURCE_BYTES;
    expand_in_project(
        tokens,
        p,
        s,
        rows,
        &mut slots,
        &mut fuel,
        &mut remaining_tokens,
        &mut remaining_bytes,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn expand_in_project<'a>(
    tokens: &[Token<'a>],
    p: &Program<'a>,
    s: &Templates<'a>,
    rows: &[ArrayInstance],
    slots: &mut usize,
    fuel: &mut usize,
    remaining_tokens: &mut usize,
    remaining_bytes: &mut usize,
) -> Result<Expansion<'a>, Diagnostic> {
    let error = |t: Token<'_>| {
        t.property(
            "F1502",
            "resource-limit",
            "array specialization capacity exhausted",
        )
    };
    let first = tokens[0];
    let declarations: BTreeMap<_, _> = p
        .functions
        .iter()
        .map(|f| (f.name.offset, f.name))
        .collect();
    let mut roots: BTreeSet<_> = declarations
        .keys()
        .filter(|d| !s.parameters.contains_key(d))
        .copied()
        .collect();
    let mut calls = BTreeMap::<_, BTreeMap<_, _>>::new();
    for &(owner, site) in &s.local_calls {
        calls
            .entry(owner.offset)
            .or_default()
            .insert(site.offset, site);
    }
    let mut keys = BTreeSet::new();
    let mut targets = BTreeSet::new();
    let mut local_slots = *slots;
    let mut local_fuel = *fuel;
    for (i, row) in rows.iter().enumerate() {
        let d = row.declaration;
        let &name = declarations
            .get(&d)
            .ok_or_else(|| first.error("unknown generic declaration"))?;
        let arity = s.parameters.get(&d).map_or(0, Vec::len);
        if arity != row.arguments.len() || !keys.insert((d, &row.arguments)) {
            return Err(name.error("invalid specialization identity"));
        }
        if arity == 0 {
            roots.remove(&d);
        } else {
            local_slots = local_slots.checked_sub(1).ok_or_else(|| error(name))?;
            if !targets.contains(&i) {
                return Err(name.error("unjustified specialization"));
            }
        }
        local_fuel = local_fuel
            .checked_sub(s.function_tokens[&d])
            .ok_or_else(|| error(name))?;
        if calls.get(&d).map_or(0, BTreeMap::len) != row.calls.len() {
            return Err(name.error("missing call correspondence"));
        }
        for (&site, &target) in &row.calls {
            let original = calls
                .get(&d)
                .and_then(|m| m.get(&site))
                .ok_or_else(|| name.error("wrong generic call owner"))?;
            if rows
                .get(target)
                .and_then(|r| declarations.get(&r.declaration))
                .is_none_or(|t| t.text != original.text)
            {
                return Err(original.error("redirected generic invocation"));
            }
            targets.insert(target);
        }
    }
    if !roots.is_empty() {
        return Err(first.error("missing ordinary function"));
    }
    let mut out = vec![];
    let mut bytes = *remaining_bytes;
    let mut tok_budget = *remaining_tokens;
    let mut emit = |site: Token<'a>, kind, text: &str| -> Result<(), Diagnostic> {
        bytes = bytes.checked_sub(text.len()).ok_or_else(|| error(site))?;
        tok_budget = tok_budget.checked_sub(1).ok_or_else(|| error(site))?;
        out.push((Token { kind, ..site }, text.to_owned()));
        Ok(())
    };
    let mut spans = BTreeMap::new();
    let mut exported = BTreeSet::new();
    let mut pos = 0;
    while pos < tokens.len() {
        let t = tokens[pos];
        if t.text == "export" && pos + 2 < tokens.len() && tokens[pos + 1].text == "function" {
            let d = tokens[pos + 2].offset;
            exported.insert(d);
            let end = pos + 2 + s.function_tokens[&d];
            spans.insert(d, &tokens[pos + 1..end]);
            pos = end;
        } else if matches!(t.text, "function" | "bundle" | "either") {
            let d = tokens[pos + 1].offset;
            let end = pos
                + 1
                + s.function_tokens
                    .get(&d)
                    .unwrap_or_else(|| &s.composite_tokens[&d]);
            spans.insert(d, &tokens[pos..end]);
            pos = end;
        } else {
            emit(t, t.kind, t.text)?;
            pos += 1;
        }
    }
    let symbol = |i: usize| {
        if rows[i].arguments.is_empty() {
            declarations[&rows[i].declaration].text.to_string()
        } else {
            format!("@{i}")
        }
    };
    let mut names = BTreeMap::from([
        ("natural", ConcreteType::Natural),
        ("integer", ConcreteType::Integer),
        ("bool", ConcreteType::Bool),
    ]);
    for r in &p.types {
        names.insert(r.name.text, ConcreteType::Refinement(r.name.offset));
    }
    for d in &p.composites {
        names.insert(d.name.text, ConcreteType::Composite(d.name.offset));
    }
    let mut inventory = Inventory {
        templates: s,
        spellings: names.iter().map(|(&n, &ty)| (ty, n)).collect(),
        names,
        keys: BTreeMap::new(),
        pending: vec![],
        fuel: local_fuel,
        slots: local_slots,
    };
    inference::check(&mut inventory, p, rows)?;
    for d in &p.composites {
        if !s.parameters.contains_key(&d.name.offset) {
            inventory.symbol(
                d.name,
                &ArrayArgument {
                    dimensions: vec![],
                    leaf: ConcreteType::Composite(d.name.offset),
                    arguments: vec![],
                },
            )?;
        }
    }
    let types: BTreeSet<_> = s.uses.iter().map(|(_, t)| t.offset).collect();
    let mut cursor = 0;
    while cursor < rows.len() + inventory.pending.len() {
        let i = cursor;
        cursor += 1;
        let nominal;
        let row = if let Some(row) = rows.get(i) {
            row
        } else {
            let pending = &mut inventory.pending[i - rows.len()];
            nominal = ArrayInstance {
                declaration: pending.declaration,
                arguments: std::mem::take(&mut pending.arguments),
                calls: BTreeMap::new(),
            };
            &nominal
        };
        let d = row.declaration;
        let body = spans[&d];
        let params = s.parameters.get(&d).map_or(&[][..], Vec::as_slice);
        let subst: BTreeMap<_, _> = params
            .iter()
            .zip(&row.arguments)
            .map(|(p, arg)| (p.text, arg))
            .collect();
        if exported.contains(&d) {
            emit(body[0], "keyword", "export")?;
        }
        emit(body[0], "keyword", body[0].text)?;
        let name = if i < rows.len() {
            symbol(i)
        } else if params.is_empty() {
            body[1].text.to_string()
        } else {
            format!("#T{}", i - rows.len())
        };
        emit(body[1], "identifier", &name)?;
        let start = if params.is_empty() {
            2
        } else {
            3 + 2 * params.len()
        };
        let mut items = body[start..].iter().copied();
        while let Some(t) = items.next() {
            if let Some(&target) = row.calls.get(&t.offset) {
                emit(t, "identifier", &symbol(target))?;
            } else if types.contains(&t.offset) {
                let arg = inventory.resolve(t, &subst)?;
                let leaf = inventory.symbol(t, &arg)?;
                if s.arguments.contains_key(&t.offset) {
                    let mut depth = 0;
                    for token in items.by_ref() {
                        match token.text {
                            "<" => depth += 1,
                            ">" => depth -= 1,
                            _ => (),
                        }
                        if depth == 0 {
                            break;
                        }
                    }
                }
                for _ in &arg.dimensions {
                    emit(t, "identifier", "Array")?;
                    emit(t, "symbol", "<")?;
                }
                emit(t, "identifier", &leaf)?;
                for n in arg.dimensions.iter().rev() {
                    emit(t, "symbol", ",")?;
                    emit(t, "number", &n.to_string())?;
                    emit(t, "symbol", ">")?;
                }
            } else {
                emit(t, t.kind, t.text)?;
            }
        }
    }
    let mut substituted = BTreeSet::new();
    for f in &p.functions {
        if let Some(params) = s.parameters.get(&f.name.offset) {
            let variables: BTreeSet<_> = params.iter().map(|v| v.text).collect();
            for (name, ty) in &f.parameters {
                if variables.contains(ty.name.text) {
                    substituted.insert(name.offset);
                }
            }
        }
    }
    *slots = inventory.slots;
    *fuel = inventory.fuel;
    *remaining_tokens = tok_budget;
    *remaining_bytes = bytes;
    Ok(Expansion(out, substituted, 0))
}
