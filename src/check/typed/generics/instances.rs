//! Resolve template calls on the parsed tree. Only resolved type and call
//! sites are projected into the concrete parser. No lexical name replacement.
use super::*;
use crate::{
    council::interface::{GenericEvidence, Instance},
    lexer,
    parser::{self, Block, Exit, Expression as E, Statement as S},
};
type Locals<'a> = Map<&'a str, Id>;

// Keep a literal-only subtree open until both siblings and the enclosing
// signature have contributed constraints. Arithmetic produces a family,
// whereas a bare literal may take a named refinement.
#[derive(Clone, Copy, Default)]
struct Hint {
    fixed: Option<Id>,
    numeric: bool,
    signed: bool,
    computed: bool,
}
impl Hint {
    fn known(id: Id) -> Self {
        Self {
            fixed: Some(id),
            ..Self::default()
        }
    }
    fn combine(self, other: Self) -> Self {
        Self {
            fixed: self.fixed.or(other.fixed),
            numeric: self.numeric || other.numeric,
            signed: self.signed || other.signed,
            computed: self.computed || other.computed,
        }
    }
}
struct Planner<'a, 'p> {
    p: &'p Program<'a>,
    s: &'p Templates<'a>,
    table: Table,
    functions: Map<&'a str, usize>,
    keys: Map<(usize, Vec<Id>), String>,
    work: Vec<(usize, Vec<Id>)>,
    replacements: Map<Site, String>,
    prefix: String,
    owner: usize,
    args: Vec<Id>,
    result: Id,
}

impl<'a> Planner<'a, '_> {
    fn concrete(&mut self, t: Token) -> Result<Id> {
        let id = self.table.uses[&t.offset];
        if self.args.is_empty() {
            Ok(id)
        } else {
            self.table.apply(t, id, self.owner, &self.args, 0)
        }
    }
    fn spelling(&self, id: Id, site: Token) -> Result<String> {
        match &self.table.nodes[id.0] {
            Type::Builtin(n, None) if matches!(*n, "unit" | "bool" | "natural" | "integer") => {
                Ok(n.to_string())
            }
            Type::Named(d, xs) if xs.is_empty() => self
                .p
                .types
                .iter()
                .find(|r| r.name.offset == *d)
                .map(|r| r.name.text.to_string())
                .ok_or_else(|| site.error("unsupported generic argument")),
            _ => Err(site.error("unsupported protected or structural generic argument")),
        }
    }
    fn request(&mut self, i: usize, args: Vec<Id>) -> Result<String> {
        let f = &self.p.functions[i];
        if args.is_empty() {
            return Ok(f.name.text.to_owned());
        }
        let key = (i, args);
        if let Some(n) = self.keys.get(&key) {
            return Ok(n.clone());
        }
        if self.keys.len() >= 1024 {
            return Err(capacity(f.name));
        }
        let name = format!("{}{}", self.prefix, self.keys.len());
        self.keys.insert(key.clone(), name.clone());
        self.work.push(key);
        Ok(name)
    }
    fn family(&mut self, id: Id) -> Id {
        if let Type::Named(d, _) = self.table.nodes[id.0] {
            if let Some(r) = self.p.types.iter().find(|r| r.name.offset == d) {
                return self.table.intern(Type::Builtin(
                    if r.base.text == "integer" {
                        "integer"
                    } else {
                        "natural"
                    },
                    None,
                ));
            }
        }
        id
    }
    fn choose(&mut self, h: Hint, expected: Option<Id>) -> Option<Id> {
        if h.fixed.is_some() {
            return h.fixed;
        }
        if let Some(id) = expected {
            return Some(if h.computed { self.family(id) } else { id });
        }
        h.numeric.then(|| {
            self.table.intern(Type::Builtin(
                if h.signed { "integer" } else { "natural" },
                None,
            ))
        })
    }

    fn operands(&mut self, t: Token, left: Hint, right: Hint) -> Result<Hint> {
        let a = left.fixed.map(|x| self.family(x));
        let b = right.fixed.map(|x| self.family(x));
        if let (Some(x), Some(y)) = (a, b) {
            if x != y {
                return Err(t.error("cannot mix numerical families in a generic expression"));
            }
        }
        Ok(Hint {
            fixed: a.or(b),
            computed: true,
            ..left.combine(right)
        })
    }

    fn hint(&mut self, e: &E<'a>, env: &Locals<'a>) -> Result<Hint> {
        let boolean = self.table.intern(Type::Builtin("bool", None));
        Ok(match e {
            E::Atom(t) if t.kind == "number" => Hint {
                numeric: true,
                ..Hint::default()
            },
            E::Atom(t) if t.boolean() => Hint::known(boolean),
            E::Atom(t) => Hint::known(
                *env.get(t.text)
                    .ok_or_else(|| t.error("unknown value in generic inference"))?,
            ),
            E::Negate(_, x) if matches!(&**x,E::Atom(t) if t.kind=="number") => Hint {
                numeric: true,
                signed: true,
                ..Hint::default()
            },
            E::Negate(..) => Hint::known(self.table.intern(Type::Builtin("integer", None))),
            E::Binary(op, ..) if op.comparison() => Hint::known(boolean),
            E::Binary(op, a, b) => {
                let left = self.hint(a, env)?;
                let right = self.hint(b, env)?;
                self.operands(*op, left, right)?
            }
            E::Call(None, t, xs) => {
                let &i = self
                    .functions
                    .get(t.text)
                    .ok_or_else(|| t.error("unknown function in generic inference"))?;
                let f = &self.p.functions[i];
                let result = self.table.uses[&f.result.name.offset];
                if matches!(self.table.nodes[result.0], Type::Variable(_)) {
                    let mut h = Hint::default();
                    for (x, (_, ty)) in xs.iter().zip(&f.parameters) {
                        if self.table.uses[&ty.name.offset] == result {
                            h = h.combine(self.hint(x, env)?)
                        }
                    }
                    h
                } else {
                    Hint::known(result)
                }
            }
            _ => Hint::default(),
        })
    }

    fn expr(&mut self, e: &E<'a>, env: &Locals<'a>, expected: Option<Id>) -> Result<Id> {
        let boolean = self.table.intern(Type::Builtin("bool", None));
        let natural = self.table.intern(Type::Builtin("natural", None));
        let integer = self.table.intern(Type::Builtin("integer", None));
        match e {
            E::Atom(t) if t.boolean() => Ok(boolean),
            E::Atom(t) if t.kind == "number" => Ok(expected.unwrap_or(natural)),
            E::Atom(t) => env
                .get(t.text)
                .copied()
                .ok_or_else(|| t.error("unknown value in generic inference")),
            E::Negate(_, x) => {
                self.expr(x, env, Some(integer))?;
                Ok(integer)
            }
            E::Binary(op, x, y) => {
                let left = self.hint(x, env)?;
                let right = self.hint(y, env)?;
                let h = self.operands(*op, left, right)?;
                let hint = self.choose(h, expected.filter(|_| !op.comparison()));
                let a = self.expr(x, env, hint)?;
                let b = self.expr(y, env, hint)?;
                if self.family(a) != self.family(b) {
                    return Err(op.error("incompatible operand families"));
                }
                Ok(if op.comparison() {
                    boolean
                } else {
                    self.family(a)
                })
            }
            E::Call(None, t, xs) => {
                let &i = self
                    .functions
                    .get(t.text)
                    .ok_or_else(|| t.error("unknown function in generic inference"))?;
                let f = &self.p.functions[i];
                let owner = f.name.offset;
                if f.parameters.len() != xs.len() {
                    return Err(t.error("wrong argument count"));
                }
                let arity = self.table.arity.get(&owner).copied().unwrap_or(0);
                self.table.charge(*t, arity + xs.len() + 1)?;
                let mut hints = vec![Hint::default(); arity];
                for (x, (_, ty)) in xs.iter().zip(&f.parameters) {
                    let formal = self.table.uses[&ty.name.offset];
                    if let Type::Variable(Parameter::Type { index, .. }) =
                        self.table.nodes[formal.0]
                    {
                        let h = self.hint(x, env)?;
                        if let (Some(prior), Some(actual)) = (hints[index].fixed, h.fixed) {
                            if prior != actual {
                                return Err(t.error(format!(
                                    "conflicting types for '{}' in '{}': {} and {}",
                                    self.s.parameters[&owner][index].text,
                                    t.text,
                                    self.spelling(prior, *t)?,
                                    self.spelling(actual, *t)?
                                )));
                            }
                        }
                        hints[index] = hints[index].combine(h);
                    }
                }
                let result = self.table.uses[&f.result.name.offset];
                let output = match self.table.nodes[result.0] {
                    Type::Variable(Parameter::Type { index, .. }) => Some(index),
                    _ => None,
                };
                let args = hints
                    .into_iter()
                    .enumerate()
                    .map(|(i, x)| {
                        self.choose(x, expected.filter(|_| output == Some(i)))
                            .ok_or_else(|| {
                                t.error(format!(
                                    "cannot infer '{}' without argument or result type",
                                    self.s.parameters[&owner][i].text
                                ))
                            })
                    })
                    .collect::<Result<Vec<_>>>()?;
                for (x, (_, ty)) in xs.iter().zip(&f.parameters) {
                    let formal = self.table.uses[&ty.name.offset];
                    if let Type::Variable(Parameter::Type { index, .. }) =
                        self.table.nodes[formal.0]
                    {
                        let actual = self.expr(x, env, Some(args[index]))?;
                        if actual != args[index]
                            && !matches!(x,E::Negate(_,a) if matches!(&**a,E::Atom(n) if n.kind=="number"))
                        {
                            return Err(t.error("generic operand identity mismatch"));
                        }
                    } else {
                        self.expr(x, env, Some(formal))?;
                    }
                }
                if arity == 0 {
                    return Ok(result);
                }
                let ret = self.table.apply(*t, result, owner, &args, 0)?;
                let target = self.request(i, args)?;
                self.replacements.insert(t.offset, target);
                Ok(ret)
            }
            E::Call(_, t, _) | E::Borrow(t, _) | E::Acquire(t, _) | E::Field(_, t) => {
                Err(t.error("unsupported operation during generic inference"))
            }
            E::Construct(..) => Err(self.p.functions[0]
                .name
                .error("generic construction requires structural specialization")),
        }
    }
    fn exit(&mut self, end: &Exit<'a>, env: &Locals<'a>) -> Result<()> {
        match end {
            Exit::Return(x) => {
                self.expr(x, env, Some(self.result))?;
            }
            Exit::When { condition, .. } => {
                let b = self.table.intern(Type::Builtin("bool", None));
                self.expr(condition, env, Some(b))?;
            }
            Exit::Shadow(t, _) | Exit::Open { name: t, .. } => {
                return Err(t.error("unsupported authority in generic module"))
            }
            _ => {}
        }
        if let Some(arms) = end.arms() {
            for arm in arms {
                self.block(arm, env.clone())?
            }
        }
        Ok(())
    }
    fn block(&mut self, b: &Block<'a>, mut env: Locals<'a>) -> Result<()> {
        for stmt in &b.statements {
            match stmt {
                S::Bind {
                    name,
                    annotation,
                    value,
                    ..
                } => {
                    let hint = annotation.map(|t| self.concrete(t.name)).transpose()?;
                    let actual = self.expr(value, &env, hint)?;
                    env.insert(name.text, hint.unwrap_or(actual));
                }
                S::Set { name, value } => {
                    self.expr(value, &env, env.get(name.text).copied())?;
                }
                S::Branch { branch, .. } => self.exit(branch, &env)?,
                S::While {
                    condition, body, ..
                } => {
                    let b = self.table.intern(Type::Builtin("bool", None));
                    self.expr(condition, &env, Some(b))?;
                    self.block(body, env.clone())?;
                }
                S::FieldSet(t, ..) | S::Close(t, _) => {
                    return Err(t.error("unsupported generic mutation"))
                }
            }
        }
        self.exit(&b.exit, &env)
    }
}

pub(crate) struct Projection {
    pub core: String,
    pub evidence: GenericEvidence,
    pub sites: Map<Site, Site>,
}

pub(crate) fn specialize(source: &str) -> Result<Option<Projection>> {
    let tokens = lexer::lex(source)?;
    if !parser::has_templates(&tokens) {
        return Ok(None);
    }
    if tokens.len() > crate::budget::TOKENS {
        return Err(capacity(tokens[0]));
    }
    let (p, s) = parser::parse_module(tokens.clone(), source.len(), true)?;
    let mut table = resolve(&p, &s)?;
    if !p.composites.is_empty()
        || !p.resources.is_empty()
        || !p.imports.is_empty()
        || !s.arguments.is_empty()
    {
        return Err(tokens[0]
            .error("generic specialization currently requires a local public scalar module"));
    }
    let mut work = vec![];
    for (i, f) in p.functions.iter().enumerate() {
        if f.public || !f.effects.is_empty() || f.parameters.iter().any(|(_, t)| t.borrow.is_some())
        {
            return Err(f
                .name
                .error("unsupported exported or effectful generic module"));
        }
        if !s.parameters.contains_key(&f.name.offset) {
            work.push((i, vec![]))
        } else if f.name.text == "main" {
            return Err(f.name.error("entry requires a concrete signature"));
        }
    }
    let names: Set<_> = tokens
        .iter()
        .filter_map(|t| t.text.split_once('_').map(|x| x.0))
        .collect();
    let prefix = (0usize..)
        .map(|i| format!("G{i}"))
        .find(|x| !names.contains(x.as_str()))
        .unwrap()
        + "_";
    let result = table.intern(Type::Builtin("unit", None));
    let mut plan = Planner {
        p: &p,
        s: &s,
        table,
        functions: p
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.text, i))
            .collect(),
        keys: Map::new(),
        work,
        replacements: Map::new(),
        prefix,
        owner: 0,
        args: vec![],
        result,
    };
    let mut evidence = GenericEvidence {
        source: lexer::public_spelling(source)?,
        instances: vec![],
    };
    let mut output = String::new();
    let mut sites = Map::new();
    let mut parts = Map::new();
    let starts: Vec<_> = tokens
        .iter()
        .enumerate()
        .filter(|(_, t)| t.kind == "keyword" && matches!(t.text, "function" | "type"))
        .map(|(i, _)| i)
        .chain([tokens.len()])
        .collect();
    for pair in starts.windows(2) {
        let part = &tokens[pair[0]..pair[1]];
        if part[0].text == "type" {
            for t in part {
                sites.insert(output.len() + t.offset - part[0].offset, t.offset);
            }
            output.push_str(
                &evidence.source
                    [part[0].offset..tokens.get(pair[1]).map_or(source.len(), |t| t.offset)],
            );
            output.push(' ');
        } else {
            parts.insert(part[1].offset, part);
        }
    }
    let mut cursor = 0;
    while let Some((i, args)) = plan.work.get(cursor).cloned() {
        cursor += 1;
        let f = &p.functions[i];
        let d = f.name.offset;
        let part = parts[&d];
        plan.table.charge(f.name, part.len() + s.uses.len())?;
        let name = plan.request(i, args.clone())?;
        let arguments = args
            .iter()
            .map(|&id| plan.spelling(id, f.name))
            .collect::<Result<Vec<_>>>()?;
        plan.owner = d;
        plan.args = args;
        plan.replacements.clear();
        plan.replacements.insert(d, name.clone());
        for &(_, t) in s.uses.iter().filter(|(owner, _)| owner.offset == d) {
            let id = plan.concrete(t)?;
            plan.replacements.insert(t.offset, plan.spelling(id, t)?);
        }
        let mut env = Locals::new();
        for (t, ty) in &f.parameters {
            env.insert(t.text, plan.concrete(ty.name)?);
        }
        plan.result = plan.concrete(f.result.name)?;
        plan.block(&f.body, env)?;
        evidence.instances.push(Instance {
            declaration: d,
            arguments,
            name,
        });
        let skip = if plan.args.is_empty() {
            0
        } else {
            2 * plan.args.len() + 1
        };
        for (j, t) in part.iter().enumerate() {
            if j >= 2 && j < 2 + skip {
                continue;
            }
            let text = plan
                .replacements
                .get(&t.offset)
                .map_or(t.text, String::as_str);
            if output.len() + text.len() + 3 > crate::budget::SOURCE_BYTES {
                return Err(capacity(*t));
            }
            sites.insert(output.len(), t.offset);
            if t.kind == "identifier" {
                output.push('\'');
                output.push_str(text);
                output.push('\'')
            } else {
                output.push_str(text)
            }
            output.push(' ');
        }
    }
    for f in &p.functions {
        if !plan
            .work
            .iter()
            .any(|(i, _)| p.functions[*i].name == f.name)
        {
            return Err(f
                .name
                .error("cannot establish generic body requirements without a concrete instance"));
        }
    }
    Ok(Some(Projection {
        core: output,
        evidence,
        sites,
    }))
}
