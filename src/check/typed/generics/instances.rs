//! Bind typed uses and call edges by original site, independently of storage.
use super::*;
use crate::{
    instance::{ConcreteType, GenericEvidence, Instance},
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
    keys: Map<(usize, Vec<Id>), usize>,
    work: Vec<(usize, Vec<Id>)>,
    ordinary: usize,
    calls: Map<Site, usize>,
    owner: usize,
    args: Vec<Id>,
    result: Id,
    // Only inference hints. The structural checker establishes facts at
    // projections and Council checks the exact selected field declaration.
    tags: Map<Vec<&'a str>, Token<'a>>,
    results: Map<Site, Id>,
    nominal_keys: Map<Id, usize>,
    nominals: Vec<Instance>,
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
            Type::Named(d, _) if self.table.fields.contains_key(d) => {
                Ok(format!("composite at {d}"))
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
    fn concrete_type(&mut self, id: Id, site: Token) -> Result<ConcreteType> {
        self.record(id, site, 0)
    }
    fn record(&mut self, id: Id, site: Token, depth: usize) -> Result<ConcreteType> {
        if depth >= 64 {
            return Err(capacity(site));
        }
        if let Some(&i) = self.nominal_keys.get(&id) {
            return Ok(ConcreteType::Composite(i));
        }
        if let Type::Named(d, xs) = &self.table.nodes[id.0] {
            let d = *d;
            if self.table.fields.contains_key(&d) {
                let xs = xs.clone();
                let decl = self
                    .p
                    .composites
                    .iter()
                    .find(|c| c.name.offset == d)
                    .unwrap();
                self.table
                    .charge(site, self.s.composite_tokens[&d] + xs.len())?;
                let arguments = xs
                    .iter()
                    .map(|&x| self.record(x, site, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                let mut types = vec![];
                for &(_, t) in self.s.uses.iter().filter(|(owner, _)| owner.offset == d) {
                    let field = self.table.apply(t, self.table.uses[&t.offset], d, &xs, 0)?;
                    types.push((t.offset, self.record(field, t, depth + 1)?));
                }
                let i = self.nominals.len();
                if i >= crate::instance::MAX_SPECIALIZATIONS {
                    return Err(capacity(site));
                }
                let symbol = if xs.is_empty() {
                    decl.name.text.to_owned()
                } else {
                    format!("#T{i}")
                };
                self.nominals.push(Instance {
                    declaration: d,
                    arguments,
                    types,
                    calls: vec![],
                    symbol,
                });
                self.nominal_keys.insert(id, i);
                return Ok(ConcreteType::Composite(i));
            }
        }
        Ok(match &self.table.nodes[id.0] {
            Type::Builtin("natural", None) => ConcreteType::Natural,
            Type::Builtin("integer", None) => ConcreteType::Integer,
            Type::Builtin("bool", None) => ConcreteType::Bool,
            Type::Builtin("unit", None) => ConcreteType::Unit,
            Type::Named(d, xs) if xs.is_empty() => ConcreteType::Refinement(*d),
            _ => return Err(site.error("unsupported protected or structural generic argument")),
        })
    }
    fn request(&mut self, i: usize, args: Vec<Id>) -> Result<usize> {
        let key = (i, args);
        if let Some(&target) = self.keys.get(&key) {
            return Ok(target);
        }
        if self.keys.len() - self.ordinary >= crate::instance::MAX_SPECIALIZATIONS {
            return Err(capacity(self.p.functions[i].name));
        }
        let target = self.work.len();
        self.keys.insert(key.clone(), target);
        self.work.push(key);
        Ok(target)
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

    fn path(e: &E<'a>) -> Option<Vec<&'a str>> {
        match e {
            E::Atom(n) => Some(vec![n.text]),
            E::Field(x, k) => {
                let mut p = Self::path(x)?;
                p.push(k.text);
                Some(p)
            }
            _ => None,
        }
    }
    fn guard(&mut self, e: &E<'a>, truth: bool) {
        if let E::Binary(op, x, y) = e {
            if op.text == "&&" && truth {
                self.guard(x, true);
                self.guard(y, true);
            }
            if op.text == if truth { "==" } else { "!=" } {
                if let (Some(path), E::Field(_, tag)) = (Self::path(x), &**y) {
                    self.tags.insert(path, *tag);
                }
            }
        }
    }
    fn remember(&mut self, path: Vec<&'a str>, value: &E<'a>) {
        let snapshot = Self::path(value).and_then(|p| self.tags.get(&p).copied());
        self.tags.retain(|p, _| !p.starts_with(&path));
        if let E::Construct(base, _) = value {
            if let E::Field(_, tag) = &**base {
                self.tags.insert(path, *tag);
            }
        } else if let Some(tag) = snapshot {
            self.tags.insert(path, tag);
        }
    }
    fn constructor(&mut self, e: &E<'a>) -> Result<Option<Id>> {
        let E::Atom(n) = e else { return Ok(None) };
        if self.table.uses.contains_key(&n.offset) {
            return self.concrete(*n).map(Some);
        }
        let Some(d) = self.p.composites.iter().find(|d| d.name.text == n.text) else {
            return Ok(None);
        };
        if self.table.arity[&d.name.offset] != 0 {
            return Ok(None);
        }
        Ok(Some(self.table.intern(Type::Named(d.name.offset, vec![]))))
    }
    fn field(&mut self, id: Id, tag: Option<Token>, k: Token) -> Result<Id> {
        let Type::Named(owner, args) = self.table.nodes[id.0].clone() else {
            return Err(k.error("expected a composite"));
        };
        let d = self
            .p
            .composites
            .iter()
            .find(|d| d.name.offset == owner)
            .ok_or_else(|| k.error("unknown composite"))?;
        let mut found = None;
        for (n, t) in d.fields.iter().chain(
            d.variants
                .iter()
                .filter(|(v, _)| tag.is_none_or(|t| t.text == v.text))
                .flat_map(|(_, fs)| fs),
        ) {
            if n.text == k.text {
                let ty = self
                    .table
                    .apply(k, self.table.uses[&t.offset], owner, &args, 0)?;
                if found.replace(ty).is_some_and(|prev| prev != ty) {
                    return Err(k.error("ambiguous alternative field type"));
                }
            }
        }
        found.ok_or_else(|| k.error("unknown field"))
    }
    fn unify(&mut self, site: Token, formal: Id, actual: Id, hints: &mut [Hint]) -> Result<()> {
        self.table.charge(site, 1)?;
        match (&self.table.nodes[formal.0], &self.table.nodes[actual.0]) {
            (Type::Variable(Parameter::Type { index, .. }), _) => {
                let h = &mut hints[*index];
                if h.fixed.replace(actual).is_some_and(|old| old != actual) {
                    return Err(site.error("conflicting nested type arguments"));
                }
            }
            (Type::Named(d, x), Type::Named(e, y)) if d == e && x.len() == y.len() => {
                for (a, b) in x.clone().into_iter().zip(y.clone()) {
                    self.unify(site, a, b, hints)?;
                }
            }
            _ if formal == actual => (),
            _ => return Err(site.error("nominal type argument mismatch")),
        }
        Ok(())
    }
    fn hint(&mut self, e: &E<'a>, env: &Locals<'a>) -> Result<Hint> {
        let boolean = self.table.intern(Type::Builtin("bool", None));
        self.table.charge(e.site(), 1)?;
        Ok(match e {
            E::Field(..) | E::Construct(..) => Hint::known(self.expr(e, env, None)?),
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
                if matches!(&self.table.nodes[result.0],Type::Named(_,xs) if !xs.is_empty())
                    || (matches!(self.table.nodes[result.0], Type::Variable(_))
                        && f.parameters
                            .iter()
                            .any(|(_, ty)| self.s.arguments.contains_key(&ty.name.offset)))
                {
                    return self.expr(e, env, None).map(Hint::known);
                }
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
        self.table.charge(e.site(), 1)?;
        match e {
            E::Field(base, k) => {
                if let Some(id) = self.constructor(base)? {
                    return Ok(id);
                }
                let id = self.expr(base, env, None)?;
                let tag = Self::path(base).and_then(|p| self.tags.get(&p).copied());
                self.field(id, tag, *k)
            }
            E::Construct(base, fields) => {
                let (root, tag) = match &**base {
                    E::Field(x, k) => (&**x, Some(*k)),
                    other => (other, None),
                };
                let id = self
                    .constructor(root)?
                    .ok_or_else(|| root.site().error("unknown constructor"))?;
                for (k, x) in fields {
                    let ty = self.field(id, tag, *k)?;
                    self.expr(x, env, Some(ty))?;
                }
                Ok(id)
            }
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
                let saved = self.tags.clone();
                if op.text == "&&" {
                    self.guard(x, true);
                }
                let right = self.hint(y, env)?;
                let h = self.operands(*op, left, right)?;
                let hint = self.choose(h, expected.filter(|_| !op.comparison()));
                self.tags.clone_from(&saved);
                let a = self.expr(x, env, hint)?;
                if op.text == "&&" {
                    self.guard(x, true);
                }
                let b = self.expr(y, env, hint)?;
                self.tags = saved;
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
                if let Some(&result) = self.results.get(&t.offset) {
                    return Ok(result);
                }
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
                    } else if self.s.arguments.contains_key(&ty.name.offset) {
                        let actual = self.expr(x, env, None)?;
                        self.unify(*t, formal, actual, &mut hints)?;
                    }
                }
                let result = self.table.uses[&f.result.name.offset];
                let output = match self.table.nodes[result.0] {
                    Type::Variable(Parameter::Type { index, .. }) => Some(index),
                    _ => None,
                };
                if let Some(id) =
                    expected.filter(|_| self.s.arguments.contains_key(&f.result.name.offset))
                {
                    self.unify(*t, result, id, &mut hints)?;
                }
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
                        let ty = if arity == 0 {
                            formal
                        } else {
                            self.table.apply(*t, formal, owner, &args, 0)?
                        };
                        self.expr(x, env, Some(ty))?;
                    }
                }

                // Ordinary declarations participate in the call graph but
                // already have concrete signatures and no substitution scope.
                let ret = if arity == 0 {
                    result
                } else {
                    self.table.apply(*t, result, owner, &args, 0)?
                };
                let target = self.request(i, args)?;
                self.calls.insert(t.offset, target);
                self.results.insert(t.offset, ret);
                Ok(ret)
            }
            E::Call(_, t, _) | E::Borrow(t, _) | E::Acquire(t, _) => {
                Err(t.error("unsupported operation during generic inference"))
            }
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
            let saved = self.tags.clone();
            for (i, arm) in arms.into_iter().enumerate() {
                if let Exit::When { condition, .. } = end {
                    self.guard(condition, i == 0);
                }
                self.block(arm, env.clone())?;
                self.tags.clone_from(&saved);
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
                    self.remember(vec![name.text], value);
                    env.insert(name.text, hint.unwrap_or(actual));
                }
                S::Set { name, value } => {
                    self.expr(value, &env, env.get(name.text).copied())?;
                    self.remember(vec![name.text], value);
                }
                S::Branch { branch, .. } => self.exit(branch, &env)?,
                S::While {
                    condition, body, ..
                } => {
                    let b = self.table.intern(Type::Builtin("bool", None));
                    self.expr(condition, &env, Some(b))?;
                    let saved = self.tags.clone();
                    self.guard(condition, true);
                    self.block(body, env.clone())?;
                    self.tags = saved;
                }
                S::FieldSet(t, path, value) => {
                    let mut id = *env.get(t.text).ok_or_else(|| t.error("unknown binding"))?;
                    let mut keys = vec![t.text];
                    for k in path {
                        id = self.field(id, self.tags.get(&keys).copied(), *k)?;
                        keys.push(k.text);
                    }
                    self.expr(value, &env, Some(id))?;
                    self.remember(keys, value);
                }
                S::Close(t, _) => return Err(t.error("unsupported generic mutation")),
            }
        }
        self.exit(&b.exit, &env)
    }
}

pub(crate) fn specialize(source: &str) -> Result<Option<GenericEvidence>> {
    let tokens = lexer::lex(source)?;
    if !parser::has_templates(&tokens) {
        return Ok(None);
    }
    if tokens.len() > crate::budget::TOKENS {
        return Err(capacity(tokens[0]));
    }
    let (p, s) = parser::parse_module(tokens.clone(), source.len(), true)?;
    let mut table = resolve(&p, &s)?;
    if !p.resources.is_empty() || !p.imports.is_empty() {
        return Err(
            tokens[0].error("generic specialization currently requires a local public module")
        );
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
    let keys = work
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, k)| (k, i))
        .collect();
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
        keys,
        ordinary: work.len(),
        work,
        calls: Map::new(),
        owner: 0,
        args: vec![],
        result,
        tags: Map::new(),
        results: Map::new(),
        nominal_keys: Map::new(),
        nominals: vec![],
    };
    for c in &p.composites {
        if !s.parameters.contains_key(&c.name.offset) {
            let id = plan.table.intern(Type::Named(c.name.offset, vec![]));
            plan.concrete_type(id, c.name)?;
        }
    }
    let mut evidence = GenericEvidence {
        source: lexer::public_spelling(source)?,
        typed_instances: vec![],
        nominals: vec![],
    };
    let mut cursor = 0;
    while let Some((i, args)) = plan.work.get(cursor).cloned() {
        cursor += 1;
        let f = &p.functions[i];
        let d = f.name.offset;
        let size = s.function_tokens[&d];
        plan.table.charge(f.name, size + s.uses.len())?;
        let symbol = if args.is_empty() {
            f.name.text.to_owned()
        } else {
            if p.composites.is_empty() {
                format!("@{}", cursor - 1)
            } else {
                format!("#F{}", cursor - 1)
            }
        };
        let arguments = args
            .iter()
            .map(|&id| plan.concrete_type(id, f.name))
            .collect::<Result<Vec<_>>>()?;
        plan.tags.clear();
        plan.results.clear();
        plan.owner = d;
        plan.args = args;
        let mut types = vec![];
        for &(_, t) in s.uses.iter().filter(|(owner, _)| owner.offset == d) {
            let id = plan.concrete(t)?;
            types.push((t.offset, plan.concrete_type(id, t)?));
        }
        types.sort_unstable();
        let mut env = Locals::new();
        for (t, ty) in &f.parameters {
            env.insert(t.text, plan.concrete(ty.name)?);
        }
        plan.result = plan.concrete(f.result.name)?;
        plan.block(&f.body, env)?;
        evidence.typed_instances.push(Instance {
            declaration: d,
            arguments,
            symbol,
            types,
            calls: std::mem::take(&mut plan.calls).into_iter().collect(),
        });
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
    for d in &p.composites {
        if !plan.nominals.iter().any(|n| n.declaration == d.name.offset) {
            return Err(d.name.error(
                "cannot establish generic composite requirements without a concrete instance",
            ));
        }
    }
    evidence.nominals = plan.nominals;
    Ok(Some(evidence))
}
