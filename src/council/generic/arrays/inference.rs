//! Derive each edge from the original expression and its lexical context.
//! A proposed target never supplies a type to inference, even for nested calls.
use super::{ArrayArgument as Ty, ArrayInstance, ConcreteType as Head, Inventory};
use crate::{
    lexer::Token,
    parser::{
        arrays::{Access, Syntax},
        Block, Composite, Exit, Expression as E, Function, Program, Statement as S,
    },
    Diagnostic,
};
use std::collections::BTreeMap as Map;
type Result<T> = std::result::Result<T, Diagnostic>;
type Env<'a> = Map<&'a str, Ty>;

fn scalar(leaf: Head) -> Ty {
    Ty {
        leaf,
        arguments: vec![],
        dimensions: vec![],
    }
}

#[derive(Default)]
struct Constraint {
    exact: Option<Ty>,
    literal: bool,
    negative: bool,
    arithmetic: bool,
}
impl Constraint {
    fn fixed(ty: Ty) -> Self {
        Self {
            exact: Some(ty),
            ..Self::default()
        }
    }
    fn merge(&mut self, t: Token<'_>, other: Self) -> Result<()> {
        if let Some(v) = other.exact {
            if self.exact.as_ref().is_some_and(|x| *x != v) {
                return Err(t.error("conflicting nominal constraints"));
            }
            self.exact = Some(v)
        }
        self.literal |= other.literal;
        self.negative |= other.negative;
        self.arithmetic |= other.arithmetic;
        Ok(())
    }
}

struct Edges<'a, 'p, 'r> {
    db: &'r mut Inventory<'a>,
    syntax: &'p Syntax<'a>,
    functions: Map<&'a str, &'p Function<'a>>,
    records: Map<usize, &'p Composite<'a>>,
    families: Map<usize, Head>,
    rows: &'p [ArrayInstance],
    owner: usize,
    site: Token<'a>,
    verified: Map<usize, usize>,
}

pub(super) fn check<'a>(
    db: &mut Inventory<'a>,
    p: &Program<'a>,
    rows: &[ArrayInstance],
) -> Result<()> {
    let Some(first) = p.functions.first() else {
        return Ok(());
    };
    let mut edges = Edges {
        db,
        syntax: p
            .arrays
            .as_ref()
            .ok_or_else(|| Diagnostic(0, 1, "missing aggregate source".into()))?,
        functions: p.functions.iter().map(|f| (f.name.text, f)).collect(),
        records: p.composites.iter().map(|d| (d.name.offset, d)).collect(),
        families: p
            .types
            .iter()
            .map(|r| {
                (
                    r.name.offset,
                    if r.base.text == "integer" {
                        Head::Integer
                    } else {
                        Head::Natural
                    },
                )
            })
            .collect(),
        rows,
        owner: 0,
        site: first.name,
        verified: Map::new(),
    };
    let definitions: Map<_, _> = p.functions.iter().map(|f| (f.name.offset, f)).collect();
    for (i, row) in rows.iter().enumerate() {
        let f = definitions[&row.declaration];
        edges.owner = i;
        edges.site = f.name;
        edges.verified.clear();
        for arg in &row.arguments {
            edges.db.validate(f.name, arg, 0)?;
        }
        let mut env = Map::new();
        for (name, ty) in &f.parameters {
            env.insert(name.text, edges.local(ty.name)?);
        }
        let result = edges.local(f.result.name)?;
        edges.block(&f.body, &mut env, &result)?;
        if edges.verified != row.calls {
            return Err(f.name.error("unverified original invocation"));
        }
    }
    Ok(())
}

impl<'a, 'p> Edges<'a, 'p, '_> {
    fn resolve(&mut self, t: Token<'_>, d: usize, args: &[Ty]) -> Result<Ty> {
        self.db.charge(t, args.len())?;
        let vars = self
            .db
            .templates
            .parameters
            .get(&d)
            .into_iter()
            .flatten()
            .zip(args)
            .map(|(v, a)| (v.text, a))
            .collect();
        let ty = self.db.resolve(t, &vars)?;
        self.db.validate(t, &ty, 0)?;
        Ok(ty)
    }
    fn local(&mut self, t: Token<'a>) -> Result<Ty> {
        let row = &self.rows[self.owner];
        self.resolve(t, row.declaration, &row.arguments)
    }
    fn family(&self, mut ty: Ty) -> Ty {
        if let Head::Refinement(d) = ty.leaf {
            ty.leaf = self.families[&d];
        }
        ty
    }
    fn field(&mut self, t: Token<'a>, ty: &Ty) -> Result<Ty> {
        let Head::Composite(d) = ty.leaf else {
            return Err(t.error("expected nominal owner"));
        };
        let record = self.records[&d];
        self.db.charge(t, self.db.templates.composite_tokens[&d])?;
        let (_, _, field) = crate::check::typed::records::members(record)
            .find(|(_, k, _)| k.text == t.text)
            .ok_or_else(|| t.error("unknown nominal field"))?;
        self.resolve(field, d, &ty.arguments)
    }
    fn path(&mut self, t: Token<'a>, env: &Env<'a>) -> Result<Ty> {
        let root = env
            .get(t.text)
            .ok_or_else(|| t.error("missing source binding"))?;
        self.db.validate(t, root, 0)?;
        let mut ty = root.clone();
        for step in self
            .syntax
            .accesses
            .get(&t.offset)
            .into_iter()
            .chain(self.syntax.suffixes.get(&t.offset).into_iter().flatten())
        {
            self.db.charge(t, 1)?;
            match step {
                Access::Index(k, e) => {
                    self.expr(e, env, None)?;
                    if ty.dimensions.is_empty() {
                        return Err(k.error("index without array"));
                    }
                    ty.dimensions.remove(0);
                }
                Access::Length(_) if !ty.dimensions.is_empty() => ty = scalar(Head::Natural),
                Access::Length(k) | Access::Field(k) => ty = self.field(*k, &ty)?,
            }
        }
        Ok(ty)
    }
    fn constrain(
        &mut self,
        t: Token<'a>,
        formal: Token<'a>,
        actual: &Ty,
        vars: &mut Map<&'a str, Constraint>,
    ) -> Result<()> {
        self.db.validate(t, actual, 0)?;
        if let Some(v) = vars.get_mut(formal.text) {
            return v.merge(t, Constraint::fixed(actual.clone()));
        }
        if let Some(n) = self.db.templates.dimensions.get(&formal.offset) {
            if actual.dimensions.first().copied() != n.text.parse().ok() {
                return Err(t.error("generic array dimension mismatch"));
            }
            let mut inner = actual.clone();
            inner.dimensions.remove(0);
            return self.constrain(
                t,
                self.db.templates.arguments[&formal.offset][0],
                &inner,
                vars,
            );
        }
        let args = self
            .db
            .templates
            .arguments
            .get(&formal.offset)
            .map_or(&[][..], Vec::as_slice);
        if !actual.dimensions.is_empty()
            || self.db.names.get(formal.text) != Some(&actual.leaf)
            || args.len() != actual.arguments.len()
        {
            return Err(t.error("generic nominal argument mismatch"));
        }
        for (&f, a) in args.iter().zip(&actual.arguments) {
            self.constrain(t, f, a, vars)?;
        }
        Ok(())
    }
    fn anchors(&mut self, e: &E<'a>, env: &Env<'a>) -> Result<Constraint> {
        self.db.charge(e.site(), 1)?;
        match e {
            E::Atom(t) if t.kind == "number" => {
                return Ok(Constraint {
                    literal: true,
                    ..Default::default()
                })
            }
            E::Negate(_, x) if matches!(**x,E::Atom(n) if n.kind=="number") => {
                return Ok(Constraint {
                    literal: true,
                    negative: true,
                    ..Default::default()
                })
            }
            E::Binary(op, l, r) if !op.comparison() && op.text != "&&" => {
                let mut combined = Constraint {
                    arithmetic: true,
                    ..Default::default()
                };
                for x in [l, r] {
                    let mut h = self.anchors(x, env)?;
                    h.exact = h.exact.map(|a| self.family(a));
                    combined.merge(*op, h)?;
                }
                return Ok(combined);
            }
            E::Call(None, t, xs) => {
                let f = self
                    .functions
                    .get(t.text)
                    .ok_or_else(|| t.error("unknown source call"))?;
                let output = f.result.name.text;
                if self
                    .db
                    .templates
                    .parameters
                    .get(&f.name.offset)
                    .is_some_and(|p| p.iter().any(|k| k.text == output))
                    && !f
                        .parameters
                        .iter()
                        .any(|(_, p)| self.db.templates.arguments.contains_key(&p.name.offset))
                {
                    let mut h = Constraint::default();
                    for (x, (_, p)) in xs.iter().zip(&f.parameters) {
                        if p.name.text == output {
                            h.merge(*t, self.anchors(x, env)?)?;
                        }
                    }
                    return Ok(h);
                }
            }
            _ => (),
        }
        Ok(Constraint::fixed(self.expr(e, env, None)?))
    }
    fn call(
        &mut self,
        t: Token<'a>,
        xs: &[E<'a>],
        env: &Env<'a>,
        expected: Option<&Ty>,
    ) -> Result<Ty> {
        let f = *self
            .functions
            .get(t.text)
            .ok_or_else(|| t.error("unknown generic target"))?;
        let d = f.name.offset;
        let params = self
            .db
            .templates
            .parameters
            .get(&d)
            .map_or(&[][..], Vec::as_slice);
        self.db.charge(t, params.len() + xs.len())?;
        if xs.len() != f.parameters.len() {
            return Err(t.error("invalid invocation arity"));
        }
        let mut vars: Map<_, _> = params
            .iter()
            .map(|p| (p.text, Constraint::default()))
            .collect();
        for (x, (_, p)) in xs.iter().zip(&f.parameters) {
            if let Some(v) = vars.get_mut(p.name.text) {
                v.merge(t, self.anchors(x, env)?)?;
            } else if self.db.templates.arguments.contains_key(&p.name.offset) {
                let actual = self.expr(x, env, None)?;
                self.constrain(t, p.name, &actual, &mut vars)?;
            }
        }
        if let Some(ty) = expected.filter(|_| {
            self.db
                .templates
                .arguments
                .contains_key(&f.result.name.offset)
        }) {
            self.constrain(t, f.result.name, ty, &mut vars)?;
        }
        let mut args = vec![];
        for p in params {
            let h = vars
                .remove(p.text)
                .ok_or_else(|| t.error("duplicate parameter"))?;
            let ty = if let Some(a) = h.exact {
                a
            } else if let Some(a) = expected.filter(|_| p.text == f.result.name.text) {
                self.db.validate(t, a, 0)?;
                if h.arithmetic {
                    self.family(a.clone())
                } else {
                    a.clone()
                }
            } else if h.literal {
                scalar(if h.negative {
                    Head::Integer
                } else {
                    Head::Natural
                })
            } else {
                return Err(t.error("unjustified specialization argument"));
            };
            args.push(ty)
        }
        let target = *self.rows[self.owner]
            .calls
            .get(&t.offset)
            .ok_or_else(|| t.error("missing original edge"))?;
        let row = &self.rows[target];
        if row.declaration != d || row.arguments != args {
            return Err(t.error("specialization disagrees with original invocation"));
        }
        if self.verified.insert(t.offset, target).is_none() {
            for (x, (_, p)) in xs.iter().zip(&f.parameters) {
                let formal = self.resolve(p.name, d, &args)?;
                self.expr(x, env, Some(&formal))?;
            }
        }
        self.resolve(f.result.name, d, &args)
    }
    fn expr(&mut self, e: &E<'a>, env: &Env<'a>, expected: Option<&Ty>) -> Result<Ty> {
        let t = e.site();
        self.db.charge(t, 1)?;
        match e {
            E::Call(None, n, xs) => self.call(*n, xs, env, expected),
            E::Atom(n) if n.boolean() => Ok(scalar(Head::Bool)),
            E::Atom(n) if n.kind == "number" => {
                Ok(expected.cloned().unwrap_or_else(|| scalar(Head::Natural)))
            }
            E::Atom(n) if env.contains_key(n.text) => self.path(*n, env),
            E::Atom(n) if self.syntax.literals.contains_key(&n.offset) => {
                let items = &self.syntax.literals[&n.offset];
                let mut element = expected.cloned();
                if let Some(ty) = &mut element {
                    if ty.dimensions.is_empty() {
                        return Err(t.error("expected array type"));
                    }
                    ty.dimensions.remove(0);
                }
                let mut first = None;
                for (_, x) in items {
                    let ty = self.expr(x, env, element.as_ref())?;
                    first.get_or_insert(ty);
                }
                let mut ty = element
                    .or(first)
                    .ok_or_else(|| t.error("missing array element context"))?;
                ty.dimensions.insert(0, items.len() as u128);
                self.db.validate(t, &ty, 0)?;
                Ok(ty)
            }
            E::Atom(n) => self.local(*n),
            E::Field(base, k) => {
                if matches!(**base,E::Atom(n) if self.db.names.contains_key(n.text)) {
                    self.local(base.site())
                } else {
                    let ty = self.expr(base, env, None)?;
                    self.field(*k, &ty)
                }
            }
            E::Construct(base, fields) => {
                let ty = self.expr(base, env, None)?;
                for (k, x) in fields {
                    let field = self.field(*k, &ty)?;
                    self.expr(x, env, Some(&field))?;
                }
                Ok(ty)
            }
            E::Negate(_, x) => {
                let ty = scalar(Head::Integer);
                self.expr(x, env, Some(&ty))?;
                Ok(ty)
            }
            E::Binary(op, l, r) => {
                let mut h = self.anchors(l, env)?;
                let b = self.anchors(r, env)?;
                let ty = h
                    .exact
                    .take()
                    .or(b.exact)
                    .map(|ty| self.family(ty))
                    .or_else(|| expected.filter(|_| !op.comparison()).cloned())
                    .unwrap_or_else(|| {
                        scalar(if h.negative || b.negative {
                            Head::Integer
                        } else {
                            Head::Natural
                        })
                    });
                self.expr(l, env, Some(&ty))?;
                self.expr(r, env, Some(&ty))?;
                Ok(if op.comparison() || op.text == "&&" {
                    scalar(Head::Bool)
                } else {
                    self.family(ty)
                })
            }
            _ => Err(t.error("unsupported generic operand")),
        }
    }
    fn block(&mut self, b: &Block<'a>, env: &mut Env<'a>, result: &Ty) -> Result<()> {
        for stmt in &b.statements {
            match stmt {
                S::Bind {
                    name,
                    annotation,
                    value,
                    ..
                } => {
                    let expected = annotation.map(|a| self.local(a.name)).transpose()?;
                    let ty = self.expr(value, env, expected.as_ref())?;
                    env.insert(name.text, expected.unwrap_or(ty));
                }
                S::Set { name, value } => {
                    let ty = self.path(*name, env)?;
                    self.expr(value, env, Some(&ty))?;
                }
                S::While {
                    condition, body, ..
                } => {
                    self.expr(condition, env, Some(&scalar(Head::Bool)))?;
                    self.arm(body, env, result)?;
                }
                S::Branch { branch, .. } => self.exit(branch, env, result)?,
                S::FieldSet(t, ..) | S::Close(t, ..) => {
                    return Err(t.error("unsupported aggregate statement"))
                }
            }
        }
        self.exit(&b.exit, env, result)
    }
    fn arm(&mut self, b: &Block<'a>, env: &Env<'a>, result: &Ty) -> Result<()> {
        for v in env.values() {
            self.db.validate(self.site, v, 0)?;
        }
        self.block(b, &mut env.clone(), result)
    }
    fn exit(&mut self, e: &Exit<'a>, env: &Env<'a>, result: &Ty) -> Result<()> {
        match e {
            Exit::Return(x) => {
                self.expr(x, env, Some(result))?;
            }
            Exit::When { condition, .. } => {
                self.expr(condition, env, Some(&scalar(Head::Bool)))?;
            }
            _ => (),
        }
        if let Some(arms) = e.arms() {
            for b in arms {
                self.arm(b, env, result)?;
            }
        }
        Ok(())
    }
}
