//! Resolve template operations before any instance is requested. Reads name
//! their binding, not a local spelling. A subsequent use on a continuing
//! path requires a legal copy. Explicit loans do not consume their owner.
use super::*;
use crate::{
    instance::{Requirements, Rule as R},
    parser::{Block, Exit, Expression as E, Statement as S},
};
type Scope<'a> = Map<&'a str, Site>;
struct Collector<'a, 'p> {
    arrays: Option<&'p crate::parser::arrays::Syntax<'a>>,
    functions: Scope<'a>,
    composites: Scope<'a>,
    ops: Vec<(Site, R)>,
    used: Set<Site>,
    remaining: usize,
}
impl<'a> Collector<'a, '_> {
    fn path(&mut self, t: Token<'a>, env: &Scope<'a>) -> Result<()> {
        use crate::parser::arrays::Access;
        let Some(s) = self.arrays else { return Ok(()) };
        for step in s
            .accesses
            .get(&t.offset)
            .into_iter()
            .chain(s.suffixes.get(&t.offset).into_iter().flatten())
        {
            match step {
                Access::Index(open, e) => {
                    self.emit(*open, R::Select(e.site().offset))?;
                    self.expr(e, env)?;
                }
                Access::Field(k) | Access::Length(k) => self.emit(*k, R::Select(t.offset))?,
            }
        }
        Ok(())
    }
    fn emit(&mut self, t: Token, r: R) -> Result<()> {
        self.remaining = self.remaining.checked_sub(1).ok_or_else(|| capacity(t))?;
        self.ops.push((t.offset, r));
        Ok(())
    }
    fn expr(&mut self, e: &E<'a>, env: &Scope<'a>) -> Result<()> {
        let t = e.site();
        match e {
            E::Atom(n) => {
                if let Some(items) = self.arrays.and_then(|s| s.literals.get(&n.offset)) {
                    self.emit(
                        t,
                        R::Construct(
                            items
                                .iter()
                                .map(|(k, e)| (k.offset, e.site().offset))
                                .collect(),
                        ),
                    )?;
                    for (_, e) in items {
                        self.expr(e, env)?;
                    }
                    return Ok(());
                }
                let rule = if n.kind == "number" || n.boolean() {
                    R::Literal
                } else if let Some(&v) = env.get(n.text) {
                    if self.used.insert(v) {
                        R::Take(v)
                    } else {
                        R::Copy(v)
                    }
                } else if let Some(&v) = self.composites.get(n.text) {
                    R::Type(v)
                } else {
                    return Err(
                        n.error(format!("unknown value '{}' in generic declaration", n.text))
                    );
                };
                self.emit(t, rule)?;
                self.path(*n, env)
            }
            E::Borrow(n, kind) => {
                let root = *env
                    .get(n.text)
                    .ok_or_else(|| n.error("unknown loan origin"))?;
                self.emit(
                    t,
                    R::Borrow(root, *kind == crate::parser::BorrowKind::Exclusive),
                )
            }
            E::Negate(_, x) => {
                self.emit(t, R::Negate(x.site().offset))?;
                self.expr(x, env)
            }
            E::Binary(op, x, y) => {
                let (a, b) = (x.site().offset, y.site().offset);
                let rule = match op.text {
                    "==" | "!=" => R::Equality(op.text.into(), a, b),
                    "&&" => R::And(a, b),
                    _ if op.comparison() => R::Order(op.text.into(), a, b),
                    _ => R::Arithmetic(op.text.into(), a, b),
                };
                self.emit(t, rule)?;
                self.expr(x, env)?;
                self.expr(y, env)
            }
            E::Field(base, _) => {
                self.emit(t, R::Select(base.site().offset))?;
                self.expr(base, env)
            }
            E::Construct(base, fields) => {
                self.emit(
                    t,
                    R::Construct(
                        fields
                            .iter()
                            .map(|(k, x)| (k.offset, x.site().offset))
                            .collect(),
                    ),
                )?;
                self.expr(base, env)?;
                for (_, x) in fields {
                    self.expr(x, env)?
                }
                Ok(())
            }
            E::Call(None, f, xs) => {
                let d = *self
                    .functions
                    .get(f.text)
                    .ok_or_else(|| f.error(format!("unknown function '{}'", f.text)))?;
                self.emit(
                    t,
                    R::Invoke(d, xs.iter().map(|x| x.site().offset).collect()),
                )?;
                for x in xs {
                    self.expr(x, env)?
                }
                Ok(())
            }
            _ => Err(t.error("unsupported authority in generic declaration")),
        }
    }
    fn block(&mut self, b: &Block<'a>, mut env: Scope<'a>) -> Result<bool> {
        let mut continues = true;
        for stmt in &b.statements {
            match stmt {
                S::Bind {
                    name,
                    mutable,
                    value,
                    ..
                } => {
                    self.emit(*name, R::Bind(value.site().offset, *mutable))?;
                    self.expr(value, &env)?;
                    if env.insert(name.text, name.offset).is_some() {
                        return Err(name.error("duplicate binding"));
                    }
                }
                S::Set { name, value } | S::FieldSet(name, _, value) => {
                    let root = *env
                        .get(name.text)
                        .ok_or_else(|| name.error("unknown assignment target"))?;
                    let path = if let S::FieldSet(_, path, _) = stmt {
                        path.iter().map(|k| k.offset).collect()
                    } else {
                        vec![]
                    };
                    self.emit(*name, R::Replace(root, path, value.site().offset))?;
                    self.path(*name, &env)?;
                    self.expr(value, &env)?;
                    if matches!(stmt, S::Set { .. }) {
                        self.used.remove(&root);
                    }
                }
                S::Branch { branch, .. } => continues &= self.exit(branch, &env)?,
                S::While {
                    site,
                    condition,
                    body,
                } => {
                    self.emit(*site, R::Loop(condition.site().offset))?;
                    self.remaining = self
                        .remaining
                        .checked_sub(env.len() + self.used.len())
                        .ok_or_else(|| capacity(*site))?;
                    self.used.extend(env.values().copied());
                    let header = self.used.clone();
                    self.expr(condition, &env)?;
                    self.block(body, env.clone())?;
                    self.used = header;
                    self.emit(*site, R::End)?;
                }
                S::Close(t, _) => return Err(t.error("unsupported resource operation")),
            }
        }
        continues &= self.exit(&b.exit, &env)?;
        Ok(continues)
    }
    fn exit(&mut self, e: &Exit<'a>, env: &Scope<'a>) -> Result<bool> {
        let t = match e {
            Exit::Return(x) => {
                self.emit(x.site(), R::Transfer)?;
                self.expr(x, env)?;
                return Ok(false);
            }
            Exit::ReturnUnit(t) => return self.emit(*t, R::ReturnUnit).map(|_| false),
            Exit::Unreachable(t) => return self.emit(*t, R::Unreachable).map(|_| false),
            Exit::Fallthrough(t) => return self.emit(*t, R::Fallthrough).map(|_| true),
            Exit::Break { site, header } => {
                return self.emit(*site, R::Break(header.offset)).map(|_| false)
            }
            Exit::Continue { site, header } => {
                return self.emit(*site, R::Continue(header.offset)).map(|_| false)
            }
            Exit::If {
                name, op, bound, ..
            } => {
                let v = *env
                    .get(name.text)
                    .ok_or_else(|| name.error("unknown guard value"))?;
                self.emit(*op, R::Test(v, op.text.into(), *bound))?;
                *op
            }
            Exit::When { condition, .. } => {
                self.emit(condition.site(), R::Observe)?;
                self.expr(condition, env)?;
                condition.site()
            }
            Exit::Open { name: t, .. } | Exit::Shadow(t, _) => {
                return Err(t.error("unsupported authority in generic declaration"))
            }
        };
        let [yes, no] = e.arms().unwrap();
        self.remaining = self
            .remaining
            .checked_sub(self.used.len())
            .ok_or_else(|| capacity(t))?;
        let before = self.used.clone();
        let left = self.block(yes, env.clone())?;
        let then = std::mem::replace(&mut self.used, before);
        self.emit(t, R::Else)?;
        let right = self.block(no, env.clone())?;
        let [left, right] = e.continuing_arms(left, right);
        if !right {
            self.used.clear();
        }
        if left {
            self.used.extend(then);
        }
        self.emit(t, R::End)?;
        Ok(left || right)
    }
    fn finish(&mut self, s: &Templates, d: Site) -> Requirements {
        self.used.clear();
        Requirements {
            declaration: d,
            parameters: s.parameters[&d].iter().map(|t| t.offset).collect(),
            operations: std::mem::take(&mut self.ops),
        }
    }
}
pub(crate) fn discover<'a>(p: &Program<'a>, s: &Templates<'a>) -> Result<Vec<Requirements>> {
    let mut c = Collector {
        arrays: p.arrays.as_ref(),
        functions: Map::new(),
        composites: p
            .composites
            .iter()
            .map(|v| (v.name.text, v.name.offset))
            .collect(),
        ops: vec![],
        used: Set::new(),
        remaining: crate::budget::TOKENS,
    };
    for f in &p.functions {
        if c.functions.insert(f.name.text, f.name.offset).is_some() {
            return Err(f.name.error("duplicate function"));
        }
    }
    let mut out = vec![];
    for d in &p.composites {
        if !s.parameters.contains_key(&d.name.offset) {
            continue;
        }
        for (k, t) in d
            .fields
            .iter()
            .chain(d.variants.iter().flat_map(|(_, fs)| fs))
        {
            c.emit(*k, R::Field(t.offset))?;
        }
        if let Some(e) = &d.contract {
            c.emit(e.site(), R::Contract)?;
            c.expr(e, &Map::from([("itself", d.name.offset)]))?;
        }
        out.push(c.finish(s, d.name.offset));
    }
    for f in &p.functions {
        if !s.parameters.contains_key(&f.name.offset) {
            continue;
        }
        let mut env = Map::new();
        c.emit(f.name, R::OwnershipV1)?;
        for (name, ty) in &f.parameters {
            if let Some(kind) = ty.borrow {
                c.emit(
                    *name,
                    R::Reference(kind == crate::parser::BorrowKind::Exclusive),
                )?;
            }
            if env.insert(name.text, name.offset).is_some() {
                return Err(name.error("duplicate parameter"));
            }
        }
        c.block(&f.body, env)?;
        out.push(c.finish(s, f.name.offset));
    }
    Ok(out)
}
