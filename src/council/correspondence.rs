//! A consuming proof checker for structural operations. Each scalar local is
//! introduced once by the witness. The simulation relates a source place
//! (declaration path) to those locals, not to an offset in a frame. There is
//! no search, translation entry point, or executable output from this pass.
use super::{
    relations::{Context, Form},
    structure::{self, Proposition},
};
use crate::structural::{Op, Term, Ty};
use crate::{
    lexer::Token,
    parser::{Block, Composite, Exit, Expression as E, Program, Statement as S},
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
type Check<T> = Result<T, &'static str>;
fn require(ok: bool) -> Check<()> {
    ok.then_some(()).ok_or("invalid composite correspondence")
}
#[derive(Clone, Default)]
struct Place<'a> {
    ty: &'a str,
    text: Term,
    tags: Set<usize>,
    members: Map<usize, Place<'a>>,
    origin: Option<usize>,
    form: Option<Form>,
}
type Env<'a> = Map<&'a str, Place<'a>>;
impl<'a> Place<'a> {
    fn scalar(ty: &'a str, text: Term) -> Self {
        Self {
            ty,
            text,
            ..Self::default()
        }
    }
    fn each(&mut self, f: &mut impl FnMut(&mut Self) -> Check<()>) -> Check<()> {
        if !self.text.is_empty() {
            f(self)?
        }
        for x in self.members.values_mut() {
            x.each(f)?
        }
        Ok(())
    }
    fn join(&mut self, other: &Self) -> Check<()> {
        require(self.ty == other.ty && self.text == other.text)?;
        self.tags.extend(&other.tags);
        if self.form != other.form {
            self.form = None;
        }
        for (id, v) in &mut self.members {
            v.join(other.members.get(id).ok_or("missing join field")?)?
        }
        Ok(())
    }
}
struct Witness<'a> {
    imported: &'a super::interface::Imports,
    p: &'a Program<'a>,
    rest: &'a [Op],
    used: Set<usize>,

    result_ids: usize,
    fuel: usize,
    facts: Context,
    assumptions: Set<Proposition>,
    predicates: Map<usize, Op>,
    prototype: bool,
}
impl<'a> Witness<'a> {
    fn charge(&mut self) -> Check<()> {
        self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or("correspondence budget exceeded")?;
        Ok(())
    }
    fn eat(&mut self, expected: Op) -> Check<()> {
        if !self.prototype {
            let (op, rest) = self
                .rest
                .split_first()
                .ok_or("missing structural operation")?;
            require(op == &expected)?;
            self.rest = rest;
        }
        Ok(())
    }
    fn fresh(&mut self) -> Check<Term> {
        if self.prototype {
            return Ok(Term::Empty);
        }
        let Some(
            Op::Bind(Term::Local(id), ..)
            | Op::Input(Term::Local(id), _)
            | Op::Publish(Term::Local(id), ..),
        ) = self.rest.first()
        else {
            return Err("missing coordinate declaration");
        };
        require(self.used.insert(*id))?;
        Ok(Term::Local(*id))
    }
    fn decl(&self, ty: &str) -> Option<&'a Composite<'a>> {
        self.p.composites.iter().find(|d| d.name.text == ty)
    }
    fn base(&self, ty: &'a str) -> &'a str {
        self.p
            .types
            .iter()
            .find(|r| r.name.text == ty)
            .map_or(ty, |r| r.base.text)
    }
    fn schema(&mut self, ty: &'a str, depth: usize) -> Check<Place<'a>> {
        self.charge()?;
        require(depth <= 32)?;
        let Some(d) = self.decl(ty) else {
            let text = match self.base(ty) {
                "unit" => Term::Unit,
                "bool" => "false".into(),
                "natural" | "integer" => Term::number(
                    self.p
                        .types
                        .iter()
                        .find(|r| r.name.text == ty)
                        .and_then(super::interval::domain)
                        .and_then(|d| d.representative())
                        .unwrap_or_default(),
                ),

                _ => return Err("nonpublic coordinate"),
            };
            return Ok(Place::scalar(ty, text));
        };
        let mut v = Place::scalar(ty, Term::Empty);
        if !d.variants.is_empty() {
            v.tags = (0..d.variants.len()).collect();
            v.text = "0".into()
        }
        for fs in std::iter::once(&d.fields).chain(d.variants.iter().map(|(_, fs)| fs)) {
            let mut names = Set::new();
            for (k, t) in fs {
                require(names.insert(k.text))?;
                v.members.insert(k.offset, self.schema(t.text, depth + 1)?);
            }
        }
        Ok(v)
    }
    fn index(&self, v: &Place, k: Token) -> Check<usize> {
        let d = self.decl(v.ty).ok_or("scalar field access")?;
        let fields = if d.variants.is_empty() {
            &d.fields
        } else {
            require(v.tags.len() == 1)?;
            &d.variants[*v.tags.first().unwrap()].1
        };
        fields
            .iter()
            .find(|(n, _)| n.text == k.text)
            .map(|(n, _)| n.offset)
            .ok_or("inactive field")
    }
    fn tag(&self, e: &E) -> Option<(&'a str, usize)> {
        let E::Field(base, k) = e else { return None };
        let E::Atom(n) = **base else { return None };
        let d = self.decl(n.text)?;
        Some((
            d.name.text,
            d.variants.iter().position(|(t, _)| t.text == k.text)?,
        ))
    }
    fn capture(&mut self, v: &mut Place<'a>, mutable: bool, typed: bool) -> Check<()> {
        let group = self.decl(v.ty).is_some();
        v.each(&mut |x| {
            let ty = if !x.tags.is_empty() {
                "natural"
            } else if group {
                self.base(x.ty)
            } else {
                x.ty
            };
            let write = mutable && ty != "unit";
            let id = self.fresh()?;
            let ann = if (group || typed) && !matches!(ty, "" | "unit") {
                Some(ty.into())
            } else {
                None
            };
            self.eat(Op::Bind(id.clone(), write, ann, x.text.clone()))?;
            x.text = id;
            if mutable {
                x.origin = None
            }
            Ok(())
        })
    }
    fn invoke(&mut self, n: Token, args: &[E<'a>], env: &Env<'a>) -> Check<Place<'a>> {
        let f = self
            .p
            .functions
            .iter()
            .find(|f| f.name.text == n.text)
            .ok_or("unknown function")?;
        require(f.parameters.len() == args.len())?;
        let mut inputs = vec![];
        for ((_, t), e) in f.parameters.iter().zip(args) {
            let mut x = self.eval(e, env)?;
            self.expect(&mut x, t.name.text)?;
            if self.decl(x.ty).is_none() {
                self.capture(&mut x, false, true)?
            }
            x.each(&mut |v| {
                self.charge()?;
                inputs.push(v.text.clone());
                Ok(())
            })?;
        }
        let call = Term::Call(f.name.offset, inputs);
        let ty = f.result.name.text;
        if self.decl(ty).is_none() {
            return Ok(Place::scalar(ty, call));
        }
        let mut v = self.schema(ty, 0)?;

        let done = self.fresh()?;
        self.eat(Op::Bind(done.clone(), false, None, call))?;
        let mut slot = 0;
        v.each(&mut |x| {
            if x.ty == "unit" {
                x.text = done.clone();
                return Ok(());
            }

            x.text = self.fresh()?;
            self.eat(Op::Bind(
                x.text.clone(),
                false,
                None,
                Term::Read(f.name.offset, slot),
            ))?;
            slot += 1;
            Ok(())
        })?;
        // The live call edge supplies the verified nominal postcondition.
        // Allocate distinct atoms even for two calls of the same function.
        v.each(&mut |x| {
            self.charge()?;
            self.result_ids += 1;
            let id = usize::MAX - self.result_ids;
            x.origin = Some(id);
            x.form = Some(Form::arg(id));
            if self.base(x.ty) == "natural" {
                if let Some(d) = self
                    .p
                    .types
                    .iter()
                    .find(|r| r.name.text == x.ty)
                    .and_then(super::interval::domain)
                {
                    self.facts.natural(id, d.range.1);
                }
            }
            Ok(())
        })?;
        self.instantiate(&v)?;
        if let Some(tags) = structure::result_tags(self.p, n.text) {
            v.tags = tags
        }
        Ok(v)
    }
    fn expect(&self, x: &mut Place<'a>, ty: &'a str) -> Check<()> {
        if self.decl(ty).is_some() || self.decl(x.ty).is_some() || ty == "unit" || x.ty == "unit" {
            require(x.ty == ty)?
        }
        x.ty = ty;
        Ok(())
    }
    fn construct(
        &mut self,
        base: &E<'a>,
        args: &[(Token<'a>, E<'a>)],
        env: &Env<'a>,
    ) -> Check<Place<'a>> {
        let mut v = if let Some((ty, i)) = self.tag(base) {
            let mut v = self.schema(ty, 0)?;
            v.tags = [i].into();
            let d = self.decl(ty).ok_or("missing alternative")?;
            self.eat(Op::Variant(base.site().offset, d.variants[i].0.offset))?;
            v.text = Term::number(i);
            v
        } else {
            let E::Atom(n) = base else {
                return Err("invalid product");
            };
            let v = self.schema(n.text, 0)?;
            require(v.text.is_empty())?;
            v
        };
        let d = self.decl(v.ty).ok_or("unknown constructor")?;
        let count = v
            .tags
            .first()
            .map_or(d.fields.len(), |i| d.variants[*i].1.len());
        require(count == args.len())?;
        let mut seen = Set::new();
        for (k, e) in args {
            let id = self.index(&v, *k)?;
            require(seen.insert(id))?;
            self.eat(Op::Init(k.offset, id))?;
            let mut x = self.eval(e, env)?;
            self.expect(&mut x, v.members[&id].ty)?;
            if self.decl(x.ty).is_none() {
                self.capture(&mut x, false, true)?
            }
            v.members.insert(id, x);
        }
        self.contract(&v)?;
        Ok(v)
    }
    fn eval(&mut self, e: &E<'a>, env: &Env<'a>) -> Check<Place<'a>> {
        self.charge()?;
        match e {
            E::Atom(n) if n.boolean() => Ok(Place::scalar("bool", n.text.into())),
            E::Atom(n) if n.kind == "number" => {
                let mut x = Place::scalar("", n.text.into());
                x.form = n.integer().ok().map(Form::literal);
                Ok(x)
            }
            E::Atom(n) => env.get(n.text).cloned().ok_or("unbound source name"),
            E::Construct(base, args) => self.construct(base, args, env),
            E::Field(..) if self.tag(e).is_some() => self.construct(e, &[], env),
            E::Field(base, k) => {
                let v = self.eval(base, env)?;
                let id = self.index(&v, *k)?;
                self.eat(Op::Project(k.offset, id))?;
                Ok(v.members[&id].clone())
            }
            E::Negate(_, a) => {
                let x = self.eval(a, env)?;
                require(self.decl(x.ty).is_none())?;
                Ok(Place::scalar("integer", Term::Negative(Box::new(x.text))))
            }
            E::Call(None, n, args) => self.invoke(*n, args, env),
            E::Call(Some(module), name, args) => {
                require(self.p.imports.iter().any(|t| t.text == module.text))?;
                let ty = *self
                    .imported
                    .get(&(module.text.into(), name.text.into()))
                    .ok_or("missing exported scalar interface")?;
                let mut inputs = vec![];
                for arg in args {
                    let mut x = self.eval(arg, env)?;
                    require(self.decl(x.ty).is_none())?;
                    if x.text.complex() {
                        self.capture(&mut x, false, false)?
                    }
                    inputs.push(x.text)
                }
                Ok(Place::scalar(
                    ty,
                    Term::Import(module.text.into(), name.text.into(), inputs),
                ))
            }
            E::Binary(op, l, r) => {
                let mut a = self.eval(l, env)?;
                if let Some((ty, i)) = self.tag(r) {
                    require(a.ty == ty && matches!(op.text, "==" | "!="))?;
                    return Ok(Place::scalar(
                        "bool",
                        a.text.binary(op.text, &Term::number(i)),
                    ));
                }
                require(op.text != "&&")?;
                // A left expression that might call must already have been evaluated
                // before any administrative steps for its right operand.
                let complex = a.text.complex() && self.decl(a.ty).is_none();
                let captured = complex
                    && matches!(self.rest.first(),Some(Op::Bind(_,false,None,x)) if x==&a.text);
                if captured {
                    self.capture(&mut a, false, false)?
                }
                let before = self.rest;
                let b = self.eval(r, env)?;
                if self.decl(a.ty).is_some() || self.decl(b.ty).is_some() {
                    require(a.ty == b.ty && matches!(op.text, "==" | "!="))?;

                    let flag = self.fresh()?;
                    self.eat(Op::Bind(flag.clone(), true, None, "true".into()))?;
                    self.compare(&a, &b, &flag)?;
                    return Ok(Place::scalar(
                        "bool",
                        if op.text == "==" {
                            flag
                        } else {
                            flag.binary("==", &"false".into())
                        },
                    ));
                }
                require(
                    !complex
                        || captured
                            == before[..before.len() - self.rest.len()].iter().any(|op| {
                                !matches!(op, Op::Project(..) | Op::Variant(..) | Op::Init(..))
                            }),
                )?;
                let ty = if op.comparison() {
                    "bool"
                } else {
                    self.base(if a.ty.is_empty() { b.ty } else { a.ty })
                };
                let mut v = Place::scalar(ty, a.text.binary(op.text, &b.text));
                if let Some((x, y)) = a.form.as_ref().zip(b.form.as_ref()) {
                    v.form = x.combine(op.text, y);
                    if ty == "natural" && a.origin.is_some() && b.origin.is_some() {
                        if let Some(m) = v.form.as_ref().and_then(|z| self.facts.modulus(z)) {
                            match op.text {
                                "+" => v.text = v.text.binary("%", &Term::number(m)),
                                "-" if self.facts.proves(&Form::literal(m - 1), ">=", y) => {
                                    v.text = a
                                        .text
                                        .binary("+", &Term::number(m))
                                        .binary("-", &b.text)
                                        .binary("%", &Term::number(m))
                                }
                                _ => (),
                            }
                        }
                    }
                }
                Ok(v)
            }
            _ => Err("unsupported structural expression"),
        }
    }
    fn compare(&mut self, a: &Place, b: &Place, flag: &Term) -> Check<()> {
        require(a.ty == b.ty)?;
        if a.ty == "unit" {
            return Ok(());
        }
        if !a.text.is_empty() {
            self.eat(Op::If(a.text.binary("!=", &b.text)))?;
            self.eat(Op::Set(flag.clone(), "false".into()))?;
            self.eat(Op::End)?
        }
        if let Some(d) = self.decl(a.ty) {
            for (k, _) in &d.fields {
                self.compare(&a.members[&k.offset], &b.members[&k.offset], flag)?
            }
            for (i, (_, fields)) in d.variants.iter().enumerate() {
                for (k, _) in fields {
                    self.eat(Op::If(a.text.binary("==", &Term::number(i))))?;
                    self.eat(Op::If(b.text.binary("==", &Term::number(i))))?;
                    self.compare(&a.members[&k.offset], &b.members[&k.offset], flag)?;
                    self.eat(Op::End)?;
                    self.eat(Op::End)?
                }
            }
        }
        Ok(())
    }
    fn proposition(&self, v: &Place, e: &E) -> Option<Proposition> {
        structure::resolve(e, &|path| {
            let mut x = v;
            for k in path {
                x = x.members.get(&self.index(x, *k).ok()?)?
            }
            x.origin
        })
    }
    fn instantiate(&mut self, v: &Place<'a>) -> Check<()> {
        let mut inputs = vec![v];
        while let Some(node) = inputs.pop() {
            if let Some(d) = self.decl(node.ty) {
                if let Some(e) = &d.contract {
                    self.relation(node, e, true)?
                }
                // Only unconditional product members contribute facts.
                for (k, _) in &d.fields {
                    inputs.push(&node.members[&k.offset])
                }
            }
        }

        Ok(())
    }
    fn contract(&mut self, v: &Place<'a>) -> Check<()> {
        if let Some(e) = self.decl(v.ty).and_then(|d| d.contract.as_ref()) {
            self.relation(v, e, false)?
        }
        Ok(())
    }
    fn relation(&mut self, v: &Place<'a>, e: &E<'a>, input: bool) -> Check<()> {
        let E::Binary(op, l, r) = e else {
            return Err("missing predicate");
        };
        if op.text == "&&" {
            self.relation(v, l, input)?;
            return self.relation(v, r, input);
        }
        let fact = self.proposition(v, e);
        if input {
            if let Some(f) = fact {
                self.facts.assume(&f);
                self.assumptions.insert(f);
            }
            return Ok(());
        }
        let env = Map::from([("itself", v.clone())]);
        let a = self.eval(l, &env)?;
        let b = self.eval(r, &env)?;
        let base = self.base(if a.ty.is_empty() { b.ty } else { a.ty });
        require(
            matches!(base, "natural" | "integer")
                && [a.ty, b.ty]
                    .iter()
                    .all(|&s| s.is_empty() || self.base(s) == base),
        )?;
        let (mut x, mut y) = (a.text, b.text);
        let id = self.fresh()?;
        if fact.is_some_and(|p| self.assumptions.contains(&p))
            || a.form
                .as_ref()
                .zip(b.form.as_ref())
                .is_some_and(|(x, y)| self.facts.predicate(x, op.text, y))
        {
            return self.eat(Op::Bind(id, false, None, x.binary(op.text, &y)));
        }
        let number = |x: &E| matches!(x,E::Atom(t) if t.kind=="number");
        if op.text == "==" && (number(l) || number(r)) {
            if number(l) {
                std::mem::swap(&mut x, &mut y)
            }
            let ty = Ty::Predicate(op.offset);
            self.predicates.insert(
                op.offset,
                Op::Contract(
                    ty.clone(),
                    base.into(),
                    vec![(
                        "==".into(),
                        y.literal().ok_or("nonliteral equality")?.into(),
                    )],
                ),
            );
            return self.eat(Op::Bind(id, false, Some(ty), x));
        }
        if matches!(op.text, "<" | "<=") {
            std::mem::swap(&mut x, &mut y)
        }
        let rel = match op.text {
            "==" => "Eq",
            "<" | ">" => "Gt",
            "<=" | ">=" => "Ge",
            _ => return Err("unknown relation"),
        };
        self.eat(Op::Bind(
            id,
            false,
            Some(Ty::Relation(base.into(), rel.into())),
            x.binary("-", &y),
        ))
    }
    fn update(
        &mut self,
        site: usize,
        v: &mut Place<'a>,
        path: &[Token],
        mut src: Place<'a>,
    ) -> Check<()> {
        let mut dest = &mut *v;
        let mut ids = vec![];
        for k in path {
            let id = self.index(dest, *k)?;
            ids.push(id);
            dest = dest.members.get_mut(&id).ok_or("bad path")?
        }
        self.eat(Op::Path(site, ids.clone()))?;
        self.expect(&mut src, dest.ty)?;
        if self.decl(src.ty).is_some() {
            self.capture(&mut src, false, false)?;
            self.replace(dest, &src)?;
        } else if src.ty == "unit" {
            require(!path.is_empty())?;
            return self.capture(&mut src, false, false);
        } else {
            if !path.is_empty() && self.base(src.ty) != src.ty {
                self.capture(&mut src, false, true)?
            }
            self.eat(Op::Set(dest.text.clone(), src.text))?;
            dest.form = src.form;
        }
        let mut node = &*v;
        self.contract(node)?;
        for i in ids {
            node = &node.members[&i];
            self.contract(node)?
        }
        Ok(())
    }
    fn replace(&mut self, dest: &mut Place<'a>, src: &Place) -> Check<()> {
        require(dest.ty == src.ty)?;
        if dest.ty != "unit" && !dest.text.is_empty() {
            self.eat(Op::Set(dest.text.clone(), src.text.clone()))?
        }
        dest.tags.clone_from(&src.tags);
        dest.form.clone_from(&src.form);
        for (id, x) in &mut dest.members {
            self.replace(x, src.members.get(id).ok_or("incomplete replacement")?)?
        }
        Ok(())
    }
    fn place<'b>(&self, env: &'b mut Env<'a>, e: &E) -> Option<&'b mut Place<'a>> {
        match e {
            E::Atom(t) => env.get_mut(t.text),
            E::Field(base, k) => {
                let x = self.place(env, base)?;
                let id = self.index(x, *k).ok()?;
                x.members.get_mut(&id)
            }
            _ => None,
        }
    }
    fn assume(&self, env: &mut Env<'a>, e: &E, taken: bool) -> Check<bool> {
        if let E::Binary(op, l, r) = e {
            if op.text == "&&" && taken {
                return Ok(self.assume(env, l, true)? && self.assume(env, r, true)?);
            }
            if let (Some((ty, i)), Some(x)) = (self.tag(r), self.place(env, l)) {
                require(ty == x.ty)?;
                if taken == (op.text == "==") {
                    let ok = x.tags.contains(&i);
                    x.tags = [i].into();
                    return Ok(ok);
                }
                if x.tags.len() == 1 && x.tags.contains(&i) {
                    return Ok(false);
                }
                x.tags.remove(&i);
            }
        }
        Ok(true)
    }
    fn guard(&mut self, env: &Env<'a>, e: &E<'a>) -> Check<Term> {
        if let E::Binary(op, l, r) = e {
            if op.text == "&&" {
                let left = self.guard(env, l)?;

                let b = self.fresh()?;
                self.eat(Op::Bind(b.clone(), true, None, "false".into()))?;
                self.eat(Op::If(left))?;
                let mut edge = env.clone();
                self.assume(&mut edge, l, true)?;
                let right = self.guard(&edge, r)?;
                self.eat(Op::Set(b.clone(), right))?;
                self.eat(Op::End)?;
                return Ok(b);
            }
        }
        let v = self.eval(e, env)?;
        require(self.decl(v.ty).is_none())?;
        Ok(v.text)
    }
    fn branch(
        &mut self,
        env: &mut Env<'a>,
        mutable: &Set<&'a str>,
        e: &Exit<'a>,
        ret: &'a str,
        tail: bool,
    ) -> Check<bool> {
        let [yes, no] = e.arms().ok_or("missing arms")?;
        let mut y = env.clone();
        let mut n = env.clone();
        let mut constraint = None;
        let (test, yt, nt) = match e {
            Exit::When { condition, .. } => {
                self.eat(Op::At(condition.site().offset))?;
                if let E::Binary(op, l, r) = condition {
                    if op.text == "&&"
                        && no.statements.is_empty()
                        && matches!(no.exit, Exit::Fallthrough(_))
                    {
                        for part in [l, r] {
                            let test = self.guard(&y, part)?;
                            self.eat(Op::If(test))?;
                            self.assume(&mut y, part, true)?;
                        }
                        let before = self.facts.clone();
                        if self.block(&mut y, mutable, yes, ret)? {
                            for (k, v) in env {
                                v.join(&y[k])?
                            }
                        }
                        self.facts = before;
                        self.eat(Op::End)?;
                        self.eat(Op::End)?;
                        return Ok(true);
                    }
                    let mut place = |e: &E<'a>| self.place(&mut y, e)?.form.clone();
                    constraint = Form::operand(l, &mut place)
                        .zip(Form::operand(r, &mut place))
                        .map(|(x, y)| (x, op.text, y));
                }
                (
                    self.guard(env, condition)?,
                    self.assume(&mut y, condition, true)?,
                    self.assume(&mut n, condition, false)?,
                )
            }
            Exit::If {
                name, op, bound, ..
            } => {
                let v = env.get(name.text).ok_or("unknown guard")?;
                constraint = v.form.clone().map(|x| (x, op.text, Form::literal(*bound)));
                self.eat(Op::At(name.offset))?;
                require(self.decl(v.ty).is_none())?;
                (v.text.binary(op.text, &Term::number(bound)), true, true)
            }
            _ => return Err("invalid control edge"),
        };
        if tail
            && !nt
            && no.statements.is_empty()
            && matches!(no.exit, Exit::Fallthrough(_))
            && matches!(yes.exit, Exit::Return(_) | Exit::ReturnUnit(_))
        {
            return self.block(&mut y, mutable, yes, ret);
        }
        let test = if !nt && tail {
            "true".into()
        } else if !yt {
            "false".into()
        } else {
            test
        };
        self.eat(Op::If(test))?;
        let before = self.facts.clone();
        let mut live = vec![];
        let mut continuing = vec![];
        for (state, arm, taken, reachable) in [(&mut y, yes, true, yt), (&mut n, no, false, nt)] {
            self.facts = before.clone();
            if !taken {
                self.eat(Op::End)?;
                self.eat(Op::Else)?
            }
            if let Some((a, op, b)) = &constraint {
                self.facts.guard(a, op, b, taken)
            }
            if self.block(state, mutable, arm, ret)? && reachable {
                live.push(state);
                continuing.push(std::mem::take(&mut self.facts));
            }
        }
        self.facts = before;
        self.facts.resume(continuing.into_iter());
        self.eat(Op::End)?;
        for (name, v) in env {
            if let Some(first) = live.first() {
                *v = first[name].clone()
            }
            if let Some(second) = live.get(1) {
                v.join(&second[name])?
            }
        }
        Ok(!live.is_empty())
    }
    fn block(
        &mut self,
        env: &mut Env<'a>,
        writes: &Set<&'a str>,
        b: &Block<'a>,
        ret: &'a str,
    ) -> Check<bool> {
        let mut mutable = writes.clone();
        for (i, s) in b.statements.iter().enumerate() {
            self.charge()?;
            match s {
                S::Bind {
                    name,
                    annotation,
                    value,
                    mutable: w,
                } => {
                    self.eat(Op::At(name.offset))?;
                    let mut x = self.eval(value, env)?;
                    if let Some(t) = annotation {
                        require(t.borrow.is_none() && t.inner.is_none() && t.name.text != "unit")?;
                        self.schema(t.name.text, 0)?;
                        self.expect(&mut x, t.name.text)?
                    }
                    if x.ty.is_empty() {
                        x.ty = "natural"
                    }
                    let typed = annotation.is_some() || self.base(x.ty) != x.ty;
                    self.capture(&mut x, *w, typed)?;
                    require(self.decl(name.text).is_none() && env.insert(name.text, x).is_none())?;
                    if *w {
                        mutable.insert(name.text);
                    }
                }
                S::Set { name, value } | S::FieldSet(name, _, value) => {
                    require(mutable.contains(name.text))?;
                    let src = self.eval(value, env)?;
                    let path = if let S::FieldSet(_, path, _) = s {
                        path.as_slice()
                    } else {
                        &[]
                    };
                    self.update(
                        name.offset,
                        env.get_mut(name.text).ok_or("unknown destination")?,
                        path,
                        src,
                    )?
                }
                S::Branch { branch, .. } => {
                    self.branch(
                        env,
                        &mutable,
                        branch,
                        ret,
                        i + 1 == b.statements.len() && matches!(b.exit, Exit::Fallthrough(_)),
                    )?;
                }
                S::While {
                    condition, body, ..
                } => {
                    self.eat(Op::At(condition.site().offset))?;
                    for n in &mutable {
                        let x = env.get_mut(n).ok_or("missing loop state")?;
                        x.each(&mut |v| {
                            v.form = None;
                            if let Some(d) = self.decl(v.ty) {
                                v.tags = (0..d.variants.len()).collect()
                            }
                            Ok(())
                        })?
                    }
                    let before = self.rest;
                    let guard = self.eval(condition, env)?;
                    require(
                        before[..before.len() - self.rest.len()].iter().all(|op| {
                            matches!(op, Op::Project(..) | Op::Variant(..) | Op::Init(..))
                        }) && self.decl(guard.ty).is_none(),
                    )?;
                    self.eat(Op::Loop(guard.text))?;
                    let mut edge = env.clone();
                    self.assume(&mut edge, condition, true)?;
                    let before = self.facts.clone();
                    self.block(&mut edge, &mutable, body, ret)?;
                    self.facts = before;
                    self.eat(Op::End)?;
                }
                _ => return Err("unsupported resource operation"),
            }
        }
        match &b.exit {
            Exit::Return(e) => {
                self.eat(Op::At(e.site().offset))?;
                let mut x = self.eval(e, env)?;
                self.expect(&mut x, ret)?;
                if self.decl(ret).is_some() {
                    x.each(&mut |leaf| {
                        if leaf.ty == "unit" {
                            return Ok(());
                        }
                        let id = self.fresh()?;
                        let sig = match self.decl(leaf.ty) {
                            Some(d) => Ty::Tag(d.name.offset),
                            None => leaf.ty.into(),
                        };
                        self.eat(Op::Publish(id, sig, leaf.text.clone()))
                    })?;
                    self.eat(Op::Return(None))?
                } else {
                    self.eat(Op::Return(Some(x.text)))?
                }
            }
            Exit::ReturnUnit(_) => {
                require(ret == "unit")?;
                self.eat(Op::Return(None))?
            }
            Exit::Fallthrough(_) => return Ok(true),
            Exit::Continue { .. } => self.eat(Op::Continue)?,
            Exit::Break { .. } => self.eat(Op::Break)?,
            Exit::Unreachable(_) => (),
            e => return self.branch(env, &mutable, e, ret, true),
        }
        Ok(false)
    }
    fn verify(mut self) -> Check<()> {
        let p = self.p;
        require(!p.composites.is_empty() && p.resources.is_empty())?;

        if p.composites.iter().any(|d| {
            d.fields
                .iter()
                .chain(d.variants.iter().flat_map(|(_, fs)| fs))
                .any(|(_, t)| t.text == "unit")
        }) {
            self.eat(Op::Unit)?
        }
        for r in &p.types {
            self.eat(Op::Refinement(
                r.name.offset,
                r.base.text.into(),
                r.conditions
                    .iter()
                    .map(|(op, n)| (op.text.into(), n.to_string()))
                    .collect(),
            ))?;
        }
        if p.composites.iter().any(|d| d.contract.is_some()) {
            for family in ["natural", "integer"] {
                for (rel, op) in [("Eq", "=="), ("Gt", ">"), ("Ge", ">=")] {
                    self.eat(Op::Contract(
                        Ty::Relation(family.into(), rel.into()),
                        family.into(),
                        vec![(op.into(), "0".into()), ("<=".into(), u64::MAX.to_string())],
                    ))?;
                }
            }
        }
        let mut names = Set::new();
        for d in &p.composites {
            let ty = d.name.text;
            require(
                names.insert(ty)
                    && self.base(ty) == ty
                    && !matches!(
                        ty,
                        "natural"
                            | "integer"
                            | "bool"
                            | "unit"
                            | "Unseen"
                            | "UnseenSource"
                            | "FileHandle"
                            | "FileRead"
                    ),
            )?;
            let tags: Set<_> = d.variants.iter().map(|(n, _)| n.text).collect();
            require(tags.len() == d.variants.len())?;
            let v = self.schema(ty, 0)?;
            if let Some(e) = &d.contract {
                require(predicate(e))?;
                self.prototype = true;
                self.contract(&v)?;
                self.prototype = false;
            }
            if !tags.is_empty() {
                self.eat(Op::Contract(
                    Ty::Tag(d.name.offset),
                    "natural".into(),
                    vec![("<=".into(), (tags.len() - 1).to_string())],
                ))?
            }
        }
        structure::verify(p)?;

        names.clear();
        for f in &p.functions {
            require(
                names.insert(f.name.text)
                    && f.effects.is_empty()
                    && !matches!(f.name.text, "Unseen" | "UnseenSource")
                    && f.result.inner.is_none()
                    && f.result.borrow.is_none(),
            )?;
            let ret = f.result.name.text;
            let mut shape = self.schema(ret, 0)?;
            let product = self.decl(ret).is_some();
            if f.public {
                require(
                    !product
                        && f.parameters
                            .iter()
                            .all(|(_, t)| self.decl(t.name.text).is_none()),
                )?;
            }
            let result = if product {
                require(f.name.text != "main")?;
                let mut count = 0;
                shape.each(&mut |leaf| {
                    if leaf.ty == "unit" {
                        return Ok(());
                    }
                    let sig = match self.decl(leaf.ty) {
                        Some(d) => Ty::Tag(d.name.offset),
                        None => leaf.ty.into(),
                    };
                    self.eat(Op::Slot(f.name.offset, count, sig))?;
                    count += 1;
                    Ok(())
                })?;

                "unit".into()
            } else {
                ret.into()
            };
            {
                self.charge()?;
                self.facts = Context::default();
                self.assumptions.clear();
                self.eat(Op::Function(f.name.offset, f.public, result, product))?;
                let mut env = Map::new();
                for (n, t) in &f.parameters {
                    require(
                        t.inner.is_none() && t.borrow.is_none() && self.decl(n.text).is_none(),
                    )?;
                    let mut v = self.schema(t.name.text, 0)?;
                    v.each(&mut |x| {
                        x.text = self.fresh()?;
                        let id = self.used.len();
                        x.origin = Some(id);
                        x.form = Some(Form::arg(id));
                        if let Some(d) = self.decl(x.ty) {
                            self.eat(Op::Input(x.text.clone(), Ty::Tag(d.name.offset)))?
                        } else {
                            self.eat(Op::Input(x.text.clone(), x.ty.into()))?;
                            if self.base(x.ty) == "natural" {
                                if let Some(d) = p
                                    .types
                                    .iter()
                                    .find(|r| r.name.text == x.ty)
                                    .and_then(super::interval::domain)
                                {
                                    self.facts.natural(id, d.range.1)
                                }
                            }
                        }
                        Ok(())
                    })?;
                    self.instantiate(&v)?;
                    require(env.insert(n.text, v).is_none())?;
                }

                self.block(&mut env, &Set::new(), &f.body, ret)?;
                self.eat(Op::End)?;
            }
        }
        for s in std::mem::take(&mut self.predicates).values() {
            self.eat(s.clone())?
        }
        require(self.rest.is_empty())?;
        Ok(())
    }
}
fn predicate(e: &E) -> bool {
    match e {
        E::Atom(t) => t.kind == "number" || t.text == "itself",
        E::Field(base, _) | E::Negate(_, base) => predicate(base),
        E::Binary(_, a, b) => predicate(a) && predicate(b),
        _ => false,
    }
}
pub(crate) fn check(
    p: &Program,
    ops: &[Op],
    imported: &super::interface::Imports,
) -> Result<(), String> {
    if ops.len() > crate::budget::TOKENS {
        return Err("structural capacity exceeded".into());
    }
    Witness {
        imported,
        p,
        rest: ops,
        used: Set::new(),

        result_ids: 0,
        fuel: crate::budget::TOKENS,
        facts: Context::default(),
        assumptions: Set::new(),
        predicates: Map::new(),
        prototype: false,
    }
    .verify()
    .map_err(String::from)
}
