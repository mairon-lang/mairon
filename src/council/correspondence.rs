//! A consuming proof checker for the scalar witness. Each scalar local is
//! introduced once by the witness. The simulation relates a source place
//! (declaration path) to those locals, not to an offset in a frame. There is
//! no search, translation entry point, or executable output from this pass.
//! Exact syntax for administrative steps keeps the checker fail-closed.
use super::{
    interface::Layout,
    relations::{Context, Form},
    structure::{self, Proposition},
};
use crate::{
    lexer::{self, Token},
    parser::{self, Block, Composite, Exit, Expression as E, Program, Statement as S},
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
type Check<T> = Result<T, &'static str>;
fn require(ok: bool) -> Check<()> {
    ok.then_some(()).ok_or("invalid composite correspondence")
}
#[derive(Clone, Default)]
struct Place<'a> {
    ty: &'a str,
    text: String,
    tags: Set<usize>,
    members: Map<usize, Place<'a>>,
    origin: Option<usize>,
    form: Option<Form>,
}
type Env<'a> = Map<&'a str, Place<'a>>;
impl<'a> Place<'a> {
    fn scalar(ty: &'a str, text: String) -> Self {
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
        for (id, v) in &mut self.members {
            v.join(other.members.get(id).ok_or("missing join field")?)?
        }
        Ok(())
    }
}
struct Witness<'a> {
    p: &'a Program<'a>,
    rest: &'a str,
    prefix: String,
    used: Set<usize>,
    result_ids: usize,
    fuel: usize,
    facts: Context,
    assumptions: Set<Proposition>,
    predicates: Map<usize, String>,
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
    fn eat(&mut self, s: &str) -> Check<()> {
        if !self.prototype {
            self.rest = self
                .rest
                .strip_prefix(s)
                .ok_or("unexpected scalar operation or coordinate")?
        }
        Ok(())
    }
    fn fresh(&mut self) -> Check<String> {
        if self.prototype {
            return Ok(String::new());
        }
        self.eat(&self.prefix.clone())?;
        let n = self.rest.bytes().take_while(u8::is_ascii_digit).count();
        let id = self.rest[..n]
            .parse::<usize>()
            .map_err(|_| "missing scalar identity")?;
        self.eat(&id.to_string())?;
        require(self.used.insert(id))?;
        Ok(format!("{}{id}", self.prefix))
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
                "unit" => format!("{}unit()", self.prefix),
                "bool" => "false".into(),
                "natural" | "integer" => self
                    .p
                    .types
                    .iter()
                    .find(|r| r.name.text == ty)
                    .and_then(super::interval::domain)
                    .and_then(|d| d.representative())
                    .unwrap_or_default()
                    .to_string(),
                _ => return Err("nonpublic coordinate"),
            };
            return Ok(Place::scalar(ty, text));
        };
        let mut v = Place::scalar(ty, String::new());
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
            self.eat(if write { "start " } else { "bind " })?;
            let id = self.fresh()?;
            if (group || typed) && !matches!(ty, "" | "unit") {
                self.eat(&format!(":'{ty}'"))?
            }
            self.eat(if write { " at " } else { " to " })?;
            self.eat(&x.text)?;
            self.eat("\n")?;
            x.text = id;
            if mutable {
                x.form = None;
                x.origin = None
            }
            Ok(())
        })
    }
    fn layout(&self, v: &mut Place<'a>) -> Check<Layout> {
        let mut types = vec![];
        v.each(&mut |x| {
            types.push(x.ty);
            Ok(())
        })?;
        let layout = Layout::new(self.p, &types).ok_or("invalid aggregate interface")?;
        // Check the codec law's premises independently of layout selection.
        // Each lower prefix fits strictly below the next place value. Each
        // return also has a scalar proof for every numeric digit's range.
        require(layout.digits.len() == types.len())?;
        let mut largest = 0i128;
        for (ty, d) in types.into_iter().zip(&layout.digits) {
            require(d.radix > 0 && largest.checked_add(1) == Some(d.stride))?;
            if let Some(sum) = self.decl(ty) {
                require(d.low == 0 && d.radix == sum.variants.len() as i128)?;
            } else {
                match self.base(ty) {
                    "bool" => require(d.low == 0 && d.radix == 2)?,
                    "unit" => require(d.low == 0 && d.radix == 1)?,
                    family => require(family == layout.family)?,
                }
            }
            let high = d.radix - 1;
            d.low.checked_add(high).ok_or("digit bound overflow")?;
            largest = high
                .checked_mul(d.stride)
                .and_then(|n| n.checked_add(largest))
                .ok_or("carrier overflow")?;
        }
        require(
            largest == layout.maximum
                && match layout.family {
                    "integer" => i64::try_from(largest).is_ok(),
                    "natural" => u64::try_from(largest).is_ok(),
                    _ => false,
                },
        )?;
        Ok(layout)
    }
    fn pack(&mut self, v: &mut Place<'a>) -> Check<()> {
        let decl = self
            .decl(v.ty)
            .ok_or("missing result declaration")?
            .name
            .offset;
        let layout = self.layout(v)?;
        let mut digits = layout.digits.iter().enumerate();
        let mut terms = vec![];
        v.each(&mut |x| {
            let (i, d) = digits.next().ok_or("missing digit")?;
            if x.ty == "unit" {
                return Ok(());
            }
            let b = if x.ty == "bool" {
                self.eat("start ")?;
                let b = self.fresh()?;
                self.eat(&format!(
                    ":{} at 0 if {} {{ set {b} to 1 }}\n",
                    layout.family, x.text
                ))?;
                b
            } else {
                self.eat("bind ")?;
                let b = self.fresh()?;
                self.eat(&format!(":{}slot{decl}_{i} to {}\n", self.prefix, x.text))?;
                b
            };
            terms.push(format!("(({b} - ({})) * {})", d.low, d.stride));
            Ok(())
        })?;
        self.eat("return ")?;
        if terms.is_empty() {
            self.eat("0")?
        } else {
            self.eat(&terms.join(" + "))?
        }
        self.eat("\n")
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
                inputs.push(v.text.clone());
                Ok(())
            })?;
        }
        let call = format!("'{}'({})", n.text, inputs.join(","));
        let ty = f.result.name.text;
        if self.decl(ty).is_none() {
            return Ok(Place::scalar(ty, call));
        }
        self.eat("bind ")?;
        let word = self.fresh()?;
        self.eat(&format!(" to {call}\n"))?;
        let mut v = self.schema(ty, 0)?;
        let layout = self.layout(&mut v)?;
        let mut iter = layout.digits.iter();
        v.each(&mut |x| {
            let d = iter.next().ok_or("missing projection")?;
            let digit = format!("(({word} / {}) % {})", d.stride, d.radix);
            match x.ty {
                "unit" => (),
                "bool" => x.text = format!("({digit} == 1)"),
                _ if d.low == 0 => x.text = digit,
                _ => x.text = format!("({digit} + ({}))", d.low),
            }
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
            v.text = i.to_string();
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
                Ok(v.members[&self.index(&v, *k)?].clone())
            }
            E::Negate(_, a) => {
                let x = self.eval(a, env)?;
                require(self.decl(x.ty).is_none())?;
                Ok(Place::scalar("integer", format!("-{}", x.text)))
            }
            E::Call(None, n, args) => self.invoke(*n, args, env),
            E::Binary(op, l, r) => {
                let mut a = self.eval(l, env)?;
                if let Some((ty, i)) = self.tag(r) {
                    require(a.ty == ty && matches!(op.text, "==" | "!="))?;
                    return Ok(Place::scalar("bool", format!("{} {} {i}", a.text, op.text)));
                }
                require(op.text != "&&")?;
                // A left expression that might call must already have been evaluated
                // before any administrative steps for its right operand.
                let complex = a.text.contains('(') && self.decl(a.ty).is_none();
                let captured = complex
                    && self.rest.lines().next().is_some_and(|s| {
                        s.starts_with("bind ") && s.ends_with(&format!(" to {}", a.text))
                    });
                if captured {
                    self.capture(&mut a, false, false)?
                }
                let before = self.rest.len();
                let b = self.eval(r, env)?;
                if self.decl(a.ty).is_some() || self.decl(b.ty).is_some() {
                    require(a.ty == b.ty && matches!(op.text, "==" | "!="))?;
                    self.eat("start ")?;
                    let flag = self.fresh()?;
                    self.eat(" at true\n")?;
                    self.compare(&a, &b, &flag)?;
                    return Ok(Place::scalar(
                        "bool",
                        if op.text == "==" {
                            flag
                        } else {
                            format!("{flag} == false")
                        },
                    ));
                }
                require(!complex || captured == (before != self.rest.len()))?;
                let ty = if op.comparison() {
                    "bool"
                } else {
                    self.base(if a.ty.is_empty() { b.ty } else { a.ty })
                };
                let mut v = Place::scalar(ty, format!("({} {} {})", a.text, op.text, b.text));
                if let Some((x, y)) = a.form.as_ref().zip(b.form.as_ref()) {
                    v.form = x.combine(op.text, y);
                    if ty == "natural" && a.origin.is_some() && b.origin.is_some() {
                        if let Some(m) = v.form.as_ref().and_then(|z| self.facts.modulus(z)) {
                            match op.text {
                                "+" => v.text = format!("({} % {m})", v.text),
                                "-" if self.facts.proves(&Form::literal(m - 1), ">=", y) => {
                                    v.text = format!("((({} + {m}) - {}) % {m})", a.text, b.text)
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
    fn compare(&mut self, a: &Place, b: &Place, flag: &str) -> Check<()> {
        require(a.ty == b.ty)?;
        if a.ty == "unit" {
            return Ok(());
        }
        if !a.text.is_empty() {
            self.eat(&format!(
                "if {} != {} {{ set {flag} to false }}\n",
                a.text, b.text
            ))?
        }
        if let Some(d) = self.decl(a.ty) {
            for (k, _) in &d.fields {
                self.compare(&a.members[&k.offset], &b.members[&k.offset], flag)?
            }
            for (i, (_, fields)) in d.variants.iter().enumerate() {
                for (k, _) in fields {
                    self.eat(&format!(
                        "if {} == {i} {{ if {} == {i} {{\n",
                        a.text, b.text
                    ))?;
                    self.compare(&a.members[&k.offset], &b.members[&k.offset], flag)?;
                    self.eat("} }\n")?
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
        self.eat("bind ")?;
        self.fresh()?;
        if fact.is_some_and(|p| self.assumptions.contains(&p))
            || a.form
                .as_ref()
                .zip(b.form.as_ref())
                .is_some_and(|(x, y)| self.facts.proves(x, op.text, y))
        {
            return self.eat(&format!(" to ({x}) {} ({y})\n", op.text));
        }
        let number = |x: &E| matches!(x,E::Atom(t) if t.kind=="number");
        if op.text == "==" && (number(l) || number(r)) {
            if number(l) {
                std::mem::swap(&mut x, &mut y)
            }
            let ty = format!("{}predicate{}", self.prefix, op.offset);
            self.predicates.insert(
                op.offset,
                format!("type {ty} = {base} where itself == {y}\n"),
            );
            return self.eat(&format!(":{ty} to {x}\n"));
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
        self.eat(&format!(":{}{base}{rel} to ({x}) - ({y})\n", self.prefix))
    }
    fn update(&mut self, v: &mut Place<'a>, path: &[Token], mut src: Place<'a>) -> Check<()> {
        let mut dest = &mut *v;
        let mut ids = vec![];
        for k in path {
            let id = self.index(dest, *k)?;
            ids.push(id);
            dest = dest.members.get_mut(&id).ok_or("bad path")?
        }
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
            self.eat(&format!("set {} to {}\n", dest.text, src.text))?;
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
            self.eat(&format!("set {} to {}\n", dest.text, src.text))?
        }
        dest.tags.clone_from(&src.tags);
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
    fn guard(&mut self, env: &Env<'a>, e: &E<'a>) -> Check<String> {
        if let E::Binary(op, l, r) = e {
            if op.text == "&&" {
                let left = self.guard(env, l)?;
                self.eat("start ")?;
                let b = self.fresh()?;
                self.eat(&format!(" at false if {left} {{\n"))?;
                let mut edge = env.clone();
                self.assume(&mut edge, l, true)?;
                let right = self.guard(&edge, r)?;
                self.eat(&format!("set {b} to {right} }}\n"))?;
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
                if let E::Binary(op, l, r) = condition {
                    if op.text == "&&"
                        && no.statements.is_empty()
                        && matches!(no.exit, Exit::Fallthrough(_))
                    {
                        for part in [l, r] {
                            let test = self.guard(&y, part)?;
                            self.eat(&format!("if {test} {{\n"))?;
                            self.assume(&mut y, part, true)?;
                        }
                        if self.block(&mut y, mutable, yes, ret)? {
                            for (k, v) in env {
                                v.join(&y[k])?
                            }
                        }
                        self.eat("} }\n")?;
                        return Ok(true);
                    }
                    constraint = self
                        .place(&mut y, l)
                        .and_then(|v| v.form.clone())
                        .zip(self.place(&mut n, r).and_then(|v| v.form.clone()))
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
                require(self.decl(v.ty).is_none())?;
                (format!("{} {} {bound}", v.text, op.text), true, true)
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
            "true"
        } else if !yt {
            "false"
        } else {
            &test
        };
        self.eat(&format!("if {test} {{\n"))?;
        let before = self.facts.clone();
        let mut live = vec![];
        for (state, arm, taken, reachable) in [(&mut y, yes, true, yt), (&mut n, no, false, nt)] {
            self.facts = before.clone();
            if !taken {
                self.eat("} else {\n")?
            }
            if let Some((a, op, b)) = &constraint {
                self.facts.condition(a, op, b, taken)
            }
            if self.block(state, mutable, arm, ret)? && reachable {
                live.push(state)
            }
        }
        self.facts = before;
        self.eat("}\n")?;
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
                    for n in &mutable {
                        let x = env.get_mut(n).ok_or("missing loop state")?;
                        x.each(&mut |v| {
                            if let Some(d) = self.decl(v.ty) {
                                v.tags = (0..d.variants.len()).collect()
                            }
                            Ok(())
                        })?
                    }
                    let pos = self.rest.len();
                    let guard = self.eval(condition, env)?;
                    require(pos == self.rest.len() && self.decl(guard.ty).is_none())?;
                    self.eat(&format!("while {} {{\n", guard.text))?;
                    let mut edge = env.clone();
                    self.assume(&mut edge, condition, true)?;
                    self.block(&mut edge, &mutable, body, ret)?;
                    self.eat("}\n")?;
                }
                _ => return Err("unsupported resource operation"),
            }
        }
        match &b.exit {
            Exit::Return(e) => {
                let mut x = self.eval(e, env)?;
                self.expect(&mut x, ret)?;
                if self.decl(ret).is_some() {
                    self.pack(&mut x)?
                } else {
                    self.eat(&format!("return {}\n", x.text))?
                }
            }
            Exit::ReturnUnit(_) => {
                require(ret == "unit")?;
                self.eat("return\n")?
            }
            Exit::Fallthrough(_) => return Ok(true),
            Exit::Continue { .. } => self.eat("continue\n")?,
            Exit::Break { .. } => self.eat("break\n")?,
            Exit::Unreachable(_) => (),
            e => return self.branch(env, &mutable, e, ret, true),
        }
        Ok(false)
    }
    fn verify(mut self) -> Check<()> {
        let p = self.p;
        require(!p.composites.is_empty() && p.imports.is_empty() && p.resources.is_empty())?;
        if p.composites.iter().any(|d| {
            d.fields
                .iter()
                .chain(d.variants.iter().flat_map(|(_, fs)| fs))
                .any(|(_, t)| t.text == "unit")
        }) {
            self.eat(&format!("function {}unit()->unit{{return}}\n", self.prefix))?
        }
        for r in &p.types {
            self.eat(&format!(
                "type '{}' = '{}' where ",
                r.name.text, r.base.text
            ))?;
            for (i, (op, n)) in r.conditions.iter().enumerate() {
                if i > 0 {
                    self.eat(" && ")?
                }
                self.eat(&format!("itself {} {n}", op.text))?
            }
            self.eat("\n")?
        }
        if p.composites.iter().any(|d| d.contract.is_some()) {
            for family in ["natural", "integer"] {
                for (rel, op) in [("Eq", "=="), ("Gt", ">"), ("Ge", ">=")] {
                    self.eat(&format!("type {}{family}{rel} = {family} where itself {op} 0 && itself <= 18446744073709551615\n",self.prefix))?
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
                self.eat(&format!(
                    "type {}tag{} = natural where itself <= {}\n",
                    self.prefix,
                    d.name.offset,
                    tags.len() - 1
                ))?
            }
        }
        structure::verify(p)?;
        let mut layouts = Set::new();
        names.clear();
        for f in &p.functions {
            self.facts = Context::default();
            self.assumptions.clear();
            require(
                names.insert(f.name.text)
                    && f.effects.is_empty()
                    && !matches!(f.name.text, "Unseen" | "UnseenSource")
                    && f.result.inner.is_none()
                    && f.result.borrow.is_none(),
            )?;
            let ret = f.result.name.text;
            let mut shape = self.schema(ret, 0)?;
            let result = if let Some(d) = self.decl(ret) {
                require(f.name.text != "main")?;
                let id = d.name.offset;
                let word = format!("{}word{id}", self.prefix);
                if layouts.insert(id) {
                    let layout = self.layout(&mut shape)?;
                    self.eat(&format!(
                        "type {word} = {} where itself >= 0 && itself <= {}\n",
                        layout.family, layout.maximum
                    ))?;
                    for (i, d) in layout.digits.iter().enumerate() {
                        self.eat(&format!(
                            "type {}slot{id}_{i} = {} where itself >= {} && itself <= {}\n",
                            self.prefix,
                            layout.family,
                            d.low,
                            d.low + d.radix - 1
                        ))?
                    }
                }
                word
            } else {
                format!("'{ret}'")
            };
            if f.public {
                self.eat("export ")?
            }
            self.eat(&format!("function '{}'(", f.name.text))?;
            let mut first = true;
            let mut env = Map::new();
            for (n, t) in &f.parameters {
                require(t.inner.is_none() && t.borrow.is_none() && self.decl(n.text).is_none())?;
                let mut v = self.schema(t.name.text, 0)?;
                v.each(&mut |x| {
                    if !first {
                        self.eat(",")?
                    }
                    first = false;
                    x.text = self.fresh()?;
                    let id = self.used.len();
                    x.origin = Some(id);
                    x.form = Some(Form::arg(id));
                    if let Some(d) = self.decl(x.ty) {
                        self.eat(&format!(":{}tag{}", self.prefix, d.name.offset))?
                    } else {
                        self.eat(&format!(":'{}'", x.ty))?;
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
            self.eat(&format!(") -> {result} {{\n"))?;
            self.block(&mut env, &Set::new(), &f.body, ret)?;
            self.eat("}\n")?;
        }
        for s in std::mem::take(&mut self.predicates).values() {
            self.eat(s)?
        }
        require(self.rest.is_empty())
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
pub(crate) fn check(source: &str, core: &str) -> Result<(), String> {
    let tokens = lexer::lex(source).map_err(|e| e.2.text)?;
    if tokens.len() > crate::budget::TOKENS
        || source.len() > crate::budget::SOURCE_BYTES
        || core.len() > crate::budget::SOURCE_BYTES
    {
        return Err("structural capacity exceeded".into());
    }
    let canonical = tokens
        .iter()
        .map(|t| {
            if t.kind == "identifier" {
                format!("'{}'", t.text)
            } else {
                t.text.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join(" ");
    if source != canonical {
        return Err("noncanonical composite evidence".into());
    }
    let names: Set<_> = tokens
        .iter()
        .filter_map(|t| t.text.split_once('_').map(|x| x.0))
        .collect();
    let index = (0..=tokens.len())
        .find(|i| !names.contains(format!("C{i}").as_str()))
        .ok_or("namespace exhausted")?;
    let p = parser::parse(tokens, source.len()).map_err(|e| e.2.text)?;
    Witness {
        p: &p,
        rest: core,
        prefix: format!("C{index}_"),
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
