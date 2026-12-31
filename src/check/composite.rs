//! Elaboration of finite public products and sums into scalar SSA inputs.
//! Structural paths live until their last type check. Only then can a leaf
//! become an ordinary local. No projection uses a byte offset as identity.
use crate::structural::{Op, Symbols, Tape, Term, Ty};
use crate::{
    lexer::{self, Token},
    parser::{self, Block, Composite, Exit, Expression as E, Program, Statement as S},
    Diagnostic,
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};

use crate::council::relations::{Context, Form};
type Result<T> = std::result::Result<T, Diagnostic>;
type Scope<'a> = Map<&'a str, (bool, Value<'a>)>;

// Both inference and structural lowering use declaration-local alternative
// indices. The caller must establish the concrete nominal identity first.
pub(crate) fn alternative_index(d: &Composite, tag: Token) -> Result<usize> {
    d.variants
        .iter()
        .position(|(k, _)| k.text == tag.text)
        .ok_or_else(|| tag.error("unknown alternative"))
}

pub(crate) fn active_index(possible: &Set<usize>, t: Token) -> Result<usize> {
    if possible.len() > 1 {
        return Err(t.error("payload access requires an established alternative"));
    }
    Ok(possible.first().copied().unwrap_or_default())
}

pub(crate) fn restrict(possible: &mut Set<usize>, index: usize, keep: bool) -> bool {
    let mut next = possible.clone();
    next.retain(|&j| (j == index) == keep);
    if next.is_empty() {
        // Type-check even an unreachable positive arm under its hypothesis.
        if keep {
            *possible = Set::from([index]);
        }
        return false;
    }
    *possible = next;
    true
}

#[derive(Clone)]
struct Value<'a> {
    ty: &'a str,
    // Opaque operation identities. Public constructors issue none. A move
    // carries the entire tree. Inspection has no discharge operation.
    pending: Set<usize>,
    // Only immutable direct copies can transport an input proposition.
    form: Option<Form>,
    parameter: Option<usize>,
    // A scalar expression or an Either discriminator. Bundles have neither.
    term: Term,
    possible: Set<usize>,
    fields: Vec<(usize, &'a str, Value<'a>)>,
}
impl<'a> Value<'a> {
    fn leaf(ty: &'a str, term: Term) -> Self {
        Self {
            ty,
            pending: Set::new(),
            form: None,
            parameter: None,
            term,
            possible: Set::new(),
            fields: vec![],
        }
    }
    fn unrestricted(&self) -> bool {
        self.pending.is_empty() && self.fields.iter().all(|(_, _, x)| x.unrestricted())
    }
    fn require_copyable(&self, t: Token) -> Result<()> {
        if self.unrestricted() {
            Ok(())
        } else {
            Err(t.error("outstanding handling obligation requires a verified transfer"))
        }
    }
    fn store(&mut self, src: &Self, out: &mut Tape, t: Token) -> Result<()> {
        self.require_copyable(t)?;
        src.require_copyable(t)?;
        if self.ty != src.ty
            || self.fields.len() != src.fields.len()
            || self.term.is_empty() != src.term.is_empty()
        {
            return Err(t.error("incompatible composite storage"));
        }
        if !self.term.is_empty() && self.ty != "unit" {
            out.push(Op::Set(self.term.clone(), src.term.clone()));
        }
        self.possible.clone_from(&src.possible);
        self.form.clone_from(&src.form);
        for ((i, k, x), (j, l, y)) in self.fields.iter_mut().zip(&src.fields) {
            if *i != *j || *k != *l {
                return Err(t.error("field identity mismatch"));
            }
            x.store(y, out, t)?;
        }
        Ok(())
    }
    fn scalar(&self, t: Token) -> Result<&Term> {
        if self.term.is_empty() || !self.possible.is_empty() {
            return Err(t.error("expected a scalar value"));
        }
        Ok(&self.term)
    }
    fn index(&self, t: Token) -> Result<usize> {
        let active = active_index(&self.possible, t)?;
        self.fields
            .iter()
            .position(|(i, k, _)| *i == active && *k == t.text)
            .ok_or_else(|| t.error("unknown or inactive field"))
    }
    fn visit(&mut self, f: &mut impl FnMut(&mut Self)) {
        if !self.term.is_empty() {
            f(self)
        }
        for (_, _, v) in &mut self.fields {
            v.visit(f)
        }
    }
    fn join(&mut self, other: &Self, t: Token) -> Result<()> {
        if self.pending != other.pending {
            return Err(t.error("incompatible handling obligations at join"));
        }
        self.possible.extend(&other.possible);
        if self.form != other.form {
            self.form = None;
        }
        for ((_, _, x), (_, _, y)) in self.fields.iter_mut().zip(&other.fields) {
            x.join(y, t)?
        }
        Ok(())
    }
    fn forget(&mut self, types: &Map<&str, &Composite>) {
        self.form = None;
        if let Some(d) = types.get(self.ty) {
            self.possible = (0..d.variants.len()).collect()
        }
        for (_, _, v) in &mut self.fields {
            v.forget(types)
        }
    }
}

struct Resolve<'a> {
    imported: &'a crate::council::interface::Imports,
    program: &'a Program<'a>,
    types: Map<&'a str, &'a Composite<'a>>,
    bases: Map<&'a str, &'a str>,
    inactive: Map<&'a str, i128>,
    out: Tape,
    fresh: usize,
    fuel: usize,

    predicates: Map<usize, Op>,
    facts: Context,
    assumptions: Set<crate::council::structure::Proposition>,
}

fn reserved(s: &str) -> bool {
    matches!(
        s,
        "Unseen"
            | "UnseenSource"
            | "FileHandle"
            | "FileRead"
            | "natural"
            | "integer"
            | "bool"
            | "unit"
    )
}

impl<'a> Resolve<'a> {
    fn charge(&mut self, t: Token) -> Result<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or_else(|| {
            t.property(
                "F1502",
                "resource-limit",
                "composite expansion budget exhausted",
            )
        })?;
        if self.out.exhausted {
            return Err(t.property(
                "F1502",
                "resource-limit",
                "structural operation capacity exhausted",
            ));
        }
        Ok(())
    }
    fn id(&mut self) -> Term {
        self.fresh += 1;
        Term::Local(self.fresh)
    }
    fn family(&self, ty: &'a str) -> &'a str {
        self.bases.get(ty).copied().unwrap_or(ty)
    }
    fn shape(&mut self, t: Token<'a>, depth: usize) -> Result<Value<'a>> {
        self.charge(t)?;
        if depth > 32 {
            return Err(t.error("recursive or excessively deep composite storage"));
        }
        let Some(&d) = self.types.get(t.text) else {
            let init = match self.family(t.text) {
                "integer" | "natural" => "0",
                "bool" => "false",
                "unit" => "unit",
                _ => {
                    return Err(t.error(
                        "unsupported field or signature type, expected copyable public data",
                    ))
                }
            };
            return Ok(Value::leaf(
                t.text,
                if init == "unit" {
                    Term::Unit
                } else if let Some(n) = self.inactive.get(t.text) {
                    Term::number(n)
                } else {
                    init.into()
                },
            ));
        };
        let mut v = Value::leaf(t.text, Term::Empty);
        if !d.variants.is_empty() {
            v.term = "0".into();
            v.possible = (0..d.variants.len()).collect()
        }
        for (i, fields) in std::iter::once(&d.fields)
            .chain(d.variants.iter().map(|(_, fs)| fs))
            .enumerate()
        {
            let mut names = Set::new();
            for &(name, ty) in fields {
                if !names.insert(name.text) {
                    return Err(name.error("duplicate field declaration"));
                }
                v.fields
                    .push((i.saturating_sub(1), name.text, self.shape(ty, depth + 1)?))
            }
        }
        Ok(v)
    }
    fn bind(&mut self, v: &mut Value<'a>, mutable: bool, annotate: bool) {
        let aggregate = self.types.contains_key(v.ty);
        v.visit(&mut |leaf| {
            let name = self.id();
            let ty = if !leaf.possible.is_empty() {
                "natural"
            } else {
                leaf.ty
            };
            // Inactive backing cells only carry the base family. Refinements
            // belong to active payloads and are checked at each write.
            let ty = if aggregate { self.family(ty) } else { ty };
            let ann = ((annotate || aggregate) && !matches!(ty, "" | "unit")).then(|| ty.into());
            self.out.push(Op::Bind(
                name.clone(),
                mutable && ty != "unit",
                ann,
                leaf.term.clone(),
            ));
            leaf.term = name;
            if mutable {
                leaf.parameter = None
            }
        })
    }
    fn expect(&self, v: &mut Value<'a>, ty: &'a str, t: Token) -> Result<()> {
        if self.types.contains_key(ty) || self.types.contains_key(v.ty) {
            if v.ty != ty {
                return Err(t.error("nominal composite type mismatch"));
            }
        } else if (v.ty == "unit") != (ty == "unit") {
            return Err(t.error("unit type mismatch"));
        }
        v.ty = ty;
        Ok(())
    }
    fn alternative(&self, e: &E<'a>) -> Result<Option<(&'a Composite<'a>, usize)>> {
        if let E::Field(base, tag) = e {
            if let E::Atom(n) = **base {
                if let Some(&d) = self.types.get(n.text) {
                    let i = alternative_index(d, *tag)?;
                    return Ok(Some((d, i)));
                }
            }
        }
        Ok(None)
    }
    fn construct(
        &mut self,
        base: &E<'a>,
        fields: &[(Token<'a>, E<'a>)],
        env: &Scope<'a>,
    ) -> Result<Value<'a>> {
        let t = base.site();
        let (d, tag) = if let Some(pair) = self.alternative(base)? {
            pair
        } else if let E::Atom(n) = base {
            (
                *self
                    .types
                    .get(n.text)
                    .filter(|d| d.variants.is_empty())
                    .ok_or_else(|| t.error("expected a bundle or qualified alternative"))?,
                0,
            )
        } else {
            return Err(t.error("invalid constructor"));
        };
        let mut v = self.shape(d.name, 0)?;
        if !d.variants.is_empty() {
            v.possible = Set::from([tag]);
            self.out
                .push(Op::Variant(t.offset, d.variants[tag].0.offset));
            v.term = Term::number(tag)
        }
        let mut seen = Set::new();
        for (k, e) in fields {
            let i = v.index(*k)?;
            if !seen.insert(i) {
                return Err(k.error("duplicate field initializer"));
            }
            let fields = if d.variants.is_empty() {
                &d.fields
            } else {
                &d.variants[tag].1
            };
            let field = fields
                .iter()
                .find(|(n, _)| n.text == k.text)
                .ok_or_else(|| k.error("unknown field"))?;
            self.out.push(Op::Init(k.offset, field.0.offset));
            let mut x = self.expr(e, env)?;
            let ty = v.fields[i].2.ty;
            self.expect(&mut x, ty, *k)?;
            // Capture in lexical order, before arranging slots by declaration.
            if !self.types.contains_key(ty) {
                self.bind(&mut x, false, true)
            }
            v.fields[i].2 = x;
        }
        if seen.len() != v.fields.iter().filter(|(i, _, _)| *i == tag).count() {
            return Err(t.error("missing required field"));
        }
        self.contract(&v)?;
        Ok(v)
    }

    // Contract instantiation at the two immutable interface boundaries.
    fn assume_contracts(&mut self, v: &Value<'a>) {
        let mut inputs = vec![v];
        while let Some(input) = inputs.pop() {
            if input.possible.is_empty() {
                inputs.extend(input.fields.iter().map(|(_, _, x)| x));
            }
            let Some(contract) = self.types.get(input.ty).and_then(|d| d.contract.as_ref()) else {
                continue;
            };
            let mut todo = vec![contract];
            while let Some(e) = todo.pop() {
                if let E::Binary(op, l, r) = e {
                    if op.text == "&&" {
                        todo.extend([l.as_ref(), r.as_ref()]);
                        continue;
                    }
                }
                if let Some(fact) = self.proposition(e, input) {
                    self.facts.assume(&fact);
                    self.assumptions.insert(fact);
                }
            }
        }
    }
    fn contract(&mut self, v: &Value<'a>) -> Result<()> {
        if let Some(e) = self.types.get(v.ty).and_then(|d| d.contract.as_ref()) {
            self.prove(e, &Map::from([("itself", (false, v.clone()))]))?
        }
        Ok(())
    }
    fn prove(&mut self, e: &E<'a>, env: &Scope<'a>) -> Result<()> {
        let E::Binary(op, l, r) = e else {
            return Err(e.site().error("expected a mathematical comparison"));
        };
        if op.text == "&&" {
            self.prove(l, env)?;
            return self.prove(r, env);
        }
        let a = self.expr(l, env)?;
        let b = self.expr(r, env)?;
        let family = self.family(if a.ty.is_empty() { b.ty } else { a.ty });
        if !matches!(family, "natural" | "integer")
            || [a.ty, b.ty]
                .iter()
                .any(|&s| !s.is_empty() && self.family(s) != family)
        {
            return Err(op.error("expected a homogeneous numerical field relationship"));
        }
        let (mut x, mut y) = (a.scalar(*op)?, b.scalar(*op)?);
        // Preserve the affine expression as the obligation subject. This
        // lets induction replay cancel common indices before checking equality.
        if a.form
            .as_ref()
            .zip(b.form.as_ref())
            .is_some_and(|(x, y)| self.facts.predicate(x, op.text, y))
            || self
                .proposition(e, &env["itself"].1)
                .is_some_and(|p| self.assumptions.contains(&p))
        {
            // Still verify all intermediate arithmetic and comparison widths.
            let name = self.id();
            self.out
                .push(Op::Bind(name, false, None, x.binary(op.text, y)));
            return Ok(());
        }
        let literal = |e: &E| matches!(e,E::Atom(t) if t.kind=="number");
        if op.text == "==" && (literal(l) || literal(r)) {
            if literal(l) {
                std::mem::swap(&mut x, &mut y)
            }
            let ty = Ty::Predicate(op.offset);
            let n = y.literal().ok_or_else(|| op.error("expected a literal"))?;
            self.predicates.insert(
                op.offset,
                Op::Contract(ty.clone(), family.into(), vec![("==".into(), n.into())]),
            );
            let name = self.id();
            self.out.push(Op::Bind(name, false, Some(ty), x.clone()));
            return Ok(());
        }
        if matches!(op.text, "<" | "<=") {
            std::mem::swap(&mut x, &mut y)
        }
        let rel = match op.text {
            "==" => "Eq",
            "<" | ">" => "Gt",
            "<=" | ">=" => "Ge",
            _ => return Err(op.error("unsupported composite predicate")),
        };
        let name = self.id();
        self.out.push(Op::Bind(
            name,
            false,
            Some(Ty::Relation(family.into(), rel.into())),
            x.binary("-", y),
        ));
        Ok(())
    }

    fn proposition(
        &self,
        e: &E<'a>,
        value: &Value,
    ) -> Option<crate::council::structure::Proposition> {
        crate::council::structure::resolve(e, &|path| {
            let mut field = value;
            for name in path {
                field = &field.fields[field.index(*name).ok()?].2
            }
            field.parameter
        })
    }

    fn field_id(&self, v: &Value, k: Token, index: usize) -> Result<usize> {
        let d = self
            .types
            .get(v.ty)
            .ok_or_else(|| k.error("unknown path"))?;
        let fields = if d.variants.is_empty() {
            &d.fields
        } else {
            &d.variants[v.fields[index].0].1
        };
        fields
            .iter()
            .find(|(name, _)| name.text == k.text)
            .map(|(name, _)| name.offset)
            .ok_or_else(|| k.error("missing field"))
    }
    fn expr(&mut self, e: &E<'a>, env: &Scope<'a>) -> Result<Value<'a>> {
        let t = e.site();
        self.charge(t)?;
        match e {
            E::Atom(t) if t.boolean() => Ok(Value::leaf("bool", t.text.into())),
            E::Atom(t) if t.kind == "number" => {
                let mut v = Value::leaf("", t.text.into());
                v.form = t.integer().ok().map(Form::literal);
                Ok(v)
            }
            E::Atom(t) => {
                let (_, v) = env.get(t.text).ok_or_else(|| t.error("unknown binding"))?;
                v.require_copyable(*t)?;
                Ok(v.clone())
            }
            E::Construct(base, fields) => self.construct(base, fields, env),
            E::Field(base, k) => {
                if self.alternative(e)?.is_some() {
                    return self.construct(e, &[], env);
                }
                let v = self.expr(base, env)?;
                let i = v.index(*k)?;
                self.out
                    .push(Op::Project(k.offset, self.field_id(&v, *k, i)?));
                Ok(v.fields[i].2.clone())
            }
            E::Negate(_, a) => {
                let x = self.expr(a, env)?;
                Ok(Value::leaf(
                    "integer",
                    Term::Negative(Box::new(x.scalar(t)?.clone())),
                ))
            }
            E::Binary(op, l, r) => {
                let mut a = self.expr(l, env)?;
                if matches!(op.text, "==" | "!=") {
                    if let Some((d, i)) = self.alternative(r)? {
                        if a.ty != d.name.text {
                            return Err(op.error("unrelated alternative"));
                        }
                        return Ok(Value::leaf(
                            "bool",
                            a.term.binary(op.text, &Term::number(i)),
                        ));
                    }
                }
                if op.text == "&&" {
                    return Err(op.error("conjunction requires a conditional guard"));
                }
                let pos = self.out.ops.len();
                let b = self.expr(r, env)?;
                if self.types.contains_key(a.ty) || self.types.contains_key(b.ty) {
                    if a.ty != b.ty || !matches!(op.text, "==" | "!=") {
                        return Err(op.error("invalid composite equality"));
                    }
                    let result = self.id();
                    self.out
                        .push(Op::Bind(result.clone(), true, None, "true".into()));
                    self.equal(&a, &b, &result)?;
                    return Ok(Value::leaf(
                        "bool",
                        if op.text == "==" {
                            result
                        } else {
                            result.binary("==", &"false".into())
                        },
                    ));
                }
                if a.term.complex()
                    && self.out.ops[pos..]
                        .iter()
                        .any(|op| !matches!(op, Op::Project(..) | Op::Variant(..) | Op::Init(..)))
                {
                    let later = self.out.ops.split_off(pos);
                    self.bind(&mut a, false, false);
                    self.out.ops.extend(later);
                }
                let ty = if op.comparison() {
                    "bool"
                } else if a.ty.is_empty() {
                    self.family(b.ty)
                } else {
                    self.family(a.ty)
                };
                let mut v = Value::leaf(ty, a.scalar(t)?.binary(op.text, b.scalar(t)?));
                if let Some((x, y)) = a.form.as_ref().zip(b.form.as_ref()) {
                    v.form = x.combine(op.text, y);
                    if ty == "natural" && a.parameter.is_some() && b.parameter.is_some() {
                        if let Some(m) = v.form.as_ref().and_then(|z| self.facts.modulus(z)) {
                            if op.text == "+" {
                                v.term = v.term.binary("%", &Term::number(m))
                            } else if self.facts.proves(&Form::literal(m - 1), ">=", y) {
                                v.term = a
                                    .term
                                    .binary("+", &Term::number(m))
                                    .binary("-", &b.term)
                                    .binary("%", &Term::number(m))
                            }
                        }
                    }
                }
                Ok(v)
            }
            E::Call(None, name, args) => self.call(*name, args, env),
            E::Call(Some(module), name, args) => {
                let result = *self
                    .imported
                    .get(&(module.text.into(), name.text.into()))
                    .ok_or_else(|| {
                        name.error(
                            "expected a direct import and an exported public scalar interface",
                        )
                    })?;
                let mut operands = vec![];
                for arg in args {
                    let mut value = self.expr(arg, env)?;
                    value.scalar(arg.site())?;
                    if value.term.complex() {
                        self.bind(&mut value, false, false)
                    }
                    operands.push(value.term)
                }
                // The ordinary project resolver supplies the imported
                // signature. No structural value crosses this boundary.
                Ok(Value::leaf(
                    result,
                    Term::Import(module.text.into(), name.text.into(), operands),
                ))
            }
            _ => Err(t.error("unsupported operation in public composite program")),
        }
    }
    fn equal(&mut self, a: &Value<'a>, b: &Value<'a>, result: &Term) -> Result<()> {
        if a.ty == "unit" {
            return Ok(());
        }
        if !a.term.is_empty() {
            self.out.push(Op::If(a.term.binary("!=", &b.term)));
            self.out.push(Op::Set(result.clone(), "false".into()));
            self.out.push(Op::End);
        }
        for ((i, _, x), (_, _, y)) in a.fields.iter().zip(&b.fields) {
            let sum = !a.possible.is_empty();
            if sum {
                for side in [a, b] {
                    self.out
                        .push(Op::If(side.term.binary("==", &Term::number(i))))
                }
            }
            self.equal(x, y, result)?;
            if sum {
                self.out.push(Op::End);
                self.out.push(Op::End);
            }
        }
        Ok(())
    }

    fn call(&mut self, name: Token<'a>, args: &[E<'a>], env: &Scope<'a>) -> Result<Value<'a>> {
        let f = self
            .program
            .functions
            .iter()
            .find(|f| f.name.text == name.text)
            .ok_or_else(|| name.error("unknown public function"))?;
        if args.len() != f.parameters.len() {
            return Err(name.error("argument count mismatch"));
        }
        let mut terms = vec![];
        for (arg, (_, ty)) in args.iter().zip(&f.parameters) {
            let mut x = self.expr(arg, env)?;
            self.expect(&mut x, ty.name.text, arg.site())?;
            if !self.types.contains_key(x.ty) {
                self.bind(&mut x, false, true)
            }
            let mut exhausted = false;
            x.visit(&mut |v| {
                if self.fuel == 0 {
                    exhausted = true;
                } else {
                    self.fuel -= 1;
                    terms.push(v.term.clone());
                }
            });
            if exhausted {
                return Err(name.property(
                    "F1502",
                    "resource-limit",
                    "structural argument capacity exhausted",
                ));
            }
        }
        let call = Term::Call(f.name.offset, terms);
        let ret = f.result.name;
        if !self.types.contains_key(ret.text) {
            return Ok(Value::leaf(ret.text, call));
        }
        let mut v = self.shape(ret, 0)?;
        let completion = self.id();
        self.out
            .push(Op::Bind(completion.clone(), false, None, call));
        let mut index = 0;
        v.visit(&mut |leaf| {
            if leaf.ty == "unit" {
                leaf.term = completion.clone();
                return;
            }
            leaf.term = self.id();
            self.out.push(Op::Bind(
                leaf.term.clone(),
                false,
                None,
                Term::Read(f.name.offset, index),
            ));
            index += 1;
        });
        // Each invocation gets fresh coordinates, even for identical domains.
        v.visit(&mut |x| {
            self.fresh += 1;
            x.parameter = Some(self.fresh);
            x.form = Some(Form::arg(self.fresh));
            if self.family(x.ty) == "natural" {
                if let Some(d) = self
                    .program
                    .types
                    .iter()
                    .find(|r| r.name.text == x.ty)
                    .and_then(crate::council::interval::domain)
                {
                    self.facts.natural(self.fresh, d.range.1)
                }
            }
        });
        self.assume_contracts(&v);
        if let Some(tags) = crate::council::structure::result_tags(self.program, name.text) {
            v.possible = tags;
        }
        Ok(v)
    }
    fn assign(
        &mut self,
        n: Token<'a>,
        path: &[Token<'a>],
        e: &E<'a>,
        env: &mut Scope<'a>,
    ) -> Result<()> {
        let mut v = self.expr(e, env)?;
        let (true, root) = env
            .get_mut(n.text)
            .ok_or_else(|| n.error("unknown assignment target"))?
        else {
            return Err(n.error("immutable assignment target"));
        };
        let mut ids = vec![];
        let mut target = &mut *root;
        for &k in path {
            let i = target.index(k)?;
            ids.push(self.field_id(target, k, i)?);
            target = &mut target.fields[i].2
        }
        self.out.push(Op::Path(n.offset, ids));
        self.expect(&mut v, target.ty, n)?;
        if self.types.contains_key(v.ty) {
            self.bind(&mut v, false, false);
            target.store(&v, &mut self.out, n)?;
        } else {
            if v.ty == "unit" {
                if path.is_empty() {
                    return Err(n.error("unit assignment is unsupported"));
                }
                self.bind(&mut v, false, false);
                return Ok(());
            }
            if !path.is_empty() && self.bases.contains_key(v.ty) {
                self.bind(&mut v, false, true)
            }
            self.out.push(Op::Set(target.term.clone(), v.term));
            target.form = v.form;
        }
        let mut node = &*root;
        self.contract(node)?;
        for &k in path {
            node = &node.fields[node.index(k)?].2;
            self.contract(node)?;
        }
        Ok(())
    }

    fn statements(&mut self, b: &Block<'a>, env: &mut Scope<'a>, ret: Token<'a>) -> Result<()> {
        for (index, stmt) in b.statements.iter().enumerate() {
            self.charge(ret)?;
            match stmt {
                S::Bind {
                    name,
                    annotation,
                    value,
                    mutable,
                } => {
                    self.out.push(Op::At(name.offset));
                    let mut v = self.expr(value, env)?;
                    if let Some(ty) = annotation {
                        if ty.inner.is_some() || ty.borrow.is_some() || ty.name.text == "unit" {
                            return Err(name.error("unsupported binding annotation"));
                        }
                        self.shape(ty.name, 0)?;
                        self.expect(&mut v, ty.name.text, *name)?;
                    }
                    if v.ty.is_empty() {
                        v.ty = "natural"
                    }
                    let scalar = !self.types.contains_key(v.ty);
                    let annotated =
                        scalar && (annotation.is_some() || self.bases.contains_key(v.ty));
                    self.bind(&mut v, *mutable, annotated);
                    if self.types.contains_key(name.text)
                        || env.insert(name.text, (*mutable, v)).is_some()
                    {
                        return Err(name.error("ambiguous or duplicate binding"));
                    }
                }
                S::Set { name, value } => self.assign(*name, &[], value, env)?,
                S::FieldSet(name, path, value) => self.assign(*name, path, value, env)?,
                S::Branch { branch, .. } => {
                    let tail =
                        index + 1 == b.statements.len() && matches!(b.exit, Exit::Fallthrough(_));
                    self.branch(branch, env, ret, tail)?;
                }
                S::While {
                    condition, body, ..
                } => {
                    self.out.push(Op::At(condition.site().offset));
                    for (mutable, v) in env.values_mut() {
                        if *mutable {
                            v.forget(&self.types)
                        }
                    }
                    let pos = self.out.ops.len();
                    let guard = self.expr(condition, env)?;
                    if self.out.ops[pos..]
                        .iter()
                        .any(|op| !matches!(op, Op::Project(..) | Op::Variant(..) | Op::Init(..)))
                    {
                        return Err(condition
                            .site()
                            .error("loop guard needs unsupported repeated temporaries"));
                    }
                    self.out
                        .push(Op::Loop(guard.scalar(condition.site())?.clone()));
                    let mut iteration = env.clone();
                    self.refine(condition, &mut iteration, true)?;
                    let before = self.facts.clone();
                    self.block(body, &mut iteration, ret)?;
                    self.facts = before;
                    self.out.push(Op::End);
                }
                S::Close(t, _) => {
                    return Err(t.error("ownership-bearing composite execution unsupported"))
                }
            }
        }
        Ok(())
    }
    fn place<'b>(e: &E<'a>, env: &'b mut Scope<'a>) -> Option<&'b mut Value<'a>> {
        match e {
            E::Atom(n) => Some(&mut env.get_mut(n.text)?.1),
            E::Field(base, k) => {
                let v = Self::place(base, env)?;
                let i = v.index(*k).ok()?;
                Some(&mut v.fields[i].2)
            }
            _ => None,
        }
    }
    fn refine(&self, e: &E<'a>, env: &mut Scope<'a>, truth: bool) -> Result<bool> {
        if let E::Binary(op, l, r) = e {
            if op.text == "&&" && truth {
                return Ok(self.refine(l, env, true)? && self.refine(r, env, true)?);
            }
            if matches!(op.text, "==" | "!=") {
                if let (Some((d, i)), Some(v)) = (self.alternative(r)?, Self::place(l, env)) {
                    if d.name.text != v.ty {
                        return Err(op.error("unrelated alternative"));
                    }
                    let keep = truth == (op.text == "==");
                    return Ok(restrict(&mut v.possible, i, keep));
                }
            }
        }
        Ok(true)
    }
    fn guard(&mut self, e: &E<'a>, env: &Scope<'a>) -> Result<Term> {
        if let E::Binary(op, l, r) = e {
            if op.text == "&&" {
                let left = self.guard(l, env)?;
                let flag = self.id();
                self.out
                    .push(Op::Bind(flag.clone(), true, None, "false".into()));
                self.out.push(Op::If(left));
                let mut scope = env.clone();
                self.refine(l, &mut scope, true)?;
                let right = self.guard(r, &scope)?;
                self.out.push(Op::Set(flag.clone(), right));
                self.out.push(Op::End);
                return Ok(flag);
            }
        }
        Ok(self.expr(e, env)?.scalar(e.site())?.clone())
    }
    fn branch(
        &mut self,
        exit: &Exit<'a>,
        env: &mut Scope<'a>,
        ret: Token<'a>,
        tail: bool,
    ) -> Result<bool> {
        let (mut yes_env, mut no_env) = (env.clone(), env.clone());
        match exit {
            Exit::When { condition, .. } => self.out.push(Op::At(condition.site().offset)),
            Exit::If { name, .. } => self.out.push(Op::At(name.offset)),
            _ => return Err(ret.error("unsupported composite branch")),
        }
        // Keep a chain of positive hypotheses in scope for the body. The
        // false continuation includes the state before any operand was read.
        if let Exit::When {
            condition: E::Binary(op, l, r),
            yes,
            no,
        } = exit
        {
            if op.text == "&&"
                && no.statements.is_empty()
                && matches!(no.exit, Exit::Fallthrough(_))
            {
                let left = self.guard(l, env)?;
                self.out.push(Op::If(left));
                self.refine(l, &mut yes_env, true)?;
                let right = self.guard(r, &yes_env)?;
                self.out.push(Op::If(right));
                self.refine(r, &mut yes_env, true)?;
                let before = self.facts.clone();
                if self.block(yes, &mut yes_env, ret)? {
                    for (name, (_, v)) in env {
                        v.join(&yes_env[name].1, ret)?
                    }
                }
                self.facts = before;
                self.out.push(Op::End);
                self.out.push(Op::End);
                return Ok(true);
            }
        }
        let (guard, yes, no, yt, nt) = match exit {
            Exit::When { condition, yes, no } => {
                let g = self.guard(condition, env)?;
                let yt = self.refine(condition, &mut yes_env, true)?;
                let nt = self.refine(condition, &mut no_env, false)?;
                (g, yes, no, yt, nt)
            }
            Exit::If {
                name,
                op,
                bound,
                yes,
                no,
            } => {
                let v = &env
                    .get(name.text)
                    .ok_or_else(|| name.error("unknown binding"))?
                    .1;
                (
                    v.scalar(*name)?.binary(op.text, &Term::number(bound)),
                    yes,
                    no,
                    true,
                    true,
                )
            }
            _ => return Err(ret.error("unsupported composite branch")),
        };
        // A final singleton test on a place is pure and already proved.
        if tail
            && !nt
            && no.statements.is_empty()
            && matches!(no.exit, Exit::Fallthrough(_))
            && matches!(yes.exit, Exit::Return(_) | Exit::ReturnUnit(_))
        {
            return self.block(yes, &mut yes_env, ret);
        }
        let test = if !nt && tail {
            "true".into()
        } else if !yt {
            "false".into()
        } else {
            guard
        };
        self.out.push(Op::If(test));
        let before = self.facts.clone();
        let guard_fact = if let Exit::When {
            condition: E::Binary(op, l, r),
            ..
        } = exit
        {
            let mut scope = env.clone();
            let mut place = |e: &E<'a>| Self::place(e, &mut scope)?.form.clone();
            Form::operand(l, &mut place)
                .zip(Form::operand(r, &mut place))
                .map(|(x, y)| (x, op.text, y))
        } else if let Exit::If {
            name, op, bound, ..
        } = exit
        {
            env[name.text]
                .1
                .form
                .clone()
                .map(|x| (x, op.text, Form::literal(*bound)))
        } else {
            None
        };
        if let Some((x, op, y)) = &guard_fact {
            self.facts.guard(x, op, y, true)
        }
        let y = self.block(yes, &mut yes_env, ret)? && yt;
        self.out.push(Op::End);
        self.out.push(Op::Else);
        let taken = std::mem::replace(&mut self.facts, before.clone());
        if let Some((x, op, y)) = &guard_fact {
            self.facts.guard(x, op, y, false)
        }
        let n = self.block(no, &mut no_env, ret)? && nt;
        let excluded = std::mem::replace(&mut self.facts, before);
        self.facts
            .resume(y.then_some(taken).into_iter().chain(n.then_some(excluded)));
        self.out.push(Op::End);
        for (name, (_, v)) in env {
            if y {
                *v = yes_env[name].1.clone()
            }
            if n {
                if y {
                    v.join(&no_env[name].1, ret)?
                } else {
                    *v = no_env[name].1.clone()
                }
            }
        }
        Ok(y || n)
    }
    fn block(&mut self, b: &Block<'a>, env: &mut Scope<'a>, ret: Token<'a>) -> Result<bool> {
        self.statements(b, env, ret)?;
        match &b.exit {
            Exit::Return(e) => {
                self.out.push(Op::At(e.site().offset));
                let mut v = self.expr(e, env)?;
                self.expect(&mut v, ret.text, e.site())?;
                if self.types.contains_key(ret.text) {
                    v.visit(&mut |x| {
                        if x.ty == "unit" {
                            return;
                        }
                        let ty = if x.possible.is_empty() {
                            x.ty.into()
                        } else {
                            Ty::Tag(self.types[x.ty].name.offset)
                        };
                        let name = self.id();
                        self.out.push(Op::Publish(name, ty, x.term.clone()))
                    });
                    self.out.push(Op::Return(None))
                } else {
                    self.out.push(Op::Return(Some(v.scalar(ret)?.clone())))
                }
            }
            Exit::ReturnUnit(t) => {
                if ret.text != "unit" {
                    return Err(t.error("missing return value"));
                }
                self.out.push(Op::Return(None))
            }
            Exit::Break { .. } => self.out.push(Op::Break),
            Exit::Continue { .. } => self.out.push(Op::Continue),
            Exit::Fallthrough(_) => return Ok(true),
            Exit::Unreachable(_) => (),
            other => return self.branch(other, env, ret, true),
        }
        Ok(false)
    }

    fn resolve(mut self) -> Result<Vec<Op>> {
        let p = self.program;

        if p.composites
            .iter()
            .flat_map(|d| {
                d.fields
                    .iter()
                    .chain(d.variants.iter().flat_map(|(_, fs)| fs))
            })
            .any(|(_, t)| t.text == "unit")
        {
            self.out.push(Op::Unit)
        }
        for r in &p.types {
            self.out.push(Op::Refinement(
                r.name.offset,
                r.base.text.into(),
                r.conditions
                    .iter()
                    .map(|(op, n)| (op.text.into(), n.to_string()))
                    .collect(),
            ));
            if let Some(n) = crate::council::interval::domain(r).and_then(|d| d.representative()) {
                self.inactive.insert(r.name.text, n);
            }
        }
        for d in &p.composites {
            if reserved(d.name.text)
                || self.bases.contains_key(d.name.text)
                || self.types.insert(d.name.text, d).is_some()
            {
                return Err(d.name.error("duplicate or reserved type"));
            }
            let mut tags = Set::new();
            for (name, _) in &d.variants {
                if !tags.insert(name.text) {
                    return Err(name.error("duplicate alternative"));
                }
            }
        }
        if p.composites.iter().any(|d| d.contract.is_some()) {
            for family in ["natural", "integer"] {
                for (suffix, op) in [("Eq", "=="), ("Gt", ">"), ("Ge", ">=")] {
                    self.out.push(Op::Contract(
                        Ty::Relation(family.into(), suffix.into()),
                        family.into(),
                        vec![(op.into(), "0".into()), ("<=".into(), u64::MAX.to_string())],
                    ));
                }
            }
        }
        for d in &p.composites {
            let shape = self.shape(d.name, 0)?;
            if let Some(e) = &d.contract {
                predicate(e)?;
                let pos = self.out.ops.len();
                self.contract(&shape)?;
                self.out.ops.truncate(pos);
            }
            if !d.variants.is_empty() {
                self.out.push(Op::Contract(
                    Ty::Tag(d.name.offset),
                    "natural".into(),
                    vec![("<=".into(), (d.variants.len() - 1).to_string())],
                ))
            }
        }

        let mut names = Set::new();
        for f in &p.functions {
            if !names.insert(f.name.text)
                || matches!(f.name.text, "Unseen" | "UnseenSource")
                || !f.effects.is_empty()
            {
                return Err(f.name.error("expected a unique pure function"));
            }
            let ret = f.result.name;
            let mut shape = self.shape(ret, 0)?;
            let product = self.types.contains_key(ret.text);
            if product && f.name.text == "main" {
                return Err(ret.error("unsupported composite entry result"));
            }
            if f.public
                && (product
                    || f.parameters
                        .iter()
                        .any(|(_, t)| self.types.contains_key(t.name.text)))
            {
                return Err(f
                    .name
                    .error("unsupported export of a nominal composite interface"));
            }

            let result = if product {
                let mut index = 0;
                shape.visit(&mut |leaf| {
                    if leaf.ty == "unit" {
                        return;
                    }
                    let ty = if leaf.possible.is_empty() {
                        leaf.ty.into()
                    } else {
                        Ty::Tag(self.types[leaf.ty].name.offset)
                    };
                    self.out.push(Op::Slot(f.name.offset, index, ty));
                    index += 1;
                });
                "unit".into()
            } else {
                ret.text.into()
            };
            {
                self.charge(ret)?;
                self.facts = Context::default();
                self.assumptions.clear();
                self.out
                    .push(Op::Function(f.name.offset, f.public, result, product));
                let mut env = Scope::new();
                for &(n, ty) in &f.parameters {
                    if ty.borrow.is_some() || ty.inner.is_some() {
                        return Err(n.error("expected copyable public parameter"));
                    }
                    let mut v = self.shape(ty.name, 0)?;
                    v.visit(&mut |x| {
                        x.term = self.id();
                        x.parameter = Some(self.fresh);
                        x.form = Some(Form::arg(self.fresh));
                        if self.family(x.ty) == "natural" {
                            if let Some(dom) = p
                                .types
                                .iter()
                                .find(|r| r.name.text == x.ty)
                                .and_then(crate::council::interval::domain)
                            {
                                self.facts.natural(self.fresh, dom.range.1)
                            }
                        }
                        let ty = if x.possible.is_empty() {
                            x.ty.into()
                        } else {
                            Ty::Tag(self.types[x.ty].name.offset)
                        };
                        self.out.push(Op::Input(x.term.clone(), ty))
                    });
                    self.assume_contracts(&v);
                    if self.types.contains_key(n.text) || env.insert(n.text, (false, v)).is_some() {
                        return Err(n.error("duplicate or ambiguous parameter"));
                    }
                }

                self.block(&f.body, &mut env, ret)?;
                self.out.push(Op::End);
            }
        }
        for declaration in self.predicates.values() {
            self.out.push(declaration.clone())
        }
        if self.out.exhausted {
            return Err(p.composites[0].name.property(
                "F1502",
                "resource-limit",
                "structural operation capacity exhausted",
            ));
        }
        Ok(self.out.ops)
    }
}

fn predicate(e: &E) -> Result<()> {
    match e {
        E::Atom(t) if t.text == "itself" || t.kind == "number" => Ok(()),
        E::Field(base, _) | E::Negate(_, base) => predicate(base),
        E::Binary(_, a, b) => {
            predicate(a)?;
            predicate(b)
        }
        _ => Err(e.site().error("expected a mathematical field predicate")),
    }
}

pub(crate) struct Expansion {
    pub ops: Vec<Op>,
    pub symbols: Symbols,
    pub active: bool,
}
pub(crate) fn specialized(p: &parser::Program) -> Result<Expansion> {
    let imported = crate::council::interface::Imports::new();
    let ops = lower(p, &imported)?;
    crate::council::correspondence::check(p, &ops, &imported)
        .map_err(|why| Diagnostic(0, 1, format!("Council structural replay: {why}").into()))?;
    Ok(Expansion {
        symbols: Symbols::new(&ops),
        ops,
        active: true,
    })
}
fn lower(p: &parser::Program, imported: &crate::council::interface::Imports) -> Result<Vec<Op>> {
    let bases = p.types.iter().map(|r| (r.name.text, r.base.text)).collect();
    Resolve {
        imported,
        program: p,
        types: Map::new(),
        bases,
        inactive: Map::new(),
        out: Tape::default(),
        fresh: 0,
        fuel: crate::budget::TOKENS,

        predicates: Map::new(),
        facts: Context::default(),
        assumptions: Set::new(),
    }
    .resolve()
}
pub(crate) fn expand(
    source: &str,
    imported: &crate::council::interface::Imports,
) -> Result<Option<Expansion>> {
    let tokens = lexer::lex(source)?;
    if !tokens
        .iter()
        .any(|t| t.kind == "keyword" && matches!(t.text, "bundle" | "either"))
    {
        return Ok(None);
    }
    if tokens.len() > crate::budget::TOKENS {
        return Err(Diagnostic(0, 1, "composite token budget exhausted".into()));
    }
    // Validate the actual syntax before partitioning. Keep ordinary declarations
    // in the project pipeline, including all effect and ownership annotations.
    let original = parser::parse(tokens.clone(), source.len())?;
    let nominal: Set<_> = original.composites.iter().map(|d| d.name.text).collect();
    if let Some(t) = original.resources.iter().find(|t| nominal.contains(t.text)) {
        return Err(t.error("duplicate resource and composite name"));
    }
    let mixed = !original.resources.is_empty()
        || original.functions.iter().any(|f| {
            !f.effects.is_empty()
                || f.result.inner.is_some()
                || f.parameters
                    .iter()
                    .any(|(_, t)| t.inner.is_some() || t.borrow.is_some())
        });
    let mut starts: Vec<_> = tokens
        .iter()
        .enumerate()
        .filter_map(|(i, t)| {
            (t.kind == "keyword"
                && matches!(
                    t.text,
                    "type" | "function" | "export" | "import" | "bundle" | "either" | "linear"
                )
                && !(t.text == "function"
                    && i > 0
                    && tokens[i - 1].kind == "keyword"
                    && tokens[i - 1].text == "export"))
                .then_some(i)
        })
        .collect();
    starts.push(tokens.len());
    let mut selected = Set::new();
    let mut ordinary = vec![];
    let active = starts.windows(2).any(|pair| {
        let part = &tokens[pair[0]..pair[1]];
        matches!(part[0].text, "export" | "function")
            && part
                .iter()
                .any(|t| t.kind == "identifier" && nominal.contains(t.text))
    });
    for pair in starts.windows(2) {
        let part = &tokens[pair[0]..pair[1]];

        let used = matches!(part[0].text, "export" | "function")
            && part
                .iter()
                .any(|t| t.kind == "identifier" && nominal.contains(t.text));
        if (!mixed && active) || used {
            selected.extend(part.iter().map(|t| t.offset));
        } else if matches!(part[0].text, "function" | "export") {
            ordinary.extend_from_slice(part);
        }
    }
    let mut p = original;
    p.functions.retain(|f| selected.contains(&f.name.offset));
    p.resources.clear();
    let ops = lower(&p, imported)?;
    if mixed && active {
        // Never expose internal flattened signatures or generated names to
        // an ordinary caller. In particular it cannot forge preconditions.
        let interfaces: Set<_> = p
            .functions
            .iter()
            .filter(|f| {
                nominal.contains(f.result.name.text)
                    || f.parameters
                        .iter()
                        .any(|(_, t)| nominal.contains(t.name.text))
            })
            .map(|f| f.name.text)
            .collect();
        if p.functions
            .iter()
            .any(|f| f.public && interfaces.contains(f.name.text))
            || ordinary
                .iter()
                .any(|t| t.kind == "identifier" && interfaces.contains(t.text))
        {
            return Err(Diagnostic(
                0,
                1,
                "unsupported cross-module composite interface".into(),
            ));
        }
    }
    crate::council::correspondence::check(&p, &ops, imported)
        .map_err(|why| Diagnostic(0, 1, format!("Council structural replay: {why}").into()))?;
    let mut ops = ops;
    if !active {
        ops.insert(0, Op::DeclarationsOnly);
    }
    Ok(Some(Expansion {
        symbols: Symbols::new(&ops),
        ops,
        active,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_correspondence_requires_the_guard_to_imply_the_constructor_predicate() {
        let source = "type N=natural where itself<=48
            bundle P{x:N y:N}where itself.x+itself.y<=48
            function make(x:N,y:N)->P{
                if x+y>48{return P{x:0 y:0}}
                return P{x:x y:y}
            }";
        let weaker = source.replace("x+y>48", "x+y>49");
        let check = |text: &str, ops: &[Op]| {
            let p = parser::parse(lexer::lex(text).unwrap(), text.len()).unwrap();
            crate::council::correspondence::check(&p, ops, &Map::new())
        };
        let strong = expand(source, &Map::new()).unwrap().unwrap().ops;
        let mut weak = expand(&weaker, &Map::new()).unwrap().unwrap().ops;
        check(source, &strong).unwrap();
        check(&weaker, &weak).unwrap();

        // Keep the weaker source and its matching guard. Replace only the
        // mandatory difference obligation with the original comparison.
        let mut changed = 0;
        assert_eq!(strong.len(), weak.len());
        for (original, claim) in strong.iter().zip(&mut weak) {
            if let (
                Op::Bind(id, false, None, Term::Binary(cmp, ..)),
                Op::Bind(other, false, Some(Ty::Relation(_, rel)), Term::Binary(op, ..)),
            ) = (original, &*claim)
            {
                assert_eq!(id, other);
                assert_eq!((cmp.as_str(), rel.as_str(), op.as_str()), ("<=", "Ge", "-"));
                *claim = original.clone();
                changed += 1;
            }
        }
        assert_eq!(changed, 1);
        assert_eq!(
            check(&weaker, &weak).unwrap_err(),
            "invalid composite correspondence"
        );
    }

    #[test]
    fn structural_assignments_are_checked_against_original_paths() {
        let src="bundle Pair{x:natural y:natural} either Item{None Some{value:Pair}}
        function round(v:Item)->Item{return v}
        function main()->natural{start p at Pair{y:2 x:1} bind old to p
        set p.x to old.y set p to Pair{x:p.y y:p.x}
        bind result to round(Item.Some{value:p}) if result==Item.Some{return result.value.x} return 0}";
        let p = parser::parse(lexer::lex(src).unwrap(), src.len()).unwrap();
        let plan = expand(src, &Map::new()).unwrap().unwrap();
        let check = |ops: &[Op]| crate::council::correspondence::check(&p, ops, &Map::new());
        check(&plan.ops).unwrap();
        let mut covered = Set::new();
        for i in 0..plan.ops.len() {
            let mut bad = plan.ops.clone();
            bad.remove(i);
            assert!(check(&bad).is_err(), "missing operation {i}");
            let mut bad = plan.ops.clone();
            let (category, key) = match &mut bad[i] {
                Op::Init(_, k) => ("initializer", k),
                Op::Project(_, k) => ("projection", k),
                Op::Variant(_, k) => ("variant", k),
                Op::Path(_, ids) if !ids.is_empty() => ("path", &mut ids[0]),
                Op::Function(k, ..) => ("declaration", k),
                Op::Input(Term::Local(k), _) => ("input", k),
                Op::Bind(_, _, _, Term::Local(k)) => ("snapshot", k),
                Op::Bind(_, _, _, Term::Call(k, _)) => ("callee", k),
                Op::Bind(_, _, _, Term::Read(_, k)) => ("read", k),
                Op::Publish(_, _, Term::Local(k)) => ("publication", k),
                Op::Set(Term::Local(k), _) => ("assignment", k),
                Op::Slot(_, k, _) => ("slot", k),
                _ => continue,
            };
            *key += 1;
            assert!(check(&bad).is_err(), "{category} at {i}");
            covered.insert(category);
        }
        assert_eq!(covered.len(), 12, "{covered:?}");
    }

    #[test]
    fn valid_scalar_witness_for_another_program_is_rejected() {
        let p = "type N=natural where itself<=20 bundle P{x:N y:N} ";
        let body="function main()->natural{start v at P{x:2 y:7} bind old to v set v to P{x:v.y y:v.x} if v.x==7{return old.x} return v.y}";
        let base = format!("{p}{body}");
        let mut pairs = vec![];
        for (old, new) in [
            ("old.x", "old.y"),
            ("old.x", "v.x"),
            ("x:2 y:7", "y:7 x:2"),
            ("x:v.y y:v.x", "x:v.x y:v.y"),
            ("v.x==7", "v.x!=7"),
            ("x:N y:N", "y:N x:N"),
            ("<=20", "<=21"),
        ] {
            pairs.push((base.clone(), base.replace(old, new)));
        }
        let tags =
            "either T{A B} function main()->natural{bind t to T.A if t==T.B{return 1} return 0}";
        pairs.push((tags.into(), tags.replace("to T.A", "to T.B")));
        let calls=format!("{p}function id(v:P)->P{{return v}} function main()->natural{{return id(P{{x:1 y:2}}).x}}");
        pairs.push((
            calls.clone(),
            calls.replace("return v", "return P{x:v.y y:v.x}"),
        ));
        let looped=format!("{p}function main()->natural{{start v at P{{x:0 y:1}} while v.x<4{{set v.x to v.x+1}} return v.x}}");
        pairs.push((looped.clone(), looped.replace("<4", "<5")));
        for (a, b) in pairs {
            let left = expand(&a, &Map::new()).unwrap().unwrap();
            let right = expand(&b, &Map::new()).unwrap().unwrap();
            let original = parser::parse(lexer::lex(&a).unwrap(), a.len()).unwrap();
            assert_ne!(left.ops, right.ops);
            assert!(
                crate::council::correspondence::check(&original, &right.ops, &Map::new()).is_err(),
                "{b}"
            );
        }
    }
    #[test]
    fn pending_outcomes_follow_ownership_and_cannot_be_erased() {
        let site = lexer::lex("site").unwrap()[0];
        fn transfer(value: Value) -> Value {
            value
        }
        let mut outcome = Value::leaf("Choice", "1".into());
        outcome.pending.insert(site.offset);
        outcome.possible.insert(1);
        let mut wrapper = Value::leaf("Container", Term::Empty);
        wrapper.fields.push((0, "site", transfer(outcome)));
        let mut returned = transfer(wrapper);
        let index = returned.index(site).unwrap();
        assert!(returned.fields[index].2.possible.contains(&1));
        let unchanged = returned.clone();
        returned.join(&unchanged, site).unwrap();
        assert!(returned.require_copyable(site).is_err());
        let mut dropped = unchanged;
        dropped.fields[index].2.pending.clear();
        assert!(returned.join(&dropped, site).is_err());
        assert!(returned
            .store(&dropped, &mut Tape::default(), site)
            .is_err());
        assert!(dropped
            .store(&returned, &mut Tape::default(), site)
            .is_err());
    }
}
