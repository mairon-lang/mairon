//! Bind typed uses and call edges by original site, independently of storage.
use super::*;
use crate::check::composite;
use crate::{
    instance::{ConcreteType, GenericEvidence, Instance},
    lexer,
    parser::{self, Block, Exit, Expression as E, Statement as S},
};
use std::rc::Rc;
type Locals<'a> = Map<&'a str, Local>;
#[derive(Clone)]
struct Local {
    ty: Id,
    mutable: bool,
    version: Version,
}

// Each write replaces a subtree in the current version. Copies and sibling
// branches retain their old roots. Absent facts mean all variants are possible.
// Children use declaration sites in the enclosing concrete type.
type Version = Rc<Facts>;
#[derive(Clone, Default)]
struct Facts {
    possible: Option<Set<usize>>,
    fields: Map<Site, Version>,
}
impl Facts {
    fn selected(index: usize) -> Version {
        Rc::new(Self {
            possible: Some(Set::from([index])),
            fields: Map::new(),
        })
    }
    fn unknown(&self) -> bool {
        self.possible.is_none() && self.fields.is_empty()
    }
    fn join(left: &mut Version, right: &Version, table: &mut Table, site: Token) -> Result<()> {
        if Rc::ptr_eq(left, right) || left.unknown() {
            return Ok(());
        }
        table.charge(
            site,
            1 + left.fields.len() + right.possible.as_ref().map_or(0, Set::len),
        )?;
        let state = Rc::make_mut(left);
        if let Some(tags) = &right.possible {
            if let Some(current) = &mut state.possible {
                current.extend(tags);
            }
        } else {
            state.possible = None;
        }
        state.fields.retain(|key, _| right.fields.contains_key(key));
        for (key, v) in &mut state.fields {
            Self::join(v, &right.fields[key], table, site)?;
        }
        state.fields.retain(|_, v| !v.unknown());
        Ok(())
    }
}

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
    remaining: &'p mut usize,
    expansion: usize,
    uses: &'p Map<Site, Vec<Token<'a>>>,
    p: &'p Program<'a>,
    s: &'p Templates<'a>,
    table: Table,
    functions: Map<&'a str, usize>,
    composites: Map<Site, &'p parser::Composite<'a>>,
    keys: Map<(usize, Vec<Id>), usize>,
    work: Vec<(usize, Vec<Id>)>,
    ordinary: usize,
    calls: Map<Site, usize>,
    owner: usize,
    args: Vec<Id>,
    result: Id,
    results: Map<Site, Id>,
    nominal_keys: Map<Id, usize>,
    nominals: Vec<Instance>,
}

impl<'a> Planner<'a, '_> {
    // Reserve a fresh key before descending into fields or queuing its body.
    // Ordinary declarations have already been charged in the module base.
    fn reserve(&mut self, site: Token, size: usize) -> Result<()> {
        if *self.remaining == 0 {
            return Err(site.property(
                "F1502",
                "resource-limit",
                "project specialization count exhausted",
            ));
        }
        self.expansion = self.expansion.checked_sub(size).ok_or_else(|| {
            site.property(
                "F1502",
                "resource-limit",
                "project specialization token budget exhausted",
            )
        })?;
        *self.remaining -= 1;
        Ok(())
    }
    // The first request for a specialization always came from an earlier
    // work item. Report that path without exposing private resolver names.
    fn explain(&self, mut err: Diagnostic, mut index: usize, completed: &[Instance]) -> Diagnostic {
        if index < self.ordinary {
            return err;
        }
        let mut path = vec![];
        let mut calls = vec![];
        loop {
            path.push(self.p.functions[self.work[index].0].name.text);
            if index < self.ordinary {
                break;
            }
            let Some((parent, site)) = completed[..index].iter().enumerate().find_map(|(i, f)| {
                f.calls
                    .iter()
                    .find(|(_, target)| *target == index)
                    .map(|(site, _)| (i, *site))
            }) else {
                break;
            };
            index = parent;
            calls.push(site);
        }
        path.reverse();
        calls.reverse();
        let types: Vec<_> = self
            .args
            .iter()
            .map(|id| match &self.table.nodes[id.0] {
                Type::Builtin(n, _) => *n,
                Type::Named(d, _) => self
                    .p
                    .composites
                    .iter()
                    .map(|x| x.name)
                    .chain(self.p.types.iter().map(|x| x.name))
                    .find(|t| t.offset == *d)
                    .map_or("?", |t| t.text),
                _ => "?",
            })
            .collect();
        err.2.text = format!(
            "{} in {}<{}>",
            err.2.text,
            path.join(" -> "),
            types.join(", ")
        );
        let site = err.0;
        err.evidence(serde_json::json!({"requirement_chain":path,"call_sites":calls,"type_arguments":types,"operation_site":site}))
    }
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
                if !xs.is_empty() {
                    self.reserve(site, self.s.composite_tokens[&d])?;
                }
                let decl = self.composites[&d];
                self.table
                    .charge(site, self.s.composite_tokens[&d] + xs.len())?;
                let arguments = xs
                    .iter()
                    .map(|&x| self.record(x, site, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                let mut types = vec![];
                for &t in self.uses.get(&d).into_iter().flatten() {
                    let field = self.table.apply(t, self.table.uses[&t.offset], d, &xs, 0)?;
                    types.push((t.offset, self.record(field, t, depth + 1)?));
                }
                let i = self.nominals.len();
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
            Type::Named(d, xs) if xs.is_empty() && self.table.resources.contains(d) => {
                ConcreteType::Resource(*d)
            }
            Type::Named(d, xs) if xs.is_empty() => ConcreteType::Refinement(*d),
            _ => return Err(site.error("unsupported protected or structural generic argument")),
        })
    }
    fn request(&mut self, i: usize, args: Vec<Id>) -> Result<usize> {
        let key = (i, args);
        if let Some(&target) = self.keys.get(&key) {
            return Ok(target);
        }
        let name = self.p.functions[i].name;
        self.reserve(name, self.s.function_tokens[&name.offset])?;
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
    fn declaration(&self, id: Id, site: Token) -> Result<&parser::Composite<'a>> {
        let Type::Named(owner, _) = self.table.nodes[id.0] else {
            return Err(site.error("expected a composite"));
        };
        self.composites
            .get(&owner)
            .copied()
            .ok_or_else(|| site.error("unknown composite"))
    }
    fn alternative(&mut self, e: &E<'a>) -> Result<Option<(Id, usize)>> {
        let (base, tag) = match e {
            E::Field(base, tag) => (base.as_ref(), tag),
            E::Atom(n) => {
                use parser::arrays::Access;
                let Some(Access::Field(tag) | Access::Length(tag)) = self
                    .p
                    .arrays
                    .as_ref()
                    .and_then(|s| s.accesses.get(&n.offset))
                else {
                    return Ok(None);
                };
                (e, tag)
            }
            _ => return Ok(None),
        };
        let Some(id) = self.constructor(base)? else {
            return Ok(None);
        };
        let index = composite::alternative_index(self.declaration(id, *tag)?, *tag)?;
        Ok(Some((id, index)))
    }
    fn field(&mut self, id: Id, state: &Facts, k: Token) -> Result<(Site, Id)> {
        let d = self.declaration(id, k)?;
        let fields = if d.variants.is_empty() {
            &d.fields
        } else {
            let i = match &state.possible {
                Some(set) => composite::active_index(set, k)?,
                None if d.variants.len() == 1 => 0,
                None => return Err(k.error("payload access requires an established alternative")),
            };
            &d.variants
                .get(i)
                .ok_or_else(|| k.error("unrelated alternative"))?
                .1
        };
        let &(n, t) = fields
            .iter()
            .find(|(n, _)| n.text == k.text)
            .ok_or_else(|| {
                k.error(if d.variants.is_empty() {
                    "unknown field"
                } else {
                    "unknown or inactive field"
                })
            })?;
        let Type::Named(owner, args) = self.table.nodes[id.0].clone() else {
            unreachable!()
        };
        Ok((
            n.offset,
            self.table
                .apply(k, self.table.uses[&t.offset], owner, &args, 0)?,
        ))
    }
    fn place<'b>(
        &mut self,
        e: &E<'a>,
        env: &'b mut Locals<'a>,
    ) -> Result<Option<(Id, &'b mut Version)>> {
        match e {
            E::Atom(n)
                if self
                    .p
                    .arrays
                    .as_ref()
                    .is_some_and(|s| s.accesses.contains_key(&n.offset)) =>
            {
                Ok(None)
            }
            E::Atom(n) => Ok(env
                .get_mut(n.text)
                .map(|local| (local.ty, &mut local.version))),
            E::Field(base, k) => {
                let Some((id, v)) = self.place(base, env)? else {
                    return Ok(None);
                };
                let (site, ty) = self.field(id, v, *k)?;
                Ok(Some((ty, Rc::make_mut(v).fields.entry(site).or_default())))
            }
            _ => Ok(None),
        }
    }
    fn guard(&mut self, e: &E<'a>, env: &mut Locals<'a>, truth: bool) -> Result<bool> {
        if let E::Binary(op, x, y) = e {
            if op.text == "&&" && truth {
                return Ok(self.guard(x, env, true)? && self.guard(y, env, true)?);
            }
            if matches!(op.text, "==" | "!=") {
                if let Some((owner, index)) = self.alternative(y)? {
                    if let Some((id, v)) = self.place(x, env)? {
                        if id != owner {
                            return Err(op.error("unrelated alternative"));
                        }
                        let count = self.declaration(id, *op)?.variants.len();
                        self.table.charge(*op, count)?;
                        let possible = Rc::make_mut(v)
                            .possible
                            .get_or_insert_with(|| (0..count).collect());
                        return Ok(composite::restrict(
                            possible,
                            index,
                            truth == (op.text == "=="),
                        ));
                    }
                }
            }
        }
        Ok(true)
    }
    // Never transport a discriminator between distinct concrete types.
    // The structural pass checks all scalar conversions and contracts.
    fn assigned(
        &mut self,
        e: &E<'a>,
        env: &Locals<'a>,
        expected: Option<Id>,
    ) -> Result<(Id, Version)> {
        let (id, version) = self.value(e, env, expected)?;
        if expected.is_some_and(|ty| ty != id) && !version.unknown() {
            return Err(e.site().error("nominal composite type mismatch"));
        }
        Ok((id, version))
    }
    fn value(
        &mut self,
        e: &E<'a>,
        env: &Locals<'a>,
        expected: Option<Id>,
    ) -> Result<(Id, Version)> {
        self.table.charge(e.site(), 1)?;
        match e {
            E::Atom(n)
                if self
                    .p
                    .arrays
                    .as_ref()
                    .is_some_and(|s| s.accesses.contains_key(&n.offset)) =>
            {
                Ok((self.expr(e, env, expected)?, Version::default()))
            }
            E::Atom(n) if env.contains_key(n.text) => {
                let local = &env[n.text];
                Ok((local.ty, local.version.clone()))
            }
            E::Field(base, k) => {
                if let Some((id, index)) = self.alternative(e)? {
                    return Ok((id, Facts::selected(index)));
                }
                let (id, v) = self.value(base, env, None)?;
                let (site, ty) = self.field(id, &v, *k)?;
                Ok((ty, v.fields.get(&site).cloned().unwrap_or_default()))
            }
            E::Construct(base, fields) => {
                let (id, mut state) = if let Some((id, index)) = self.alternative(base)? {
                    (id, Facts::selected(index))
                } else {
                    let id = self
                        .constructor(base)?
                        .ok_or_else(|| base.site().error("unknown constructor"))?;
                    (id, Version::default())
                };
                for (k, x) in fields {
                    let (site, ty) = self.field(id, &state, *k)?;
                    let (_, child) = self.assigned(x, env, Some(ty))?;
                    if !child.unknown() {
                        Rc::make_mut(&mut state).fields.insert(site, child);
                    }
                }
                Ok((id, state))
            }
            _ => Ok((self.expr(e, env, expected)?, Version::default())),
        }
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
            (Type::Array(a, m), Type::Array(b, n)) if m == n => self.unify(site, *a, *b, hints)?,
            _ if formal == actual => (),
            _ => return Err(site.error("nominal type argument mismatch")),
        }
        Ok(())
    }
    fn hint(&mut self, e: &E<'a>, env: &Locals<'a>) -> Result<Hint> {
        let boolean = self.table.intern(Type::Builtin("bool", None));
        self.table.charge(e.site(), 1)?;
        Ok(match e {
            E::Atom(t)
                if self.p.arrays.as_ref().is_some_and(|s| {
                    s.accesses.contains_key(&t.offset) || s.literals.contains_key(&t.offset)
                }) =>
            {
                Hint::known(self.expr(e, env, None)?)
            }
            E::Field(..) | E::Construct(..) => Hint::known(self.expr(e, env, None)?),
            E::Atom(t) if t.kind == "number" => Hint {
                numeric: true,
                ..Hint::default()
            },
            E::Atom(t) if t.boolean() => Hint::known(boolean),
            E::Atom(t) | E::Borrow(t, _) => Hint::known(
                env.get(t.text)
                    .ok_or_else(|| t.error("unknown value in generic inference"))?
                    .ty,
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
                if matches!(&self.table.nodes[result.0], Type::Array(..))
                    || matches!(&self.table.nodes[result.0],Type::Named(_,xs) if !xs.is_empty())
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

    fn accessed(&mut self, t: Token<'a>, mut id: Id, env: &Locals<'a>) -> Result<Id> {
        use parser::arrays::Access;
        if let Some(s) = &self.p.arrays {
            for part in s
                .accesses
                .get(&t.offset)
                .into_iter()
                .chain(s.suffixes.get(&t.offset).into_iter().flatten())
            {
                id = match (part, &self.table.nodes[id.0]) {
                    (Access::Length(_), Type::Array(..)) => {
                        self.table.intern(Type::Builtin("natural", None))
                    }
                    (Access::Field(k), Type::Array(..)) => {
                        return Err(k.error("unknown array field"))
                    }
                    (Access::Index(_, e), Type::Array(inner, _)) => {
                        let inner = *inner;
                        self.expr(e, env, None)?;
                        inner
                    }
                    (Access::Index(..), _) => {
                        return Err(t.error("expected array during specialization"))
                    }
                    (Access::Field(k) | Access::Length(k), _) => {
                        let d = self.declaration(id, *k)?;
                        let (_, _, field) = crate::check::typed::records::members(d)
                            .find(|(_, f, _)| f.text == k.text)
                            .ok_or_else(|| k.error("unknown field"))?;
                        let Type::Named(owner, args) = self.table.nodes[id.0].clone() else {
                            return Err(k.error("not a composite"));
                        };
                        self.table
                            .apply(*k, self.table.uses[&field.offset], owner, &args, 0)?
                    }
                };
            }
        }
        Ok(id)
    }
    fn expr(&mut self, e: &E<'a>, env: &Locals<'a>, expected: Option<Id>) -> Result<Id> {
        let boolean = self.table.intern(Type::Builtin("bool", None));
        let natural = self.table.intern(Type::Builtin("natural", None));
        let integer = self.table.intern(Type::Builtin("integer", None));
        self.table.charge(e.site(), 1)?;
        if let (Some(s), E::Atom(t)) = (&self.p.arrays, e) {
            if let Some(items) = s.literals.get(&t.offset) {
                let hint = expected.and_then(|id| match self.table.nodes[id.0] {
                    Type::Array(x, _) => Some(x),
                    _ => None,
                });
                let mut element = hint;
                for (_, item) in items {
                    let id = self.expr(item, env, hint)?;
                    element.get_or_insert(id);
                }
                return Ok(self.table.intern(Type::Array(
                    element
                        .ok_or_else(|| t.error("empty array requires an explicit Array type"))?,
                    items.len() as u128,
                )));
            }
            if let Some(local) = env.get(t.text) {
                return self.accessed(*t, local.ty, env);
            }
            if let Some((ty, _)) = self.alternative(e)? {
                return Ok(ty);
            }
        }
        match e {
            E::Field(..) | E::Construct(..) => Ok(self.value(e, env, expected)?.0),
            E::Atom(t) if t.boolean() => Ok(boolean),
            E::Atom(t) if t.kind == "number" => Ok(expected.unwrap_or(natural)),
            E::Atom(t) | E::Borrow(t, _) => env
                .get(t.text)
                .map(|v| v.ty)
                .ok_or_else(|| t.error("unknown value in generic inference")),
            E::Negate(_, x) => {
                self.expr(x, env, Some(integer))?;
                Ok(integer)
            }
            E::Binary(op, x, y) => {
                let left = self.hint(x, env)?;
                let mut edge;
                let rhs = if op.text == "&&" {
                    edge = env.clone();
                    self.guard(x, &mut edge, true)?;
                    &edge
                } else {
                    env
                };
                let right = self.hint(y, rhs)?;
                let h = self.operands(*op, left, right)?;
                let hint = self.choose(h, expected.filter(|_| !op.comparison()));
                let a = self.expr(x, env, hint)?;
                let b = self.expr(y, rhs, hint)?;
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
            E::Call(_, t, _) | E::Acquire(t, _) => {
                Err(t.error("unsupported operation during generic inference"))
            }
        }
    }
    fn exit(&mut self, end: &Exit<'a>, env: &mut Locals<'a>) -> Result<bool> {
        let site = match end {
            Exit::Fallthrough(_) => return Ok(true),
            Exit::Return(x) => {
                self.expr(x, env, Some(self.result))?;
                return Ok(false);
            }
            Exit::When { condition, .. } => {
                let b = self.table.intern(Type::Builtin("bool", None));
                self.expr(condition, env, Some(b))?;
                condition.site()
            }
            Exit::If { name, .. } => *name,
            Exit::Shadow(t, _) | Exit::Open { name: t, .. } => {
                return Err(t.error("unsupported authority in generic module"))
            }
            Exit::Break { .. }
            | Exit::Continue { .. }
            | Exit::Unreachable(_)
            | Exit::ReturnUnit(_) => return Ok(false),
        };
        let mut live = vec![];
        for (i, arm) in end.arms().unwrap().into_iter().enumerate() {
            let mut edge = env.clone();
            let reachable = if let Exit::When { condition, .. } = end {
                self.guard(condition, &mut edge, i == 0)?
            } else {
                true
            };
            if self.block(arm, &mut edge)? && reachable {
                live.push(edge);
            }
        }
        // Only bindings visible before the split survive the join.
        for (name, local) in env {
            if let Some(first) = live.first() {
                local.version = first[name].version.clone();
            }
            if let Some(second) = live.get(1) {
                Facts::join(
                    &mut local.version,
                    &second[name].version,
                    &mut self.table,
                    site,
                )?;
            }
        }
        Ok(!live.is_empty())
    }
    fn block(&mut self, b: &Block<'a>, env: &mut Locals<'a>) -> Result<bool> {
        for stmt in &b.statements {
            match stmt {
                S::Bind {
                    name,
                    annotation,
                    value,
                    mutable,
                } => {
                    let hint = annotation.map(|t| self.concrete(t.name)).transpose()?;
                    let (actual, version) = self.assigned(value, env, hint)?;
                    env.insert(
                        name.text,
                        Local {
                            ty: hint.unwrap_or(actual),
                            mutable: *mutable,
                            version,
                        },
                    );
                }
                S::Set { name, value } | S::FieldSet(name, _, value) => {
                    let mut next = env
                        .get(name.text)
                        .ok_or_else(|| name.error("unknown binding"))?
                        .clone();
                    let mut ty = self.accessed(*name, next.ty, env)?;
                    let mut dest = &mut next.version;
                    if let S::FieldSet(_, path, _) = stmt {
                        for &k in path {
                            let (site, field) = self.field(ty, dest, k)?;
                            ty = field;
                            dest = Rc::make_mut(dest).fields.entry(site).or_default();
                        }
                    }
                    // RHS reads the old version even for overlapping paths.
                    *dest = self.assigned(value, env, Some(ty))?.1;
                    env.insert(name.text, next);
                }
                S::Branch { branch, .. } => {
                    self.exit(branch, env)?;
                }
                S::While {
                    condition, body, ..
                } => {
                    // Match structural loop admission. A mutable tag is not
                    // invariant across a back edge, continue or break.
                    for local in env.values_mut().filter(|v| v.mutable) {
                        local.version = Version::default();
                    }
                    let b = self.table.intern(Type::Builtin("bool", None));
                    self.expr(condition, env, Some(b))?;
                    let mut iteration = env.clone();
                    self.guard(condition, &mut iteration, true)?;
                    self.block(body, &mut iteration)?;
                }
                S::Close(t, _) => return Err(t.error("unsupported generic mutation")),
            }
        }
        self.exit(&b.exit, env)
    }
}

#[cfg(test)]
pub(crate) fn array_instances<'a>(
    p: &Program<'a>,
    s: &parser::Templates<'a>,
    tokens: usize,
) -> Result<Vec<crate::instance::ArrayInstance>> {
    let mut budget = Specializations::default();
    let mut remaining_tokens = crate::budget::TOKENS.saturating_sub(tokens);
    array_instances_in_project(p, s, tokens, &mut remaining_tokens, &mut budget)
}

pub(crate) fn array_instances_in_project<'a>(
    p: &Program<'a>,
    s: &parser::Templates<'a>,
    tokens: usize,
    remaining_tokens: &mut usize,
    budget: &mut Specializations,
) -> Result<Vec<crate::instance::ArrayInstance>> {
    use crate::instance::{ArrayArgument, ArrayInstance};
    let mut table = resolve(p, s, budget.types)?;
    let requirements = discover(p, s)?;
    crate::council::generic_requirements::check(
        p,
        s,
        &requirements,
        None,
        &mut budget.declarations,
    )?;
    let mut work = vec![];
    let mut base = tokens;
    for (i, f) in p.functions.iter().enumerate() {
        if s.parameters.contains_key(&f.name.offset) {
            if f.name.text == "main" {
                return Err(f.name.error("entry requires a concrete signature"));
            }
            base = base
                .checked_sub(s.function_tokens[&f.name.offset])
                .ok_or_else(|| capacity(f.name))?;
        } else {
            work.push((i, vec![]))
        }
    }
    let uses = Map::new();
    let result = table.intern(Type::Builtin("unit", None));
    // Project token budget accounts for the larger of original and expanded token counts.
    let available_expansion = (*remaining_tokens)
        .checked_add(tokens.saturating_sub(base))
        .ok_or_else(|| capacity(p.functions[0].name))?;
    let mut plan = Planner {
        remaining: &mut budget.remaining,
        expansion: available_expansion,
        uses: &uses,
        p,
        s,
        table,
        functions: p
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.text, i))
            .collect(),
        composites: p.composites.iter().map(|d| (d.name.offset, d)).collect(),
        keys: work
            .iter()
            .cloned()
            .enumerate()
            .map(|(i, k)| (k, i))
            .collect(),
        ordinary: work.len(),
        work,
        calls: Map::new(),
        owner: 0,
        args: vec![],
        result,
        results: Map::new(),
        nominal_keys: Map::new(),
        nominals: vec![],
    };
    let mut rows = vec![];
    while let Some((i, args)) = plan.work.get(rows.len()).cloned() {
        let f = &p.functions[i];
        plan.owner = f.name.offset;
        plan.args = args;
        plan.results.clear();
        plan.table.charge(f.name, s.function_tokens[&plan.owner])?;
        let mut env = Locals::new();
        for (name, ty) in &f.parameters {
            env.insert(
                name.text,
                Local {
                    ty: plan.concrete(ty.name)?,
                    mutable: false,
                    version: Version::default(),
                },
            );
        }
        plan.result = plan.concrete(f.result.name)?;
        plan.block(&f.body, &mut env)?;
        fn concrete(
            table: &mut Table,
            arg: Id,
            site: Token<'_>,
            depth: usize,
        ) -> Result<ArrayArgument> {
            if depth >= 64 {
                return Err(capacity(site));
            }
            table.charge(site, 1)?;
            let mut id = arg;
            let mut dimensions = vec![];
            while let Type::Array(inner, n) = table.nodes[id.0] {
                if dimensions.len() + depth >= 64 {
                    return Err(capacity(site));
                }
                table.charge(site, 1)?;
                dimensions.push(n);
                id = inner;
            }
            let mut arguments = vec![];
            let leaf = match table.nodes[id.0] {
                Type::Builtin("bool", None) => ConcreteType::Bool,
                Type::Builtin("natural", None) => ConcreteType::Natural,
                Type::Builtin("integer", None) => ConcreteType::Integer,
                Type::Named(d, ref xs) if xs.is_empty() && !table.fields.contains_key(&d) => {
                    ConcreteType::Refinement(d)
                }
                Type::Named(d, ref xs) if table.fields.contains_key(&d) => {
                    for x in xs.clone() {
                        arguments.push(concrete(table, x, site, depth + dimensions.len() + 1)?)
                    }
                    ConcreteType::Composite(d)
                }
                _ => return Err(site.error("unsupported concrete array argument")),
            };
            Ok(ArrayArgument {
                dimensions,
                leaf,
                arguments,
            })
        }
        let arguments = plan
            .args
            .iter()
            .map(|&id| concrete(&mut plan.table, id, f.name, 0))
            .collect::<Result<_>>()?;
        rows.push(ArrayInstance {
            declaration: f.name.offset,
            arguments,
            calls: std::mem::take(&mut plan.calls),
        });
    }
    budget.types = plan.table.remaining;
    let expanded_extra = available_expansion
        .saturating_sub(plan.expansion)
        .saturating_sub(tokens.saturating_sub(base));
    *remaining_tokens = (*remaining_tokens)
        .checked_sub(expanded_extra)
        .ok_or_else(|| capacity(p.functions[0].name))?;
    crate::council::generic_requirements::check_arrays(
        p,
        s,
        &requirements,
        &rows,
        &mut budget.instances,
    )?;
    Ok(rows)
}

pub(crate) fn specialize(
    source: &str,
    tokens_left: usize,
    budget: &mut Specializations,
) -> Result<Option<GenericEvidence>> {
    let tokens = lexer::lex(source)?;
    if !parser::has_templates(&tokens) {
        return Ok(None);
    }
    if tokens.len() > tokens_left {
        return Err(capacity(tokens[0]));
    }
    let (p, s) = parser::parse_module(tokens.clone(), source.len(), true)?;
    let mut table = resolve(&p, &s, budget.types)?;
    if !p.imports.is_empty() {
        return Err(
            tokens[0].error("generic specialization currently requires a local public module")
        );
    }
    let mut work = vec![];
    for (i, f) in p.functions.iter().enumerate() {
        if f.public || !f.effects.is_empty() {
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
    let requirements_v1 = discover(&p, &s)?;
    crate::council::generic_requirements::check(
        &p,
        &s,
        &requirements_v1,
        None,
        &mut budget.declarations,
    )?;
    let keys = work
        .iter()
        .cloned()
        .enumerate()
        .map(|(i, k)| (k, i))
        .collect();
    let result = table.intern(Type::Builtin("unit", None));
    let templates: usize = s
        .function_tokens
        .iter()
        .chain(&s.composite_tokens)
        .filter(|(site, _)| s.parameters.contains_key(site))
        .map(|(_, size)| size)
        .sum();
    let mut uses = Map::<_, Vec<_>>::new();
    for (owner, t) in &s.uses {
        uses.entry(owner.offset).or_default().push(*t);
    }
    let mut plan = Planner {
        composites: p.composites.iter().map(|c| (c.name.offset, c)).collect(),
        remaining: &mut budget.remaining,
        expansion: tokens_left - (tokens.len() - templates),
        uses: &uses,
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
        requirements_v1,
        typed_instances: vec![],
        nominals: vec![],
    };
    let mut cursor = 0;
    while let Some((i, args)) = plan.work.get(cursor).cloned() {
        cursor += 1;
        let f = &p.functions[i];
        let d = f.name.offset;
        let size = s.function_tokens[&d];
        let sites = uses.get(&d).map_or(&[][..], Vec::as_slice);
        plan.table.charge(f.name, size + sites.len())?;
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
        plan.results.clear();
        plan.owner = d;
        plan.args = args;
        let mut types = vec![];
        for &t in sites {
            let id = plan.concrete(t)?;
            types.push((t.offset, plan.concrete_type(id, t)?));
        }
        types.sort_unstable();
        let mut env = Locals::new();
        for (t, ty) in &f.parameters {
            env.insert(
                t.text,
                Local {
                    ty: plan.concrete(ty.name)?,
                    mutable: false,
                    version: Version::default(),
                },
            );
        }
        plan.result = plan.concrete(f.result.name)?;
        plan.block(&f.body, &mut env)
            .map_err(|err| plan.explain(err, cursor - 1, &evidence.typed_instances))?;
        evidence.typed_instances.push(Instance {
            declaration: d,
            arguments,
            symbol,
            types,
            calls: std::mem::take(&mut plan.calls).into_iter().collect(),
        });
    }
    evidence.nominals = plan.nominals;
    budget.types = plan.table.remaining;
    crate::council::generic_requirements::check(
        &p,
        &s,
        &evidence.requirements_v1,
        Some(&evidence),
        &mut budget.instances,
    )?;
    if !p.resources.is_empty() && !p.composites.is_empty() {
        return Err(p.resources[0].error(
            "generic composite execution requires copyable public fields without linear resources",
        ));
    }
    Ok(Some(evidence))
}
