//! Nominal declarations and mixed paths in source collection programs.
use super::*;
use crate::parser::{arrays::Access, Composite};

#[derive(Default)]
pub(crate) struct Schema<'a> {
    pub declarations: BTreeMap<usize, &'a Composite<'a>>,
    pub fields: BTreeMap<usize, Type<'a>>,
}

pub(crate) fn members<'a>(
    d: &'a Composite<'a>,
) -> impl Iterator<Item = (Option<usize>, Token<'a>, Token<'a>)> {
    d.fields.iter().map(|&(k, t)| (None, k, t)).chain(
        d.variants
            .iter()
            .enumerate()
            .flat_map(|(i, (_, fs))| fs.iter().map(move |&(k, t)| (Some(i), k, t))),
    )
}

impl<'a> Schema<'a> {
    pub(super) fn resolve_all(
        programs: &'a [Program<'a>],
        modules: &[Module<'a>],
    ) -> Result<Self, Diagnostic> {
        let mut schema = Self::default();
        let mut work = crate::budget::GENERIC_WORK;
        for (p, module) in programs.iter().zip(modules) {
            for d in &p.composites {
                schema.declarations.insert(d.name.offset, d);
                let mut names = HashSet::new();
                for (tag, _) in &d.variants {
                    if !names.insert(tag.text) {
                        return Err(tag.error("duplicate alternative"));
                    }
                }
                names.clear();
                for (_, k, t) in members(d) {
                    if !names.insert(k.text) {
                        return Err(k.error("ambiguous or duplicate field"));
                    }
                    let ty = module.signature_type(SignatureType {
                        name: t,
                        inner: None,
                        borrow: None,
                    })?;
                    if !matches!(
                        ty,
                        Type::Record(_) | Type::Num(..) | Type::Bool | Type::Array(_)
                    ) {
                        return Err(t.error("expected public copyable field"));
                    }
                    schema.fields.insert(k.offset, ty);
                }
                if let Some(e) = &d.contract {
                    schema.predicate(d, e)?;
                }
            }
        }
        for (p, module) in programs.iter().zip(modules) {
            for d in &p.composites {
                schema.visit(Type::Record(d), d.name, 0, false, &mut work)?;
            }
            for f in &p.functions {
                for &(k, t) in &f.parameters {
                    if !p.composites.is_empty() {
                        schema.visit(module.signature_type(t)?, k, 0, true, &mut work)?;
                    }
                }
            }
        }
        Ok(schema)
    }
    fn predicate(&self, d: &Composite<'_>, e: &Expression<'_>) -> Result<(), Diagnostic> {
        fn number(
            schema: &Schema<'_>,
            d: &Composite<'_>,
            e: &Expression<'_>,
        ) -> Result<(), Diagnostic> {
            match e {
                Expression::Atom(n)
                    if n.kind == "number" && u64::try_from(n.integer()?).is_ok() =>
                {
                    Ok(())
                }
                Expression::Field(base, k)
                    if matches!(**base,Expression::Atom(t) if t.text=="itself")
                        && d.fields.iter().any(|(f, _)| {
                            f.text == k.text
                                && matches!(
                                    schema.fields[&f.offset],
                                    Type::Num(native::NumFamily::Natural, _)
                                )
                        }) =>
                {
                    Ok(())
                }
                Expression::Binary(op, l, r) if matches!(op.text, "+" | "*" | "-") => {
                    number(schema, d, l)?;
                    number(schema, d, r)
                }
                _ => Err(e.site().error(
                    "expected a natural field or arithmetic expression in aggregate predicate",
                )),
            }
        }
        match e {
            Expression::Binary(op, l, r) if op.text == "&&" => {
                self.predicate(d, l)?;
                self.predicate(d, r)
            }
            Expression::Binary(op, l, r) if op.comparison() => {
                number(self, d, l)?;
                number(self, d, r)
            }
            _ => Err(e.site().error("unsupported aggregate predicate")),
        }
    }
    fn visit(
        &self,
        ty: Type<'a>,
        at: Token<'a>,
        depth: usize,
        bounded: bool,
        work: &mut usize,
    ) -> Result<(), Diagnostic> {
        *work = work.checked_sub(1).filter(|_| depth < 64).ok_or_else(|| {
            at.property(
                "F1502",
                "resource-limit",
                "recursive or oversized aggregate shape",
            )
        })?;
        match ty {
            Type::Record(d) => {
                for (_, k, _) in members(d) {
                    self.visit(self.fields[&k.offset], k, depth + 1, bounded, work)?
                }
            }
            Type::Array(a) => self.visit(a.element.ty(), at, depth + 1, bounded, work)?,
            Type::Num(_, domain)
                if bounded
                    && depth > 0
                    && domain.and_then(crate::council::interval::domain).is_none() =>
            {
                return Err(at.error("aggregate parameter requires finite named numerical fields"))
            }
            _ => (),
        }
        Ok(())
    }
}

pub(crate) enum Step<'a> {
    Field(Token<'a>, Token<'a>),
    Index(Token<'a>, Box<Term<'a>>, u128),
    Length(Token<'a>),
}
pub(crate) enum Operation<'a> {
    Build {
        declaration: &'a Composite<'a>,
        variant: Option<usize>,
        fields: Vec<(Token<'a>, Token<'a>, Term<'a>)>,
    },
    Path {
        owner: Box<Local<'a>>,
        steps: Vec<Step<'a>>,
        value: Option<Box<Term<'a>>>,
    },
    Test {
        input: Box<Term<'a>>,
        variant: usize,
        equal: bool,
    },
}
impl<'a> Operation<'a> {
    pub fn operands(&self) -> Vec<&Term<'a>> {
        match self {
            Self::Build { fields, .. } => fields.iter().map(|(_, _, v)| v).collect(),
            Self::Path { steps, value, .. } => steps
                .iter()
                .filter_map(|s| {
                    if let Step::Index(_, i, _) = s {
                        Some(i.as_ref())
                    } else {
                        None
                    }
                })
                .chain(value.as_deref())
                .collect(),
            Self::Test { input, .. } => vec![input],
        }
    }
}

impl<'a> Resolver<'a, '_> {
    fn charge_members(&self, site: Token<'_>, d: &Composite<'_>) -> Result<(), Diagnostic> {
        let mut remaining = self.update_work.get();
        let exhausted =
            || site.property("F1502", "resource-limit", "aggregate member work exhausted");
        for (_, _, _) in members(d) {
            remaining = remaining.checked_sub(1).ok_or_else(exhausted)?;
        }
        if let Some(e) = &d.contract {
            let mut pending = vec![e];
            while let Some(term) = pending.pop() {
                remaining = remaining.checked_sub(1).ok_or_else(exhausted)?;
                match term {
                    Expression::Binary(_, l, r) => pending.extend([l.as_ref(), r.as_ref()]),
                    Expression::Field(..) => {
                        remaining = remaining
                            .checked_sub(d.fields.len())
                            .ok_or_else(exhausted)?
                    }
                    _ => (),
                }
            }
        }
        self.update_work.set(remaining);
        Ok(())
    }
    pub(super) fn mixed(&self, module: usize, t: Token<'_>, ty: Type<'_>) -> bool {
        let Some(s) = self.modules[module].arrays else {
            return false;
        };
        let mut receiver = ty;
        for step in s
            .accesses
            .get(&t.offset)
            .into_iter()
            .chain(s.suffixes.get(&t.offset).into_iter().flatten())
        {
            match (receiver, step) {
                (Type::Record(_), _) | (_, Access::Field(_)) => return true,
                (Type::Array(a), Access::Index(..)) => receiver = a.element.ty(),
                _ => return false,
            }
        }
        false
    }
    pub(super) fn record_path(
        &self,
        module: usize,
        owner: Local<'a>,
        replacement: Option<&Expression<'a>>,
        scope: &Scope<'a>,
    ) -> Result<Term<'a>, Diagnostic> {
        let site = owner.site;
        let s = self.modules[module].arrays.unwrap();
        let mut ty = owner.declaration.ty;
        let mut steps = vec![];
        for part in s
            .accesses
            .get(&site.offset)
            .into_iter()
            .chain(s.suffixes.get(&site.offset).into_iter().flatten())
        {
            match (ty, part) {
                (Type::Array(a), Access::Index(at, e)) => {
                    let index = self.expr(module, e, scope, None)?;
                    if !matches!(index.ty, Type::Num(..)) {
                        return Err(at.error("expected whole-number index"));
                    }
                    steps.push(Step::Index(*at, Box::new(index), a.count));
                    ty = a.element.ty();
                }
                (Type::Record(d), Access::Field(k) | Access::Length(k)) => {
                    self.charge_members(*k, d)?;
                    let (_, field, _) = members(d)
                        .find(|(_, f, _)| f.text == k.text)
                        .ok_or_else(|| k.error("unknown field"))?;
                    steps.push(Step::Field(*k, field));
                    ty = self.records.fields[&field.offset];
                }
                (Type::Array(a), Access::Length(t))
                    if replacement.is_none() && u64::try_from(a.count).is_ok() =>
                {
                    steps.push(Step::Length(*t));
                    ty = Type::Num(native::NumFamily::Natural, None);
                }
                _ => return Err(site.error("invalid aggregate path")),
            }
        }
        let value = if let Some(e) = replacement {
            let v = self.contextual(module, e, scope, Some(ty))?;
            Self::binding_value(v.site, &v, ty)?;
            self.charge_assignment(v.site, ty, &v)?;
            ty = owner.declaration.ty;
            Some(Box::new(v))
        } else {
            None
        };
        Ok(Term {
            site,
            ty,
            kind: TermKind::Record(Box::new(Operation::Path {
                owner: Box::new(owner),
                steps,
                value,
            })),
        })
    }
    pub(super) fn record_expr(
        &self,
        module: usize,
        e: &Expression<'a>,
        scope: &Scope<'a>,
    ) -> Result<Option<Term<'a>>, Diagnostic> {
        let m = &self.modules[module];
        let s = m.arrays.unwrap();
        let site = e.site();
        let constructor = |t: Token<'a>| -> Result<_, Diagnostic> {
            let Some(&Type::Record(d)) = m.types.get(t.text) else {
                return Ok(None);
            };
            if scope.contains_key(t.text) {
                return Err(t.error("ambiguous type and binding"));
            }
            if s.suffixes.contains_key(&t.offset) {
                return Err(t.error("invalid constructor"));
            }
            let variant = match s.accesses.get(&t.offset) {
                Some(Access::Field(tag) | Access::Length(tag)) => {
                    Some(crate::check::composite::alternative_index(d, *tag)?)
                }
                None if d.variants.is_empty() => None,
                _ => return Err(t.error("expected qualified alternative")),
            };
            Ok(Some((d, variant)))
        };
        if let Expression::Binary(op, left, right) = e {
            if matches!(op.text, "==" | "!=") {
                if let Expression::Atom(t) = **right {
                    if let Some((d, Some(variant))) = constructor(t)? {
                        let input = self.expr(module, left, scope, None)?;
                        Self::binding_value(site, &input, Type::Record(d))?;
                        return Ok(Some(Term {
                            site,
                            ty: Type::Bool,
                            kind: TermKind::Record(Box::new(Operation::Test {
                                input: Box::new(input),
                                variant,
                                equal: op.text == "==",
                            })),
                        }));
                    }
                }
            }
        }
        let fields = match e {
            Expression::Atom(t) => {
                if let Some((b, _)) = scope.get(t.text) {
                    if s.accesses.contains_key(&t.offset) && self.mixed(module, *t, b.ty) {
                        return self
                            .record_path(module, Self::local(*t, scope)?, None, scope)
                            .map(Some);
                    }
                }
                &[][..]
            }
            Expression::Construct(base, fields) if matches!(**base, Expression::Atom(_)) => {
                fields.as_slice()
            }
            _ => return Ok(None),
        };
        let Some((d, variant)) = constructor(site)? else {
            return Ok(None);
        };
        if variant.is_none() && !matches!(e, Expression::Construct(..)) {
            return Err(site.error("expected bundle constructor"));
        }
        let declared = variant.map_or(&d.fields, |i| &d.variants[i].1);
        self.charge_members(site, d)?;
        if fields.len() != declared.len() {
            return Err(site.error("missing or extra fields"));
        }
        let mut remaining: HashMap<_, _> = declared.iter().map(|&(k, _)| (k.text, k)).collect();
        let mut values = vec![];
        for (name, expr) in fields {
            let k = remaining
                .remove(name.text)
                .ok_or_else(|| name.error("unknown or duplicate field"))?;
            let ty = self.records.fields[&k.offset];
            let child = self.contextual(module, expr, scope, Some(ty))?;
            Self::binding_value(*name, &child, ty)?;
            self.charge_assignment(*name, ty, &child)?;
            values.push((*name, k, child))
        }
        Ok(Some(Term {
            site,
            ty: Type::Record(d),
            kind: TermKind::Record(Box::new(Operation::Build {
                declaration: d,
                variant,
                fields: values,
            })),
        }))
    }
}
