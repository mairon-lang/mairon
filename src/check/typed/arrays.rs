//! Persistent collection values, selections and updates in resolved source IR.
use super::*;
use crate::parser::arrays::Access;
use native::NumFamily;

#[derive(Clone, Copy)]
pub(crate) struct Shape<'a> {
    pub count: u128,
    pub element: Element<'a>,
}
#[derive(Clone, Copy)]
pub(crate) enum Element<'a> {
    Boolean,
    Number(NumFamily, Domain<'a>),
}
impl<'a> Element<'a> {
    pub(crate) fn ty(self) -> Type<'a> {
        match self {
            Self::Boolean => Type::Bool,
            Self::Number(f, d) => Type::Num(f, d),
        }
    }
    fn resolve(ty: Type<'a>, site: Token<'_>) -> Result<Self, Diagnostic> {
        match ty {
            Type::Bool => Ok(Self::Boolean),
            Type::Num(f, d) => Ok(Self::Number(f, d)),
            _ => Err(site.error("arrays require public scalar elements")),
        }
    }
    fn identical(self, b: Self) -> bool {
        match (self, b) {
            (Self::Boolean, Self::Boolean) => true,
            (Self::Number(f, d), Self::Number(g, e)) => {
                f == g && d.map(|r| r.name.offset) == e.map(|r| r.name.offset)
            }
            _ => false,
        }
    }
}
impl Shape<'_> {
    pub(in crate::check) fn matches(self, b: Self) -> bool {
        self.count == b.count && self.element.identical(b.element)
    }
}

pub(crate) struct Selection<'a> {
    pub owner: Local<'a>,
    pub open: Token<'a>,
    pub index: Term<'a>,
    // Required half-open interval, never a claim about a machine address.
    pub required: (i128, u128),
}

pub(crate) struct Update<'a> {
    pub set: Token<'a>,
    pub position: Selection<'a>,
    pub start: Token<'a>,
    pub value: Term<'a>,
}

impl<'a> Module<'a> {
    pub(in crate::check) fn array_type(
        &self,
        t: SignatureType<'_>,
    ) -> Result<Option<Type<'a>>, Diagnostic> {
        let Some(&(element, n)) = self.arrays.and_then(|s| s.annotations.get(&t.name.offset))
        else {
            return Ok(None);
        };
        let count = n.text.parse().map_err(|_| {
            n.property(
                "F1502",
                "resource-limit",
                "array numeral exceeds compiler capacity",
            )
        })?;
        let element = Element::resolve(self.resolve(element)?, element)?;
        Ok(Some(Type::Array(Shape { count, element })))
    }
}

impl<'a> Resolver<'a, '_> {
    // Charge inherited contracts after resolving the target, including
    // mutable copies initialized directly from array parameters.
    pub(super) fn charge_assignment(
        &self,
        site: Token<'_>,
        ty: Type<'_>,
        value: &Term<'_>,
    ) -> Result<(), Diagnostic> {
        let (contract, count) = match (ty, &value.kind) {
            (Type::Array(shape), TermKind::Array(items)) => (shape.element.ty(), items.len()),
            (Type::Array(shape), TermKind::Update(_)) => (shape.element.ty(), 1),
            _ => (ty, 1),
        };
        let Type::Num(_, Some(domain)) = contract else {
            return Ok(());
        };
        let remaining = count
            .checked_mul(domain.conditions.len())
            .and_then(|n| self.update_work.get().checked_sub(n))
            .ok_or_else(|| {
                site.property(
                    "F1502",
                    "resource-limit",
                    "assignment predicate budget exhausted",
                )
            })?;
        self.update_work.set(remaining);
        Ok(())
    }

    pub(super) fn assignment(
        &self,
        module: usize,
        target: Local<'a>,
        source: &Expression<'a>,
        scope: &Scope<'a>,
    ) -> Result<Term<'a>, Diagnostic> {
        let site = target.site;
        let ty = target.declaration.ty;
        if let Some(s) = self.modules[module].arrays {
            if let Some(access) = s.accesses.get(&site.offset) {
                let selected = self.access(module, site, access, scope)?;
                let TermKind::Select(position) = selected.kind else {
                    return Err(site.error("expected indexed assignment"));
                };
                if s.literals.contains_key(&source.site().offset) {
                    return Err(source.site().error("replacement requires a public scalar"));
                }
                let value = self.expr(module, source, scope, selected.ty.num_family())?;
                Self::binding_value(value.site, &value, selected.ty)?;
                let &(set, start) = s
                    .assignments
                    .get(&site.offset)
                    .ok_or_else(|| site.error("missing assignment source"))?;
                return Ok(Term {
                    site,
                    ty,
                    kind: TermKind::Update(Box::new(Update {
                        set,
                        position: *position,
                        start,
                        value,
                    })),
                });
            }
            if let Some(items) = s.literals.get(&source.site().offset) {
                return self.construction(module, source.site(), items, Some(ty), None, scope);
            }
        }
        self.expr(module, source, scope, ty.num_family())
    }
    pub(super) fn construction(
        &self,
        module: usize,
        open: Token<'a>,
        items: &[(Token<'a>, Expression<'a>)],
        annotation: Option<Type<'a>>,
        spelling: Option<SignatureType<'a>>,
        scope: &Scope<'a>,
    ) -> Result<Term<'a>, Diagnostic> {
        let count = items.len() as u128;
        let mut element = match annotation {
            Some(Type::Array(shape)) => {
                if count != shape.count {
                    let n = spelling
                        .and_then(|s| self.modules[module].arrays?.annotations.get(&s.name.offset))
                        .map_or(open, |a| a.1);
                    return Err(n.error(format!(
                        "declared array length {} differs from {count} elements",
                        shape.count
                    )));
                }
                Some(shape.element)
            }
            None => None,
            _ => return Err(open.error("array literal requires an Array type")),
        };
        let mut terms = Vec::new();
        for (site, e) in items {
            let expected = if annotation.is_some() {
                element.and_then(|x| x.ty().num_family())
            } else {
                None
            };
            let term = self.expr(module, e, scope, expected)?;
            let found = Element::resolve(term.ty, *site)?;
            let ty = *element.get_or_insert(found);
            if annotation.is_none() && !ty.identical(found) {
                return Err(site.error("incompatible array element identity"));
            }
            Self::binding_value(*site, &term, ty.ty())?;
            terms.push((*site, term));
        }
        let element =
            element.ok_or_else(|| open.error("empty array requires an explicit Array type"))?;
        Ok(Term {
            site: open,
            ty: Type::Array(Shape { count, element }),
            kind: TermKind::Array(terms),
        })
    }

    pub(super) fn access(
        &self,
        module: usize,
        t: Token<'a>,
        access: &Access<'a>,
        scope: &Scope<'a>,
    ) -> Result<Term<'a>, Diagnostic> {
        let owner = Self::local(t, scope)?;
        let Type::Array(shape) = owner.declaration.ty else {
            return Err(t.error("expected an array"));
        };
        let (ty, kind) = match access {
            Access::Length(field) => {
                if u64::try_from(shape.count).is_err() {
                    return Err(
                        field.error("array length exceeds supported numerical representation")
                    );
                }
                (
                    Type::Num(NumFamily::Natural, None),
                    TermKind::Length(owner, *field),
                )
            }
            Access::Index(open, e) => {
                let index = self.expr(module, e, scope, None)?;
                if !matches!(index.ty, Type::Num(..)) {
                    return Err(index
                        .site
                        .error("array index requires a public whole number"));
                }
                (
                    shape.element.ty(),
                    TermKind::Select(Box::new(Selection {
                        owner,
                        open: *open,
                        index,
                        required: (0, shape.count),
                    })),
                )
            }
        };
        Ok(Term { site: t, ty, kind })
    }
}

pub(super) fn check_parameter(ty: Type<'_>, site: Token<'_>) -> Result<(), Diagnostic> {
    match ty {
        Type::Array(Shape {
            element: Element::Number(_, d),
            ..
        }) if d.and_then(crate::council::interval::domain).is_none() => {
            Err(site
                .error("array parameters require a finite named numerical element domain or bool"))
        }
        Type::Array(_) | Type::Num(..) | Type::Bool => Ok(()),
        _ => Err(site.error("array modules require public scalar or array parameters")),
    }
}
