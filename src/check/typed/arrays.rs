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
    Record(&'a crate::parser::Composite<'a>),
    Nested(&'a [u128], Leaf<'a>),
}
#[derive(Clone, Copy)]
pub(crate) enum Leaf<'a> {
    Boolean,
    Number(NumFamily, Domain<'a>),
    Record(&'a crate::parser::Composite<'a>),
}
impl<'a> Element<'a> {
    pub(crate) fn ty(self) -> Type<'a> {
        match self {
            Self::Boolean => Type::Bool,
            Self::Record(d) => Type::Record(d),
            Self::Number(f, d) => Type::Num(f, d),
            Self::Nested(lengths, leaf) => Type::Array(Shape {
                count: lengths[0],
                element: if lengths.len() == 1 {
                    match leaf {
                        Leaf::Boolean => Self::Boolean,
                        Leaf::Number(f, d) => Self::Number(f, d),
                        Leaf::Record(d) => Self::Record(d),
                    }
                } else {
                    Self::Nested(&lengths[1..], leaf)
                },
            }),
        }
    }
    fn resolve(
        ty: Type<'a>,
        site: Token<'_>,
        dimensions: &'a std::sync::OnceLock<Vec<u128>>,
    ) -> Result<Self, Diagnostic> {
        match ty {
            Type::Bool => Ok(Self::Boolean),
            Type::Record(d) => Ok(Self::Record(d)),
            Type::Num(f, d) => Ok(Self::Number(f, d)),
            Type::Array(shape) => {
                let (tail, leaf) = match shape.element {
                    Self::Nested(ns, l) => (ns, l),
                    Self::Boolean => (&[][..], Leaf::Boolean),
                    Self::Number(f, d) => (&[][..], Leaf::Number(f, d)),
                    Self::Record(d) => (&[][..], Leaf::Record(d)),
                };
                if tail.len() >= 63 {
                    return Err(site.property(
                        "F1502",
                        "resource-limit",
                        "array nesting exceeds 64 levels",
                    ));
                }
                let ns = dimensions.get_or_init(|| {
                    std::iter::once(shape.count)
                        .chain(tail.iter().copied())
                        .collect()
                });
                if ns[0] != shape.count || &ns[1..] != tail {
                    return Err(site.error("incompatible nested array identity"));
                }
                Ok(Self::Nested(ns, leaf))
            }
            _ => Err(site.error("arrays require public scalar elements")),
        }
    }
    fn identical(self, b: Self) -> bool {
        match (self, b) {
            (Self::Boolean, Self::Boolean) => true,
            (Self::Record(x), Self::Record(y)) => std::ptr::eq(x, y),
            (Self::Nested(..), Self::Nested(..)) => self.ty().base_mismatch(b.ty()).is_none(),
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
    pub tail: Vec<(Token<'a>, Term<'a>, u128)>,
    pub length: Option<Token<'a>>,
}

impl<'a> Selection<'a> {
    pub(crate) fn indices(&self) -> impl Iterator<Item = &Term<'a>> {
        std::iter::once(&self.index).chain(self.tail.iter().map(|(_, e, _)| e))
    }
    pub(crate) fn selected(&self) -> Option<Type<'a>> {
        let mut ty = self.owner.declaration.ty;
        for _ in self.indices() {
            let Type::Array(a) = ty else { return None };
            ty = a.element.ty();
        }
        Some(ty)
    }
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
        let ty = match self.array_type(SignatureType {
            name: element,
            inner: None,
            borrow: None,
        })? {
            Some(t) => t,
            None => self.resolve(element)?,
        };
        let element = Element::resolve(
            ty,
            element,
            &self.arrays.unwrap().dimensions[&t.name.offset],
        )?;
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
        let contract = match (ty, &value.kind) {
            // Literal elements are charged once at construction, including
            // literals inside arguments, results and replacement values.
            (Type::Array(_), TermKind::Array(_)) => return Ok(()),
            (Type::Array(_), TermKind::Update(w)) => w
                .position
                .selected()
                .ok_or_else(|| site.error("invalid write path"))?,
            _ => ty,
        };
        let Type::Num(_, Some(domain)) = contract else {
            return Ok(());
        };
        let remaining = self
            .update_work
            .get()
            .checked_sub(domain.conditions.len())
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
                if self.mixed(module, site, target.declaration.ty) {
                    return self.record_path(module, target, Some(source), scope);
                }
                let selected = self.access(module, site, access, scope)?;
                let TermKind::Select(position) = selected.kind else {
                    return Err(site.error("expected indexed assignment"));
                };
                if position.length.is_some() {
                    return Err(site.error("cannot assign an array length"));
                }
                let value = self.contextual(module, source, scope, Some(selected.ty))?;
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
    pub(super) fn contextual(
        &self,
        module: usize,
        source: &Expression<'a>,
        scope: &Scope<'a>,
        expected: Option<Type<'a>>,
    ) -> Result<Term<'a>, Diagnostic> {
        if let Some(items) = self.modules[module]
            .arrays
            .and_then(|s| s.literals.get(&source.site().offset))
        {
            return self.construction(module, source.site(), items, expected, None, scope);
        }
        self.expr(module, source, scope, expected.and_then(Type::num_family))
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
            Some(Type::Num(..) | Type::Bool) => {
                return Err(open.error("array literal requires an Array type, not a scalar"))
            }
            _ => return Err(open.error("array literal requires an Array type")),
        };
        let mut terms = Vec::new();
        for (site, e) in items {
            let expected = if annotation.is_some() {
                element.map(|x| x.ty())
            } else {
                None
            };
            let term = self.contextual(module, e, scope, expected)?;
            let found = Element::resolve(
                term.ty,
                *site,
                &self.modules[module].arrays.unwrap().dimensions[&open.offset],
            )?;
            let ty = *element.get_or_insert(found);
            if annotation.is_none() && !ty.identical(found) {
                return Err(site.error("incompatible array element identity"));
            }
            Self::binding_value(*site, &term, ty.ty())?;
            if spelling.is_none() {
                self.charge_assignment(*site, ty.ty(), &term)?;
            }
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
            Access::Field(field) => return Err(field.error("unknown array field")),
            Access::Length(field) => {
                if self.modules[module]
                    .arrays
                    .unwrap()
                    .suffixes
                    .contains_key(&t.offset)
                {
                    return Err(field.error("length has no array suffix"));
                }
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
                let mut ty = shape.element.ty();
                let mut tail = vec![];
                let mut length = None;
                for part in self.modules[module]
                    .arrays
                    .unwrap()
                    .suffixes
                    .get(&t.offset)
                    .into_iter()
                    .flatten()
                {
                    let Type::Array(a) = ty else {
                        return Err(t.error("expected an array for nested access"));
                    };
                    match part {
                        Access::Field(field) => return Err(field.error("unknown array field")),
                        Access::Index(bracket, e) => {
                            let next = self.expr(module, e, scope, None)?;
                            if !matches!(next.ty, Type::Num(..)) {
                                return Err(next
                                    .site
                                    .error("array index requires a public whole number"));
                            }
                            tail.push((*bracket, next, a.count));
                            ty = a.element.ty();
                        }
                        Access::Length(field) => {
                            u64::try_from(a.count).map_err(|_| {
                                field.error(
                                    "array length exceeds supported numerical representation",
                                )
                            })?;
                            length = Some(*field);
                            ty = Type::Num(NumFamily::Natural, None);
                        }
                    }
                }
                (
                    ty,
                    TermKind::Select(Box::new(Selection {
                        owner,
                        open: *open,
                        index,
                        required: (0, shape.count),
                        tail,
                        length,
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
            element: element @ Element::Nested(..),
            ..
        }) => check_parameter(element.ty(), site),
        Type::Array(Shape {
            element: Element::Number(_, d),
            ..
        }) if d.and_then(crate::council::interval::domain).is_none() => {
            Err(site
                .error("array parameters require a finite named numerical element domain or bool"))
        }
        Type::Record(_) | Type::Array(_) | Type::Num(..) | Type::Bool => Ok(()),
        _ => Err(site.error("array modules require public scalar or array parameters")),
    }
}
