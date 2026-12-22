//! Independent, per-input-row collection facts. Parameter arrays have no
//! backing vector. Only explicit constructions retain positional witnesses.
use super::*;
use crate::check::typed::arrays::Selection;

#[derive(Default)]
pub(super) struct Collections {
    literals: HashMap<usize, (Vec<Option<Word>>, Option<Range>)>,
    reads: HashMap<(usize, Offset), Origin>,
}

impl Replay<'_, '_> {
    pub(super) fn construct(
        &mut self,
        owner: usize,
        ty: Type<'_>,
        items: &[(Token<'_>, Term<'_>)],
        c: &Contract<'_>,
        locals: &Locals,
    ) {
        let Type::Array(shape) = ty else {
            self.exhausted = true;
            return;
        };
        let mut values = Vec::new();
        let mut hull: Option<Range> = None;
        for (start, item) in items {
            let word = self
                .term(item, c, locals)
                .map(|w| w.with_origin(Origin::Element(start.offset)));
            if matches!(shape.element.ty(), Type::Bool) {
                self.note(c, *start, "Boolean array element", true);
            }
            self.contract(c, *start, "array element", shape.element.ty(), word);
            if let Some(w) = word {
                hull = Some(hull.map_or(w.range, |r| r.join(w.range)))
            }
            values.push(word);
        }
        self.collections.literals.insert(owner, (values, hull));
    }

    pub(super) fn select(
        &mut self,
        site: Token<'_>,
        r: &Selection<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) -> Option<Word> {
        let index = self.term(&r.index, c, locals);
        let Type::Array(shape) = r.owner.declaration.ty else {
            self.exhausted = true;
            return None;
        };
        let valid = index.is_some_and(|w| {
            w.range.0 >= 0 && u128::try_from(w.range.1).is_ok_and(|hi| hi < shape.count)
        });
        self.note(c, r.index.site, "array index", valid);
        if !valid {
            self.coverage
                .unproved_index
                .get_or_insert((r.index.site.offset, r.index.site.width));
        }
        let w = index.filter(|_| valid)?;
        let Type::Num(f, d) = shape.element.ty() else {
            return None;
        };
        let owner = r.owner.version;
        let literal = self.collections.literals.get(&owner);
        if let (Some((values, _)), Some(i)) = (literal, w.range.singleton()) {
            return *values.get(usize::try_from(i).ok()?)?;
        }
        let mut result = if let Some(contract) = d {
            self.refined_word(f, contract.name.offset)?
        } else {
            Word::ranged(f, literal?.1?)
        };
        if let Some((_, Some(hull))) = literal {
            result.range = *hull;
        }
        self.note(
            c,
            site,
            "array result representation",
            result.range.fits_native(),
        );
        // A proven singleton or exact affine origin is an identity. An
        // interval shared by unrelated operands is never an identity.
        let key = w
            .range
            .singleton()
            .and_then(|n| i64::try_from(n).ok())
            .map(|delta| Offset {
                origin: None,
                delta,
            })
            .or(w.offset);
        let origin = Origin::Local(site.offset);
        let id = if let Some(k) = key {
            *self.collections.reads.entry((owner, k)).or_insert(origin)
        } else {
            origin
        };
        if let Origin::Local(version) = id {
            if let Some(refined) = locals.get(&version) {
                return Some(*refined);
            }
        }
        Some(result.with_origin(id))
    }
}

// A selection can occur directly in the guard, with no source binding.
// Its original site gives it a distinct slot in the ordinary branch frame.
pub(super) fn comparison(
    locals: &mut Locals,
    word: Word,
    op: Comparison,
    k: i128,
) -> Option<Guard> {
    for outcome in [false, true] {
        if word.range.branch(op, k, outcome).is_none() {
            return Some(Guard::Known(!outcome));
        }
    }
    let offset = word.offset?;
    let Origin::Local(id) = offset.origin? else {
        return None;
    };
    let base = Offset { delta: 0, ..offset };
    if offset == base && locals.get(&id).is_none() {
        locals.define(id, None, word);
    }
    if locals.get(&id)?.offset != Some(base) {
        return None;
    }
    Some(Guard::Literal(
        id,
        op,
        k.checked_sub(i128::from(offset.delta))?,
    ))
}

// Apply a branch constraint only to immutable aliases of the same word,
// translating each checked constant offset independently.
pub(super) fn refine_aliases(locals: &mut Locals, base: Option<Offset>, range: Range) {
    let Some(Offset {
        origin: Some(origin),
        delta,
    }) = base
    else {
        return;
    };
    for word in locals.values_mut() {
        let Some(alias) = word.offset.filter(|a| a.origin == Some(origin)) else {
            continue;
        };
        let shift = i128::from(alias.delta) - i128::from(delta);
        if let (Some(lo), Some(hi)) = (range.0.checked_add(shift), range.1.checked_add(shift)) {
            let intersection = Range(word.range.0.max(lo), word.range.1.min(hi));
            if intersection.0 <= intersection.1 {
                word.range = intersection;
            }
        }
    }
}
