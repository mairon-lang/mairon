//! Independent, per-input-row collection facts. Parameter arrays have no
//! backing vector. Only explicit constructions retain positional witnesses.
use super::*;
use crate::check::typed::arrays::Selection;

// A binding version names a persistent value. Snapshots refer directly
// to their captured root. Neither updates nor joins duplicate prior nodes.
enum Node {
    Region {
        before: usize,
        region: Region,
        header: Option<usize>,
    },
    Store {
        before: usize,
        // Boolean expressions have no numerical word. Their identity and
        // type are checked by structural replay of the update expression.
        write: Box<(Word, Option<Word>)>,
    },
    Join {
        fork: usize,
        inputs: [Option<usize>; 2],
    },
}

#[derive(Default)]
pub(super) struct Collections {
    allocated: usize,
    pub(super) remaining: usize,
    pub(super) roots: HashMap<usize, usize>,
    pub(super) guards: HashMap<usize, Guard>,
    nodes: HashMap<usize, Node>,
    coordinates: HashMap<(usize, usize), [Option<Word>; 2]>,
    literals: HashMap<usize, (Vec<Option<Word>>, Option<Range>)>,
    reads: HashMap<(usize, Offset), Origin>,
}

impl Collections {
    pub(super) fn literal_range(&self, version: usize) -> Option<Range> {
        self.literals.get(self.roots.get(&version)?)?.1
    }
    pub(super) fn fresh_root(&mut self) -> Option<usize> {
        self.allocated = self.allocated.checked_add(1)?;
        usize::MAX
            .checked_sub(self.allocated)
            .filter(|id| *id > usize::MAX / 2)
    }

    pub(super) fn sweep(
        &mut self,
        head: usize,
        exit: usize,
        before: usize,
        site: usize,
        region: Region,
    ) {
        for (id, header) in [(head, Some(site)), (exit, None)] {
            self.nodes.insert(
                id,
                Node::Region {
                    before,
                    region,
                    header,
                },
            );
        }
    }

    pub(super) fn join(
        &mut self,
        fork: usize,
        join: &crate::check::typed::Join,
        edges: &[Option<Locals>; 2],
    ) {
        let mut inputs = [None; 2];
        let mut words = [None; 2];
        for (i, edge) in edges.iter().enumerate() {
            if let (Some(e), Some(id)) = (edge, join.incoming[i]) {
                inputs[i] = self.roots.get(&id).copied();
                words[i] = e.get(&id).copied();
            }
        }
        if words.iter().any(Option::is_some) {
            self.coordinates.insert((fork, join.version), words);
        }
        if inputs.iter().any(Option::is_some) {
            self.roots.insert(join.version, join.version);
            self.nodes.insert(join.version, Node::Join { fork, inputs });
        }
        self.remaining = self.remaining.saturating_sub(1);
    }

    // Only pair incoming coordinates produced by the very same fork.
    fn coordinate(&self, mut index: Word, fork: usize, arm: usize) -> Word {
        if let Some(Offset {
            origin: Some(Origin::Local(id)),
            delta: 0,
        }) = index.offset
        {
            if let Some(inputs) = self.coordinates.get(&(fork, id)) {
                return inputs[arm].unwrap_or(index);
            }
            if let Some(&Guard::Literal(origin, op, k)) = self.guards.get(&fork) {
                if id == origin {
                    if let Some(range) = index.range.branch(op, k, arm == 0) {
                        index.range = range;
                    }
                }
            }
        }
        index
    }
}

fn position(w: Word) -> Option<Offset> {
    w.range
        .singleton()
        .and_then(|n| i64::try_from(n).ok())
        .map(|delta| Offset {
            origin: None,
            delta,
        })
        .or(w.offset)
}

// A later guard can narrow the position captured by an earlier write.
// Look up its immutable origin, never the owner's current scalar binding.
fn refined_position(mut w: Word, locals: &Locals) -> Word {
    let Some(Offset {
        origin: Some(Origin::Local(version)),
        delta,
    }) = w.offset
    else {
        return w;
    };
    let Some(base) = locals.get(&version) else {
        return w;
    };
    if base.offset
        != Some(Offset {
            origin: Some(Origin::Local(version)),
            delta: 0,
        })
    {
        return w;
    }
    let shift = i128::from(delta);
    if let (Some(lo), Some(hi)) = (
        base.range.0.checked_add(shift),
        base.range.1.checked_add(shift),
    ) {
        let overlap = Range(w.range.0.max(lo), w.range.1.min(hi));
        if overlap.0 <= overlap.1 {
            w.range = overlap;
        }
    }
    if let Some(k) = base.excluded.and_then(|k| k.checked_add(shift)) {
        w.excluded = Some(k);
    }
    w
}

fn equal(a: Word, b: Word, locals: &Locals, edge: Option<(Guard, usize)>) -> Option<bool> {
    let (a, b) = (refined_position(a, locals), refined_position(b, locals));
    if a.range.1 < b.range.0 || b.range.1 < a.range.0 {
        return Some(false);
    }
    if let (Some(x), Some(y)) = (a.range.singleton(), b.range.singleton()) {
        return Some(x == y);
    }
    if a.excluded.is_some() && a.excluded == b.range.singleton()
        || b.excluded.is_some() && b.excluded == a.range.singleton()
    {
        return Some(false);
    }
    if let (Some(x), Some(y)) = (a.offset, b.offset) {
        if x.origin == y.origin {
            return Some(x.delta == y.delta);
        }
    }
    let key = Difference::between(a, b)?.key()?;
    if let Some((Guard::Difference(d, op), arm)) = edge {
        if d.key() == Some(key) {
            match if arm == 0 { op } else { op.negated() } {
                Comparison::Equal => return Some(true),
                Comparison::Less | Comparison::Greater | Comparison::Unequal => return Some(false),
                _ => {}
            }
        }
    }
    locals.comparisons.get(&key).copied()
}

impl Replay<'_, '_> {
    pub(super) fn collection(
        &mut self,
        id: usize,
        ty: Type<'_>,
        value: &Term<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) {
        let Type::Array(shape) = ty else {
            self.exhausted = true;
            return;
        };
        self.note(c, value.site, "collection version", true);
        let mut root = id;
        match &value.kind {
            TermKind::Array(items) => self.construct(id, ty, items, c, locals),
            TermKind::Read(source) => {
                let Some(&captured) = self.collections.roots.get(&source.version) else {
                    self.exhausted = true;
                    return;
                };
                root = captured;
            }
            TermKind::Update(w) => {
                let index = self.index(&w.position, c, locals, shape.count);
                let replacement = self
                    .term(&w.value, c, locals)
                    .map(|w| w.with_origin(Origin::Element(id)));
                self.contract(
                    c,
                    w.start,
                    "array replacement",
                    shape.element.ty(),
                    replacement,
                );
                if let (Some(index), Some(&before)) =
                    (index, self.collections.roots.get(&w.position.owner.version))
                {
                    self.collections.nodes.insert(
                        id,
                        Node::Store {
                            before,
                            write: Box::new((index, replacement)),
                        },
                    );
                }
            }
            _ => self.exhausted = true,
        }
        self.collections.roots.insert(id, root);
    }

    fn index(
        &mut self,
        r: &Selection<'_>,
        c: &Contract<'_>,
        locals: &Locals,
        count: u128,
    ) -> Option<Word> {
        let index = self.term(&r.index, c, locals);
        let valid = index.is_some_and(|w| {
            w.range.0 >= 0 && u128::try_from(w.range.1).is_ok_and(|hi| hi < count)
        });
        self.note(c, r.index.site, "array index", valid);
        if !valid {
            self.coverage
                .unproved_index
                .get_or_insert((r.index.site.offset, r.index.site.width));
        }
        index.filter(|_| valid)
    }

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
        let Type::Array(shape) = r.owner.declaration.ty else {
            self.exhausted = true;
            return None;
        };
        let index = self.index(r, c, locals, shape.count)?;
        let Type::Num(f, d) = shape.element.ty() else {
            return None;
        };
        let owner = *self.collections.roots.get(&r.owner.version)?;
        let mut pending = vec![(owner, index, None::<(usize, usize)>)];
        let mut seen = std::collections::BTreeSet::new();
        let mut result: Option<Word> = None;
        let mut identity = owner;
        // Visit each reachable value/position pair at most once per read.
        // Spend shared replay fuel even when several paths converge.
        while let Some((id, i, edge)) = pending.pop() {
            let Some(left) = self.collections.remaining.checked_sub(1) else {
                self.exhausted = true;
                return None;
            };
            self.collections.remaining = left;
            if !seen.insert((id, i.offset, i.range, i.excluded, edge)) {
                continue;
            }
            let word = match self.collections.nodes.get(&id) {
                Some(&Node::Region {
                    before,
                    region,
                    header,
                }) => {
                    let positions = region.positions;
                    // At the header only positions strictly behind the next
                    // write have been visited. Unknown order needs both roots.
                    let processed = match header {
                        None => Some(true),
                        Some(site) => i.offset.and_then(|p| {
                            (p.origin == Some(Origin::Header(site, region.driver))).then(|| {
                                let delta = i128::from(p.delta);
                                if region.forward {
                                    delta < region.offset
                                } else {
                                    delta > region.offset
                                }
                            })
                        }),
                    };
                    if processed != Some(true) || i.range.0 < positions.0 || i.range.1 > positions.1
                    {
                        pending.push((before, i, edge));
                    }
                    if processed == Some(false)
                        || i.range.1 < positions.0
                        || i.range.0 > positions.1
                    {
                        if id == identity {
                            identity = before;
                        }
                        continue;
                    }
                    Word::ranged(f, region.values)
                }
                Some(Node::Store { before, write }) => {
                    let before = *before;
                    let (written, replacement) = **write;
                    let guard = edge.and_then(|(fork, arm)| {
                        self.collections.guards.get(&fork).map(|g| (*g, arm))
                    });
                    let matches = equal(i, written, locals, guard);
                    if matches != Some(true) {
                        pending.push((before, i, edge))
                    }
                    if matches == Some(false) {
                        if id == identity {
                            identity = before;
                        }
                        continue;
                    }
                    replacement?
                }
                Some(&Node::Join { fork, inputs }) => {
                    for (arm, input) in inputs.into_iter().enumerate() {
                        if let Some(base) = input {
                            pending.push((
                                base,
                                self.collections.coordinate(i, fork, arm),
                                Some((fork, arm)),
                            ))
                        }
                    }
                    continue;
                }
                None => {
                    let literal = self.collections.literals.get(&id);
                    let mut word =
                        if let (Some((values, _)), Some(k)) = (literal, i.range.singleton()) {
                            (*values.get(usize::try_from(k).ok()?)?)?
                        } else if let Some(contract) = d {
                            self.refined_word(f, contract.name.offset)?
                        } else if let Some((_, Some(hull))) = literal {
                            Word::ranged(f, *hull)
                        } else if f == NumFamily::Natural {
                            Word::ranged(f, Range(0, i128::from(u64::MAX)))
                        } else {
                            self.note(c, site, "collection header element representation", false);
                            return None;
                        };
                    if i.range.singleton().is_none() {
                        if let Some((_, Some(hull))) = literal {
                            word.range = *hull;
                        }
                    }
                    if let Some(origin) =
                        position(i).and_then(|k| self.collections.reads.get(&(id, k)))
                    {
                        word = word.with_origin(*origin);
                    }
                    word
                }
            };
            result = Some(match result {
                None => word,
                Some(prev) => {
                    let mut merged = Word::ranged(f, prev.range.join(word.range));
                    if prev.offset == word.offset {
                        merged.offset = word.offset;
                    }
                    merged
                }
            });
        }
        let mut result = result?;
        if let Some(contract) = d {
            result.contract = Some(contract.name.offset);
        }
        self.note(
            c,
            site,
            "array result representation",
            result.range.fits_native(),
        );
        let origin = Origin::Local(site.offset);
        let key = position(index);
        if result.offset.is_none() {
            let canonical = if let Some(k) = key {
                *self
                    .collections
                    .reads
                    .entry((identity, k))
                    .or_insert(origin)
            } else {
                origin
            };
            result = result.with_origin(canonical);
        }
        if let Some(Offset {
            origin: Some(Origin::Local(id)),
            delta: 0,
        }) = result.offset
        {
            if let Some(refined) = locals.get(&id).filter(|w| w.offset == result.offset) {
                return Some(*refined);
            }
        }
        Some(result)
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
