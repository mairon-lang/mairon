//! Independent, per-input-row collection facts. Parameter arrays have no
//! backing vector. Only explicit constructions retain positional witnesses.
use super::*;
use crate::check::typed::arrays::Selection;
use crate::check::typed::records::{members, Operation, Step};

#[derive(Clone, Copy)]
enum Component {
    Root(usize),
    Scalar(Option<Word>),
}

// A binding version names a persistent value. Snapshots refer directly
// to their captured root. Neither updates nor joins duplicate prior nodes.
enum Node {
    Region {
        before: usize,
        region: std::rc::Rc<Region>,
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

// A complete hull for each inhabited unrefined path. Field offsets distinguish
// variants and zero stands for any array element. Missing paths in a complete
// value are uninhabited. A missing input summary instead invalidates the whole
// union, so a partially discovered call cannot justify a narrower range.
#[derive(Default)]
pub(super) struct Leaves {
    unknown: bool,
    // Set only beneath a checked alternative with no paths in a complete
    // summary. An inhabited unrefined descendant would contribute a path.
    vacant_payload: bool,
    ranges: std::collections::BTreeMap<Vec<usize>, Range>,
}

impl Leaves {
    pub(super) fn field_range(&self, key: usize, ty: Type<'_>) -> Option<Range> {
        if self.unknown {
            return None;
        }
        match ty {
            Type::Num(_, None) => self.ranges.get([key].as_slice()).copied(),
            Type::Array(a) if matches!(a.element.ty(), Type::Num(_, None)) => {
                self.ranges.get([key, 0].as_slice()).copied()
            }
            _ => None,
        }
    }

    fn add(&mut self, path: Vec<usize>, range: Range) {
        self.ranges
            .entry(path)
            .and_modify(|r| *r = r.join(range))
            .or_insert(range);
    }

    fn extend(&mut self, source: Option<&Self>, prefix: Option<usize>, fuel: &mut usize) {
        let Some(source) = source.filter(|s| !s.unknown) else {
            self.unknown = true;
            return;
        };
        for (path, &range) in &source.ranges {
            *fuel = fuel.saturating_sub(1 + path.len());
            if *fuel == 0 {
                self.unknown = true;
                return;
            }
            self.add(
                prefix.into_iter().chain(path.iter().copied()).collect(),
                range,
            );
        }
    }

    fn range(&self, key: usize, payload: bool) -> Option<Range> {
        if self.unknown {
            return None;
        }
        self.ranges.get([key].as_slice()).copied().or_else(|| {
            // Zero represents the empty set only after an alternative check.
            (payload || self.vacant_payload).then_some(Range::literal(0))
        })
    }
}

pub(super) type AggregateReturns = std::collections::BTreeMap<Vec<Range>, std::rc::Rc<Leaves>>;

#[test]
fn incomplete_return_does_not_prove_a_leaf_bound() {
    let mut arm = Leaves::default();
    arm.add(vec![17], Range::literal(42));
    let mut result = Leaves::default();
    let mut fuel = 10;
    result.extend(Some(&arm), None, &mut fuel);
    assert_eq!(result.range(17, false), Some(Range::literal(42)));
    assert_eq!(result.range(23, false), None);
    assert_eq!(result.range(23, true), Some(Range::literal(0)));
    result.extend(None, None, &mut fuel);
    result.extend(Some(&arm), None, &mut fuel);
    assert_eq!(result.range(17, false), None);
    assert_eq!(result.range(23, true), None);
    assert_eq!(result.range(23, false), None);

    let mut facts = Collections {
        remaining: 100,
        ..Default::default()
    };
    facts.receive(1, Some(&std::rc::Rc::new(arm)));
    let required = facts.project(1, 23, false).unwrap();
    assert_eq!(facts.leaves[&required].range(17, false), None);
    facts.receive(2, Some(&std::rc::Rc::new(result)));
    let unresolved = facts.project(2, 23, true).unwrap();
    assert!(!facts.leaves.contains_key(&unresolved));
}

#[derive(Default)]
pub(super) struct Collections {
    leaves: HashMap<usize, std::rc::Rc<Leaves>>,
    pub(super) returned: Leaves,
    checked: HashSet<usize>,
    limits: HashMap<Origin, Range>,
    predicates: HashSet<(Offset, Comparison, Offset)>,
    pub(super) tests: HashMap<usize, (usize, usize, bool, usize)>,
    variants: HashMap<usize, usize>,
    fields: HashMap<(usize, usize), Component>,
    indexed: HashMap<(usize, Offset), usize>,
    allocated: usize,
    pub(super) remaining: usize,
    pub(super) roots: HashMap<usize, usize>,
    pub(super) guards: HashMap<usize, Guard>,
    nodes: HashMap<usize, Node>,
    children: HashMap<usize, Vec<usize>>,
    replacements: HashMap<usize, (usize, Word, usize)>,
    coordinates: HashMap<(usize, usize), [Option<Word>; 2]>,
    literals: HashMap<usize, (Vec<Option<Word>>, Option<Range>)>,
    reads: HashMap<(usize, Offset), Origin>,
}

impl Collections {
    pub(super) fn preserve_field(&mut self, before: usize, head: usize, exit: usize, key: usize) {
        if let Some(&field) = self.fields.get(&(before, key)) {
            self.fields.insert((head, key), field);
            self.fields.insert((exit, key), field);
        }
    }

    // Only ranges cross a call. Tags, identities and relational facts remain
    // local to their input row and still require the usual projection proofs.
    pub(super) fn receive(&mut self, root: usize, summary: Option<&std::rc::Rc<Leaves>>) {
        if let Some(leaves) = summary {
            self.leaves.insert(root, leaves.clone());
        }
    }

    pub(super) fn parameter(&mut self, id: usize) {
        self.roots.insert(id, id);
        // Aggregate parameters require finite declared numerical domains.
        // Refined observations use those domains directly.
        self.leaves.insert(id, Default::default());
    }

    fn include(&mut self, result: &mut Leaves, root: usize, prefix: Option<usize>) {
        self.remaining = self.remaining.saturating_sub(1);
        result.extend(
            self.leaves.get(&root).map(AsRef::as_ref),
            prefix,
            &mut self.remaining,
        );
    }

    fn append(&mut self, result: &mut Leaves, key: usize, component: Component) {
        match component {
            Component::Root(root) => self.include(result, root, Some(key)),
            Component::Scalar(Some(w)) => {
                self.remaining = self.remaining.saturating_sub(1);
                result.add(vec![key], w.range);
            }
            Component::Scalar(None) => {}
        }
    }

    pub(super) fn project(&mut self, root: usize, key: usize, payload: bool) -> Option<usize> {
        let child = self.fresh_root()?;
        if let Some(source) = self.leaves.get(&root).filter(|s| !s.unknown) {
            let mut leaves = Leaves::default();
            for (path, &range) in &source.ranges {
                self.remaining = self.remaining.saturating_sub(1 + path.len());
                if self.remaining == 0 {
                    return None;
                }
                if path.first() == Some(&key) {
                    leaves.add(path[1..].to_vec(), range);
                }
            }
            leaves.vacant_payload = source.vacant_payload || (payload && leaves.ranges.is_empty());
            self.leaves.insert(child, leaves.into());
        }
        Some(child)
    }

    fn replace(&mut self, next: usize, before: usize, key: usize, value: Component) {
        let mut leaves = Leaves::default();
        self.include(&mut leaves, before, None);
        if key != 0 {
            leaves.ranges.retain(|path, _| path.first() != Some(&key));
        }
        self.append(&mut leaves, key, value);
        self.leaves.insert(next, leaves.into());
    }

    pub(super) fn restrict(&self, mut w: Word) -> Option<Word> {
        if let Some(Offset {
            origin: Some(origin),
            delta,
        }) = w.offset
        {
            if let Some(r) = self.limits.get(&origin) {
                let lo = r.0.checked_add(delta.into())?;
                let hi = r.1.checked_add(delta.into())?;
                w.range = Range(w.range.0.max(lo), w.range.1.min(hi));
                if w.range.0 > w.range.1 {
                    return None;
                }
                if let Some(n) = w.range.singleton() {
                    w.residue = Residue::literal(n);
                }
            }
        }
        Some(w)
    }
    fn bound(&mut self, w: Word, r: Range) -> Option<()> {
        if let Some(Offset {
            origin: Some(origin),
            delta,
        }) = w.offset
        {
            let r = Range(
                r.0.checked_sub(delta.into())?,
                r.1.checked_sub(delta.into())?,
            );
            self.limits
                .entry(origin)
                .and_modify(|old| {
                    *old = Range(old.0.max(r.0), old.1.min(r.1));
                })
                .or_insert(r);
        }
        Some(())
    }
    pub(super) fn relates(&self, left: Word, op: Comparison, right: Word) -> bool {
        left.offset.zip(right.offset).is_some_and(|(a, b)| {
            self.predicates.contains(&(a, op, b)) || self.predicates.contains(&(b, op.swapped(), a))
        })
    }
    pub(super) fn literal_range(&self, version: usize) -> Option<Range> {
        self.literals.get(self.roots.get(&version)?)?.1
    }
    pub(super) fn fresh_root(&mut self) -> Option<usize> {
        self.allocated = self.allocated.checked_add(1)?;
        usize::MAX
            .checked_sub(self.allocated)
            .filter(|id| *id > usize::MAX / 2)
    }

    pub(super) fn sweep_field(
        &mut self,
        before: usize,
        head: usize,
        exit: usize,
        key: usize,
        region: Region,
    ) -> Option<()> {
        let initial = match self.fields.get(&(before, key)) {
            Some(Component::Root(root)) => *root,
            Some(_) => return None,
            None => self.project(before, key, false)?,
        };
        let current = self.fresh_root()?;
        let final_root = self.fresh_root()?;
        self.sweep(current, final_root, initial, region.site, region);
        self.fields.insert((head, key), Component::Root(current));
        self.fields.insert((exit, key), Component::Root(final_root));
        Some(())
    }

    pub(super) fn sweep(
        &mut self,
        head: usize,
        exit: usize,
        before: usize,
        site: usize,
        region: Region,
    ) {
        let region = std::rc::Rc::new(region);
        for (id, header) in [(head, Some(site)), (exit, None)] {
            let mut leaves = Leaves::default();
            self.include(&mut leaves, before, None);
            leaves.add(vec![0], region.values);
            self.leaves.insert(id, leaves.into());
            self.nodes.insert(
                id,
                Node::Region {
                    before,
                    region: region.clone(),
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
            let mut tags = inputs.iter().zip(edges).filter_map(|(input, edge)| {
                let id = (*input)?;
                Some(
                    edge.as_ref()?
                        .active
                        .get(&id)
                        .or_else(|| self.variants.get(&id))
                        .copied(),
                )
            });
            if let Some(Some(tag)) = tags.next() {
                if tags.all(|other| other == Some(tag)) {
                    self.variants.insert(join.version, tag);
                }
            }
            let mut leaves = Leaves::default();
            for (input, edge) in inputs.iter().zip(edges) {
                if edge.is_some() {
                    if let Some(root) = input {
                        self.include(&mut leaves, *root, None);
                    } else {
                        leaves.unknown = true;
                    }
                }
            }
            self.leaves.insert(join.version, leaves.into());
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
    w.excluded.extend_shifted(base.excluded, shift);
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
    if b.range.singleton().is_some_and(|k| a.excluded.contains(k))
        || a.range.singleton().is_some_and(|k| b.excluded.contains(k))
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
    // Include the zero-visit case. The two new roots share bounds, not identities.
    pub(super) fn loop_field(
        &mut self,
        before: usize,
        head: usize,
        exit: usize,
        key: usize,
        writes: Range,
    ) -> Option<()> {
        let ty = self.ir.records.fields[&key];
        if let Type::Num(family, None) = ty {
            let range = self.numerical_field(before, key, false)?.range.join(writes);
            for root in [head, exit] {
                let word = Word::ranged(family, range).with_origin(Origin::Field(root, key));
                self.collections
                    .fields
                    .insert((root, key), Component::Scalar(Some(word)));
            }
        } else if matches!(ty, Type::Array(a) if matches!(a.element.ty(), Type::Num(_, None))) {
            let initial = match self.collections.fields.get(&(before, key)) {
                Some(Component::Root(root)) => self
                    .collections
                    .leaves
                    .get(root)
                    .and_then(|s| s.range(0, false)),
                _ => self
                    .collections
                    .leaves
                    .get(&before)
                    .and_then(|s| s.field_range(key, ty)),
            };
            if let Some(initial) = initial {
                self.spend(2)?;
                let mut leaves = Leaves::default();
                leaves.add(vec![0], initial.join(writes));
                let summary = std::rc::Rc::new(leaves);
                for root in [head, exit] {
                    let child = self.collections.fresh_root()?;
                    self.collections.receive(child, Some(&summary));
                    self.collections
                        .fields
                        .insert((root, key), Component::Root(child));
                }
            }
        }
        Some(())
    }

    // Only opaque fields acquire a new identity. A copied or replaced field
    // keeps the word (including any refinement and origin) already proved for it.
    fn numerical_field(&mut self, root: usize, key: usize, payload: bool) -> Option<Word> {
        self.spend(1)?;
        if let Some(&field) = self.collections.fields.get(&(root, key)) {
            let Component::Scalar(Some(word)) = field else {
                return None;
            };
            return self.collections.restrict(word);
        }
        let Type::Num(family, domain) = self.ir.records.fields[&key] else {
            return None;
        };
        let word = if let Some(r) = domain {
            self.refined_word(family, r.name.offset)?
        } else {
            let summary = self.collections.leaves.get(&root)?;
            Word::ranged(family, summary.range(key, payload)?)
        }
        .with_origin(Origin::Field(root, key));
        self.collections
            .fields
            .insert((root, key), Component::Scalar(Some(word)));
        self.collections.restrict(word)
    }

    pub(super) fn abstract_field(
        &mut self,
        root: usize,
        d: &crate::parser::Composite<'_>,
        key: usize,
    ) -> Option<Word> {
        if !self.collections.checked.contains(&root) {
            self.predicate(d, root, None)?;
            self.collections.checked.insert(root);
        }
        self.numerical_field(root, key, false)
    }
    fn predicate(
        &mut self,
        d: &crate::parser::Composite<'_>,
        root: usize,
        construction: Option<&Locals>,
    ) -> Option<()> {
        use crate::parser::Expression as E;
        fn operand(
            replay: &mut Replay<'_, '_>,
            d: &crate::parser::Composite<'_>,
            root: usize,
            e: &E<'_>,
            construction: Option<&Locals>,
        ) -> Option<Word> {
            replay.spend(1)?;
            replay.spend(1)?;
            let r = match e {
                E::Atom(n) if n.kind == "number" => {
                    Word::literal(NumFamily::Natural, n.integer().ok()?)
                }
                E::Field(base, k) if matches!(**base,E::Atom(t) if t.text=="itself") => {
                    replay.spend(d.fields.len())?;
                    let (f, _) = d.fields.iter().find(|(f, _)| f.text == k.text)?;
                    let word = replay.numerical_field(root, f.offset, false)?;
                    if word.family != NumFamily::Natural {
                        return None;
                    }
                    word
                }
                E::Binary(op, l, r) => {
                    let arithmetic = match op.text {
                        "+" => Arithmetic::Add,
                        "-" => Arithmetic::Subtract,
                        "*" => Arithmetic::Multiply,
                        _ => return None,
                    };
                    let a = operand(replay, d, root, l, construction)?;
                    let b = operand(replay, d, root, r, construction)?;
                    replay.arithmetic(arithmetic, a, b, construction)?
                }
                _ => return None,
            };
            (r.range.0 >= 0 && r.range.fits_native()).then_some(r)
        }
        let Some(e) = &d.contract else {
            return Some(());
        };
        let mut pending = vec![e];
        while let Some(expr) = pending.pop() {
            self.spend(1)?;
            let E::Binary(op, l, r) = expr else {
                return None;
            };
            if op.text == "&&" {
                pending.extend([l.as_ref(), r.as_ref()]);
                continue;
            }
            let left = operand(self, d, root, l, construction)?;
            let right = operand(self, d, root, r, construction)?;
            let (a, b) = (left.range, right.range);
            let cmp = Comparison::resolve(*op).ok()?;
            let relation = left.offset.zip(right.offset).map(|(a, b)| (a, cmp, b));
            let Some(locals) = construction else {
                if let Some(key) = relation {
                    self.collections.predicates.insert(key);
                }
                let (x, y) = match op.text {
                    "==" => (b, a),
                    "<" => (
                        Range(a.0, b.1.checked_sub(1)?),
                        Range(a.0.checked_add(1)?, b.1),
                    ),
                    "<=" => (Range(a.0, b.1), Range(a.0, b.1)),
                    ">" => (
                        Range(b.0.checked_add(1)?, a.1),
                        Range(b.0, a.1.checked_sub(1)?),
                    ),
                    ">=" => (Range(b.0, a.1), Range(b.0, a.1)),
                    "!=" => continue,
                    _ => return None,
                };
                self.collections.bound(left, x)?;
                self.collections.bound(right, y)?;
                continue;
            };
            if self.collections.relates(left, cmp, right) {
                continue;
            }
            let ok = match op.text {
                "==" => a.singleton().is_some() && a == b,
                "!=" => a.1 < b.0 || b.1 < a.0,
                "<" => a.1 < b.0,
                "<=" => a.1 <= b.0,
                ">" => a.0 > b.1,
                ">=" => a.0 >= b.1,
                _ => false,
            };
            if !ok {
                self.spend(1)?;
                if self
                    .arithmetic_origins
                    .comparison(left, cmp, right)
                    .is_some_and(|goal| locals.bounds.implies(goal))
                {
                    continue;
                }
                return None;
            }
        }
        Some(())
    }
    fn component(
        &mut self,
        v: &Term<'_>,
        ty: Type<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) -> Option<Component> {
        if matches!(ty, Type::Record(_) | Type::Array(_)) {
            return self.captured(v, c, locals).map(Component::Root);
        }
        let w = self.term(v, c, locals);
        if !self.contract(c, v.site, "aggregate field", ty, w) {
            return None;
        }
        Some(Component::Scalar(w))
    }

    pub(super) fn record(
        &mut self,
        t: &Term<'_>,
        op: &Operation<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) -> Option<Word> {
        let result = self.record_value(t, op, c, locals);
        self.note(
            c,
            t.site,
            "aggregate projection and active alternative",
            result.is_some(),
        );
        match result? {
            Component::Root(root) => {
                self.collections.roots.insert(t.site.offset, root);
                None
            }
            Component::Scalar(word) => word,
        }
    }

    fn record_value(
        &mut self,
        t: &Term<'_>,
        op: &Operation<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) -> Option<Component> {
        let id = t.site.offset;
        match op {
            Operation::Build {
                declaration,
                variant,
                fields,
            } => {
                if let Some(i) = variant {
                    self.collections.variants.insert(id, *i);
                }
                let mut leaves = Leaves::default();
                for (_, k, v) in fields {
                    let child = self.component(v, self.ir.records.fields[&k.offset], c, locals)?;
                    self.collections.append(&mut leaves, k.offset, child);
                    self.collections.fields.insert((id, k.offset), child);
                }
                self.collections.leaves.insert(id, leaves.into());
                self.predicate(declaration, id, Some(locals))?;
                self.collections.checked.insert(id);
                Some(Component::Root(id))
            }
            Operation::Test {
                input,
                variant,
                equal,
            } => {
                let Type::Record(d) = input.ty else {
                    return None;
                };
                let root = self.captured(input, c, locals)?;
                self.collections
                    .tests
                    .insert(id, (root, *variant, *equal, d.variants.len()));
                Some(Component::Scalar(None))
            }
            Operation::Path {
                owner,
                steps,
                value,
            } => {
                let mut ty = owner.declaration.ty;
                let mut current = Component::Root(*self.collections.roots.get(&owner.version)?);
                let mut parents = vec![];
                for step in steps {
                    self.spend(1)?;
                    let Component::Root(root) = current else {
                        return None;
                    };
                    match (ty, step) {
                        (Type::Record(d), Step::Field(_, k)) => {
                            // Opaque parameter, call, join and loop roots have the
                            // declared invariant, never the identity of a prior root.
                            if !self.collections.checked.contains(&root) {
                                self.predicate(d, root, None)?;
                                self.collections.checked.insert(root);
                            }
                            self.spend(d.fields.len() + d.variants.len())?;
                            for (_, fields) in &d.variants {
                                self.spend(fields.len())?;
                            }
                            let (variant, _, _) = members(d).find(|(_, f, _)| f == k)?;
                            if let Some(tag) = variant {
                                let known = locals
                                    .active
                                    .get(&root)
                                    .or_else(|| self.collections.variants.get(&root));
                                if d.variants.len() != 1 && known != Some(&tag) {
                                    return None;
                                }
                            }
                            parents.push((root, Some((d, k.offset)), None));
                            ty = self.ir.records.fields[&k.offset];
                            current = if matches!(ty, Type::Num(..)) {
                                Component::Scalar(Some(self.numerical_field(
                                    root,
                                    k.offset,
                                    variant.is_some(),
                                )?))
                            } else if let Some(&child) =
                                self.collections.fields.get(&(root, k.offset))
                            {
                                child
                            } else {
                                let child = match ty {
                                    Type::Array(_) | Type::Record(_) => {
                                        Component::Root(self.collections.project(
                                            root,
                                            k.offset,
                                            variant.is_some(),
                                        )?)
                                    }
                                    Type::Bool => Component::Scalar(None),
                                    _ => return None,
                                };
                                self.collections.fields.insert((root, k.offset), child);
                                child
                            };
                        }
                        (Type::Array(a), Step::Index(at, e, _)) => {
                            let i = self.index(e, c, locals, a.count)?;
                            parents.push((root, None, Some(i)));
                            ty = a.element.ty();
                            current = if matches!(ty, Type::Record(_) | Type::Array(_)) {
                                Component::Root(self.child(root, i, locals)?)
                            } else {
                                Component::Scalar(self.read_element(*at, ty, root, i, c, locals))
                            };
                        }
                        (Type::Array(a), Step::Length(_)) => {
                            return Some(Component::Scalar(Some(Word::literal(
                                NumFamily::Natural,
                                i128::try_from(a.count).ok()?,
                            ))))
                        }
                        _ => return None,
                    }
                }
                if let Some(v) = value {
                    current = self.component(v, ty, c, locals)?;
                    for (parent, field, coordinate) in parents.into_iter().rev() {
                        let next = self.collections.fresh_root()?;
                        if let Some((d, key)) = field {
                            if let Some(&tag) = self
                                .collections
                                .variants
                                .get(&parent)
                                .or_else(|| locals.active.get(&parent))
                            {
                                self.collections.variants.insert(next, tag);
                            }
                            for (_, other, _) in members(d) {
                                self.spend(1)?;
                                let old = self
                                    .collections
                                    .fields
                                    .get(&(parent, other.offset))
                                    .copied();
                                if let Some(old) = old {
                                    self.collections.fields.insert((next, other.offset), old);
                                }
                                if d.contract.is_some()
                                    && other.offset != key
                                    && matches!(
                                        self.ir.records.fields[&other.offset],
                                        Type::Num(..)
                                    )
                                {
                                    self.spend(1)?;
                                    let range = match old {
                                        Some(Component::Scalar(Some(w))) => {
                                            self.collections.restrict(w).map(|w| w.range)
                                        }
                                        _ => None,
                                    };
                                    self.coverage
                                        .preserved_fields
                                        .entry((id, key, other.offset))
                                        .and_modify(|r| *r = r.zip(range).map(|(a, b)| a.join(b)))
                                        .or_insert(range);
                                }
                            }
                            self.collections.replace(next, parent, key, current);
                            self.collections.fields.insert((next, key), current);
                            self.predicate(d, next, Some(locals))?;
                            self.collections.checked.insert(next);
                        } else {
                            let i = coordinate?;
                            self.collections.replace(next, parent, 0, current);
                            match current {
                                Component::Root(child) => {
                                    self.collections
                                        .replacements
                                        .insert(next, (parent, i, child));
                                }
                                Component::Scalar(w) => {
                                    self.collections.nodes.insert(
                                        next,
                                        Node::Store {
                                            before: parent,
                                            write: Box::new((i, w)),
                                        },
                                    );
                                }
                            }
                        }
                        current = Component::Root(next);
                    }
                }
                Some(current)
            }
        }
    }

    // An unresolved child is an opaque value of the exact declared shape,
    // never a reference to an arbitrary sibling or the pre-update value.
    fn child(&mut self, mut owner: usize, index: Word, locals: &Locals) -> Option<usize> {
        loop {
            self.spend(1)?;
            if let Some(&(before, written, child)) = self.collections.replacements.get(&owner) {
                match equal(index, written, locals, None) {
                    Some(true) => return Some(child),
                    Some(false) => {
                        owner = before;
                        continue;
                    }
                    None => break,
                }
            }
            if let (Some(items), Some(k)) = (
                self.collections.children.get(&owner),
                index.range.singleton(),
            ) {
                return items.get(usize::try_from(k).ok()?).copied();
            }
            break;
        }
        let Some(k) = position(index) else {
            return self.collections.project(owner, 0, false);
        };
        if let Some(&id) = self.collections.indexed.get(&(owner, k)) {
            return Some(id);
        }
        let id = self.collections.project(owner, 0, false)?;
        self.collections.indexed.insert((owner, k), id);
        Some(id)
    }

    fn path(
        &mut self,
        r: &Selection<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) -> Option<Vec<(usize, Word)>> {
        let mut ty = r.owner.declaration.ty;
        let mut owner = *self.collections.roots.get(&r.owner.version)?;
        let mut path = vec![];
        for e in r.indices() {
            let Type::Array(shape) = ty else { return None };
            let index = self.index(e, c, locals, shape.count)?;
            path.push((owner, index));
            ty = shape.element.ty();
            if path.len() <= r.tail.len() {
                owner = self.child(owner, index, locals)?;
            }
        }
        Some(path)
    }

    fn captured(&mut self, value: &Term<'_>, c: &Contract<'_>, locals: &Locals) -> Option<usize> {
        let id = value.site.offset;
        match &value.kind {
            TermKind::Record(op) => {
                self.record(value, op, c, locals);
                return self.collections.roots.get(&id).copied();
            }
            TermKind::Array(items) => self.construct(id, value.ty, items, c, locals),
            TermKind::Read(x) => return self.collections.roots.get(&x.version).copied(),
            TermKind::Select(r) => {
                let (parent, index) = self.path(r, c, locals)?.pop()?;
                return self.child(parent, index, locals);
            }
            TermKind::Call { .. } => {
                self.term(value, c, locals);
            }
            _ => return None,
        }
        Some(id)
    }

    pub(super) fn return_collection(
        &mut self,
        value: &Term<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) {
        let root = self.captured(value, c, locals);
        let facts = &mut self.collections;
        facts.returned.extend(
            root.and_then(|id| facts.leaves.get(&id)).map(AsRef::as_ref),
            None,
            &mut facts.remaining,
        );
    }

    pub(super) fn collection(
        &mut self,
        id: usize,
        ty: Type<'_>,
        value: &Term<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) {
        let (Type::Array(_) | Type::Record(_)) = ty else {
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
            TermKind::Record(_) | TermKind::Select(_) | TermKind::Call { .. } => {
                if let Some(captured) = self.captured(value, c, locals) {
                    root = captured
                } else {
                    self.note(c, value.site, "array capture", false)
                }
            }
            TermKind::Update(w) => {
                let Some(mut path) = self.path(&w.position, c, locals) else {
                    self.note(c, value.site, "write path", false);
                    return;
                };
                let Some(ty) = w.position.selected() else {
                    self.note(c, value.site, "write element", false);
                    return;
                };
                let mut child = if matches!(ty, Type::Array(_) | Type::Record(_)) {
                    self.captured(&w.value, c, locals)
                } else {
                    let replacement = self
                        .term(&w.value, c, locals)
                        .map(|w| w.with_origin(Origin::Element(id)));
                    let valid = self.contract(c, w.start, "array replacement", ty, replacement);
                    let Some((before, index)) = path.pop() else {
                        self.note(c, value.site, "missing update coordinate", false);
                        return;
                    };
                    let leaf = if path.is_empty() {
                        id
                    } else {
                        let Some(root) = self.collections.fresh_root() else {
                            self.note(c, value.site, "nested update capacity", false);
                            return;
                        };
                        root
                    };
                    if valid {
                        self.collections
                            .replace(leaf, before, 0, Component::Scalar(replacement));
                    }
                    self.collections.nodes.insert(
                        leaf,
                        Node::Store {
                            before,
                            write: Box::new((index, replacement)),
                        },
                    );
                    Some(leaf)
                };
                while let Some((before, index)) = path.pop() {
                    let Some(inner) = child else {
                        self.note(c, value.site, "nested write", false);
                        return;
                    };
                    let next = if path.is_empty() {
                        id
                    } else {
                        let Some(root) = self.collections.fresh_root() else {
                            self.note(c, value.site, "nested update capacity", false);
                            return;
                        };
                        root
                    };
                    self.collections
                        .replace(next, before, 0, Component::Root(inner));
                    self.collections
                        .replacements
                        .insert(next, (before, index, inner));
                    child = Some(next);
                }
            }
            _ => self.exhausted = true,
        }
        self.collections.roots.insert(id, root);
    }

    fn index(
        &mut self,
        e: &Term<'_>,
        c: &Contract<'_>,
        locals: &Locals,
        count: u128,
    ) -> Option<Word> {
        let index = self.term(e, c, locals);
        let valid = index.is_some_and(|w| {
            w.range.0 >= 0 && u128::try_from(w.range.1).is_ok_and(|hi| hi < count)
        });
        self.note(c, e.site, "array index", valid);
        if !valid {
            self.coverage
                .unproved_index
                .get_or_insert((e.site.offset, e.site.width));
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
        if matches!(shape.element.ty(), Type::Array(_) | Type::Record(_)) {
            let mut leaves = Leaves::default();
            let mut children = vec![];
            for (site, item) in items {
                let root = self.captured(item, c, locals);
                self.note(c, *site, "nested initializer", root.is_some());
                if let Some(root) = root {
                    self.collections.include(&mut leaves, root, Some(0));
                    children.push(root)
                } else {
                    leaves.unknown = true;
                }
            }
            self.collections.leaves.insert(owner, leaves.into());
            self.collections.children.insert(owner, children);
            return;
        }
        let mut values = Vec::new();
        let mut hull: Option<Range> = None;
        let mut leaves = Leaves::default();
        for (start, item) in items {
            let word = self
                .term(item, c, locals)
                .map(|w| w.with_origin(Origin::Element(start.offset)));
            if matches!(shape.element.ty(), Type::Bool) {
                self.note(c, *start, "Boolean array element", true);
            }
            leaves.unknown |= !self.contract(c, *start, "array element", shape.element.ty(), word);
            if let Some(w) = word {
                hull = Some(hull.map_or(w.range, |r| r.join(w.range)))
            }
            values.push(word);
        }
        if let Some(range) = hull {
            self.spend(1);
            leaves.add(vec![0], range);
        }
        self.collections.leaves.insert(owner, leaves.into());
        self.collections.literals.insert(owner, (values, hull));
    }

    pub(super) fn select(
        &mut self,
        site: Token<'_>,
        r: &Selection<'_>,
        c: &Contract<'_>,
        locals: &Locals,
    ) -> Option<Word> {
        let (owner, index) = self.path(r, c, locals)?.pop()?;
        let selected = r.selected()?;
        if r.length.is_some() {
            let Type::Array(shape) = selected else {
                return None;
            };
            return Some(Word::literal(
                NumFamily::Natural,
                i128::try_from(shape.count).ok()?,
            ));
        }
        self.read_element(site, selected, owner, index, c, locals)
    }

    fn read_element(
        &mut self,
        site: Token<'_>,
        selected: Type<'_>,
        owner: usize,
        index: Word,
        c: &Contract<'_>,
        locals: &Locals,
    ) -> Option<Word> {
        let Type::Num(f, d) = selected else {
            return None;
        };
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
                    ref region,
                    header,
                }) => {
                    let positions = region.positions;
                    // At the header only positions strictly behind the next
                    // write have been visited. Unknown order needs both roots.
                    let processed = match header {
                        None => {
                            let stop = refined_position(region.stop, locals);
                            let delta = i.offset.zip(stop.offset).and_then(|(a, b)| {
                                (a.origin == b.origin)
                                    .then(|| i128::from(a.delta) - i128::from(b.delta))
                            });
                            let lo = i.range.0.checked_sub(stop.range.1);
                            let hi = i.range.1.checked_sub(stop.range.0);
                            match (delta.or(lo), delta.or(hi)) {
                                (Some(a), Some(b))
                                    if region.forward && b < region.offset
                                        || !region.forward && a > region.offset =>
                                {
                                    Some(true)
                                }
                                (Some(a), Some(b))
                                    if region.forward && a >= region.offset
                                        || !region.forward && b <= region.offset =>
                                {
                                    Some(false)
                                }
                                _ => None,
                            }
                        }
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
                        } else if let Some(range) = self
                            .collections
                            .leaves
                            .get(&id)
                            .and_then(|s| s.range(0, false))
                        {
                            Word::ranged(f, range)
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
    if matches!(offset.origin, Some(Origin::Field(..))) {
        return Some(Guard::Field(offset, word.range, op, k));
    }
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
pub(super) fn refine_aliases(locals: &mut Locals, base: Word) {
    let range = base.range;
    let Some(Offset {
        origin: Some(origin),
        delta,
    }) = base.offset
    else {
        return;
    };
    for word in locals.values_mut() {
        let Some(alias) = word.offset.filter(|a| a.origin == Some(origin)) else {
            continue;
        };
        let shift = i128::from(alias.delta) - i128::from(delta);
        word.excluded.extend_shifted(base.excluded, shift);
        if let (Some(lo), Some(hi)) = (range.0.checked_add(shift), range.1.checked_add(shift)) {
            let intersection = Range(word.range.0.max(lo), word.range.1.min(hi));
            if intersection.0 <= intersection.1 {
                word.range = intersection;
            }
        }
    }
}
