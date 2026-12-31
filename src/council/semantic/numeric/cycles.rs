//! Source-level transfer over resolved versions. Keep a single input
//! coordinate plus an interval displacement; joins must agree on the base.
use super::*;
use crate::check::native::Carry;
use crate::council::induction::Proof;
use crate::council::interval::{LoopDomain, Progress};

#[derive(Default)]
pub(crate) struct Cycle {
    pub edges: Vec<Carry>,
    pub empty: bool,
    pub guaranteed_entry: bool,
    pub arrays: HashMap<usize, Roots>,
    pub early: bool,
    pub breaks: bool,
}

pub(crate) struct Roots {
    before: usize,
    pub head: usize,
    pub exit: usize,
    pub region: Option<Region>,
}

#[derive(Clone, Copy)]
pub(crate) struct Region {
    pub forward: bool,
    pub positions: Range,
    pub values: Range,
    pub driver: usize,
    pub offset: i128,
}

#[derive(Clone, Copy)]
struct Shift(Option<usize>, Range);

#[derive(Eq, PartialEq, Hash)]
enum Coordinate {
    Field(usize),
    Local(usize),
    Constant(i128),
}

// Evaluate an invariant expression over arbitrary values of its nominal
// inputs. Share a root only for the same resolved owner and coordinates.
fn image(
    e: &Term<'_>,
    replay: &mut Replay<'_, '_>,
    changing: &HashSet<usize>,
    roots: &mut HashMap<(usize, Vec<Coordinate>), usize>,
) -> Option<Word> {
    use crate::check::typed::records::{Operation, Step};
    replay.spend(1)?;
    match &e.kind {
        TermKind::Literal(n) => {
            let Type::Num(f, _) = e.ty else { return None };
            Some(Word::literal(f, *n))
        }
        TermKind::Arithmetic(op, l, r) => {
            let x = image(l, replay, changing, roots)?;
            let y = image(r, replay, changing, roots)?;
            replay.arithmetic(*op, x, y, None)
        }
        TermKind::Record(op) => {
            let Operation::Path {
                owner,
                steps,
                value: None,
            } = op.as_ref()
            else {
                return None;
            };
            let (Step::Field(_, key), prefix) = steps.split_last()? else {
                return None;
            };
            replay.spend(steps.len())?;
            let mut ty = owner.declaration.ty;
            let mut path = vec![];
            for step in prefix {
                match (ty, step) {
                    (Type::Array(shape), Step::Index(_, i, _)) => {
                        path.push(match &i.kind {
                            TermKind::Read(x) => Coordinate::Local(x.version),
                            TermKind::Literal(n) => Coordinate::Constant(*n),
                            _ => return None,
                        });
                        ty = shape.element.ty();
                    }
                    (Type::Record(_), Step::Field(_, k)) => {
                        path.push(Coordinate::Field(k.offset));
                        ty = replay.ir.records.fields[&k.offset];
                    }
                    _ => return None,
                }
            }
            let Type::Record(d) = ty else { return None };
            d.contract.as_ref()?;
            let root = match roots.entry((owner.version, path)) {
                std::collections::hash_map::Entry::Occupied(x) => *x.get(),
                std::collections::hash_map::Entry::Vacant(x) => {
                    // Only stable owners retain their entry bounds across iterations.
                    // Project the element hull, keeping each coordinate's identity.
                    let mut root = replay
                        .collections
                        .roots
                        .get(&owner.version)
                        .copied()
                        .filter(|_| !changing.contains(&owner.version));
                    for coordinate in &x.key().1 {
                        if let Some(parent) = root {
                            let key = match coordinate {
                                Coordinate::Field(k) => *k,
                                _ => 0,
                            };
                            root = Some(replay.collections.project(parent, key, false)?);
                        }
                    }
                    *x.insert(match root {
                        Some(id) => id,
                        None => replay.collections.fresh_root()?,
                    })
                }
            };
            replay.abstract_field(root, d, key.offset)
        }
        _ => None,
    }
}

impl Shift {
    fn merge(self, other: Self) -> Option<Self> {
        (self.0 == other.0).then(|| Self(self.0, self.1.join(other.1)))
    }
}

#[derive(Default)]
struct Transition {
    changing: HashSet<usize>,
    thresholds: HashMap<usize, i128>,
    values: HashMap<usize, Shift>,
    sides: Vec<(bool, HashMap<usize, usize>)>,
    returns: bool,
    // A unique unconditional store may describe a swept interval.
    stores: HashMap<usize, Option<(Shift, Range)>>,
}

impl Transition {
    fn expr(&self, e: &Term<'_>, replay: &mut Replay<'_, '_>, locals: &Locals) -> Option<Shift> {
        replay.spend(1)?;
        let constant = |n| Some(Shift(None, Range::literal(n)));
        match &e.kind {
            TermKind::Literal(n) => constant(*n),
            TermKind::Length(a, _) => {
                let Type::Array(s) = a.declaration.ty else {
                    return None;
                };
                constant(i128::try_from(s.count).ok()?)
            }
            TermKind::Read(x) => self
                .values
                .get(&x.version)
                .copied()
                .or_else(|| Some(Shift(None, locals.get(&x.version)?.range))),
            TermKind::Select(s)
                if !self.changing.contains(&s.owner.version)
                    && replay.collections.literal_range(s.owner.version).is_some() =>
            {
                Some(Shift(
                    None,
                    replay.collections.literal_range(s.owner.version)?,
                ))
            }
            TermKind::Record(_) | TermKind::Select(_) | TermKind::Call { .. } => {
                let Type::Num(_, Some(r)) = e.ty else {
                    return None;
                };
                Some(Shift(None, replay.domains.get(&r.name.offset)?.range))
            }
            TermKind::Arithmetic(op, a, b) => {
                if replay.ir.array_source {
                    let mut roots = HashMap::new();
                    if let Some(word) = image(e, replay, &self.changing, &mut roots) {
                        if !roots.is_empty() {
                            return Some(Shift(None, word.range));
                        }
                    }
                }
                let Shift(x, a) = self.expr(a, replay, locals)?;
                let Shift(y, b) = self.expr(b, replay, locals)?;
                match op {
                    Arithmetic::Add if x.is_none() || y.is_none() => Some(Shift(
                        x.or(y),
                        Range(a.0.checked_add(b.0)?, a.1.checked_add(b.1)?),
                    )),
                    Arithmetic::Subtract if y.is_none() => Some(Shift(
                        x,
                        Range(a.0.checked_sub(b.1)?, a.1.checked_sub(b.0)?),
                    )),
                    _ if x.is_none() && y.is_none() => {
                        let Type::Num(f, _) = e.ty else { return None };
                        Some(Shift(None, a.arithmetic(*op, b, f)?))
                    }
                    _ => None,
                }
            }
            TermKind::Negate(a) => {
                let Shift(None, r) = self.expr(a, replay, locals)? else {
                    return None;
                };
                Some(Shift(None, Range(r.1.checked_neg()?, r.0.checked_neg()?)))
            }
            _ => None,
        }
    }

    fn visit(
        &mut self,
        b: &Body<'_>,
        replay: &mut Replay<'_, '_>,
        locals: &Locals,
        outer: bool,
    ) -> Option<()> {
        replay.spend(b.statements.len().checked_add(1)?)?;
        for stmt in &b.statements {
            let (id, e) = match stmt {
                Instruction::Bind(d, e) => (d.name.offset, e),
                Instruction::Set(x, e) => {
                    if matches!(x.declaration.ty, Type::Array(_)) {
                        let store = match &e.kind {
                            TermKind::Update(w) if outer && w.position.tail.is_empty() => {
                                self.expr(&w.position.index, replay, locals).zip(
                                    self.expr(&w.value, replay, locals)
                                        .and_then(|Shift(base, r)| base.is_none().then_some(r)),
                                )
                            }
                            _ => None,
                        };
                        self.stores
                            .entry(x.declaration.name.offset)
                            .and_modify(|s| *s = None)
                            .or_insert(store);
                    }
                    (x.site.offset, e)
                }
                Instruction::Branch { branch, joins, .. } => {
                    if let End::When { condition, .. } = branch.as_ref() {
                        if let TermKind::Compare(op, l, r) = &condition.kind {
                            if let (Some(Shift(Some(id), d)), Some(Shift(None, k))) =
                                (self.expr(l, replay, locals), self.expr(r, replay, locals))
                            {
                                let adjust = i128::from(
                                    d.singleton() == Some(1)
                                        && matches!(
                                            op,
                                            Comparison::Less
                                                | Comparison::GreaterEqual
                                                | Comparison::Equal
                                        ),
                                );
                                if let Some(limit) =
                                    k.singleton().filter(|_| d.singleton().is_some())
                                {
                                    self.thresholds.insert(id, limit.checked_sub(adjust)?);
                                }
                            }
                        }
                    }
                    for arm in branch.arms()? {
                        self.visit(arm, replay, locals, false)?;
                    }
                    replay.spend(joins.len())?;
                    for j in joins {
                        let mut incoming = j
                            .incoming
                            .iter()
                            .flatten()
                            .map(|id| self.values.get(id).copied());
                        if let Some(Some(mut value)) = incoming.next() {
                            if let Some(other) = incoming.next() {
                                let Some(merged) = other.and_then(|v| value.merge(v)) else {
                                    continue;
                                };
                                value = merged;
                            }
                            self.values.insert(j.version, value);
                        }
                    }
                    continue;
                }
                Instruction::Loop { carried, .. } => {
                    // Nested effects are not translations of an outer scalar.
                    replay.spend(carried.len())?;
                    for u in carried {
                        self.stores.insert(u.binding, None);
                    }
                    self.returns = true;
                    continue;
                }
                Instruction::Close { .. } => return None,
            };
            if let Some(v) = self.expr(e, replay, locals) {
                self.values.insert(id, v);
            }
        }
        match &b.exit {
            End::Transfer {
                leaves, versions, ..
            } => {
                replay.spend(versions.len())?;
                self.sides
                    .push((*leaves, versions.iter().map(|(&x, &y)| (x, y)).collect()));
            }
            End::Return { .. } => self.returns = true,
            End::Fallthrough { .. } => (),
            _ => {
                for arm in b.exit.arms()? {
                    self.visit(arm, replay, locals, false)?;
                }
            }
        }
        Some(())
    }

    fn delta(&self, u: Carry, driver: bool) -> Option<Range> {
        let change = |id| {
            let Shift(base, d) = *self.values.get(&id)?;
            (base == Some(u.input)).then_some(d)
        };
        let mut result = change(u.output)?;
        for (leaves, versions) in &self.sides {
            let d = change(*versions.get(&u.binding)?)?;
            if driver && *leaves && d.singleton() == Some(0) {
                continue;
            }
            result = result.join(d);
        }
        Some(result)
    }
}

impl Replay<'_, '_> {
    pub(super) fn spend(&mut self, n: usize) -> Option<()> {
        let Some(left) = self.collections.remaining.checked_sub(n) else {
            self.exhausted = true;
            return None;
        };
        self.collections.remaining = left;
        Some(())
    }

    pub(super) fn cycle(
        &mut self,
        statement: &Instruction<'_>,
        c: &Contract<'_>,
        locals: &mut Locals,
        ret: &mut Option<Range>,
    ) -> Option<()> {
        let Instruction::Loop {
            site,
            condition,
            body,
            carried,
        } = statement
        else {
            return None;
        };
        let mut cycle = Cycle::default();
        let mut t = Transition::default();
        // Reserve the carried map, header and successor facts, and edge
        // validation before constructing any candidate for this visit.
        self.spend(carried.len().checked_mul(4)?.checked_add(1)?)?;
        cycle.edges.clone_from(carried);
        for u in carried {
            t.changing.insert(u.input);
            if locals.get(&u.input).is_some() {
                t.values
                    .insert(u.input, Shift(Some(u.input), Range::literal(0)));
            }
        }
        let mut frame = locals.clone();
        let mut sweep = None;
        let domains = match &condition.kind {
            TermKind::Bool(true) => {
                cycle.guaranteed_entry = true;
                t.visit(body, self, locals, true)?;
                if !t.sides.is_empty() {
                    return None;
                }
                cycle.early = true;
                let mut product = vec![];
                for &u in carried {
                    if let Some(w) = locals.get(&u.input) {
                        let hi = *t.thresholds.get(&u.input)?;
                        let r = w.range.join(Range(0, hi.max(0)));
                        if !r.fits_native() {
                            return None;
                        }
                        product.push((
                            u,
                            LoopDomain {
                                indexed: false,
                                partner: None,
                                change: Range::literal(0).bounds(),
                                header: r.bounds(),
                                iteration: r.bounds(),
                                exit: r.bounds(),
                            },
                        ));
                    }
                }
                product
            }
            TermKind::Compare(op, l, r) => {
                if ![l, r].iter().all(|e| {
                    matches!(
                        e.kind,
                        TermKind::Read(_) | TermKind::Length(..) | TermKind::Literal(_)
                    )
                }) {
                    return None;
                }
                let Shift(x, a) = t.expr(l, self, locals)?;
                let Shift(y, b) = t.expr(r, self, locals)?;
                let (driver, op, limit) = match (x, y) {
                    (Some(id), None) if a.singleton() == Some(0) => (id, *op, b),
                    (None, Some(id)) if b.singleton() == Some(0) => (id, op.swapped(), a),
                    _ => return None,
                };
                let initial = locals.get(&driver)?.range;
                let end = limit.singleton()?;
                cycle.guaranteed_entry = initial.branch(op, end, false).is_none();
                if initial.branch(op, end, true).is_none() {
                    self.guard(condition, c, &mut frame);
                    for u in carried {
                        if let Some(&word) = locals.get(&u.input) {
                            locals.define(u.output, None, word);
                            super::join_bounds(
                                &mut self.coverage.version_bounds,
                                u.output,
                                word.range,
                            );
                        }
                        if let Some(&root) = self.collections.roots.get(&u.input) {
                            self.collections.roots.insert(u.output, root);
                        }
                    }
                    cycle.empty = true;
                    self.coverage.cycles.insert(site.offset, cycle);
                    return Some(());
                }
                t.visit(body, self, locals, true)?;
                self.spend(carried.len().checked_mul(t.sides.len().checked_add(1)?)?)?;
                let counter = *carried.iter().find(|u| u.input == driver)?;
                let step = t.delta(counter, true)?.singleton()?;
                let progress = Progress::verify(initial, op, limit, step)?;
                let mut changes = Vec::new();
                let mut bounded = None;
                for &u in carried {
                    if locals.get(&u.input).is_none() {
                        continue;
                    }
                    let d = if u.input == driver {
                        Range::literal(step)
                    } else if let Some(delta) = t.delta(u, false) {
                        delta
                    } else {
                        // Once progress is proved, substitute the active driver
                        // interval for affine increments of other coordinates.
                        if bounded.is_none() {
                            let mut image = Transition::default();
                            self.spend(carried.len().checked_mul(t.sides.len().checked_add(1)?)?)?;
                            let (header, _) = progress.bounds(
                                initial,
                                step,
                                true,
                                locals.get(&driver)?.family,
                            )?;
                            for v in carried {
                                image.changing.insert(v.input);
                                if v.input == driver {
                                    image
                                        .values
                                        .insert(driver, Shift(None, header.branch(op, end, true)?));
                                } else if locals.get(&v.input).is_some() {
                                    image
                                        .values
                                        .insert(v.input, Shift(Some(v.input), Range::literal(0)));
                                }
                            }
                            image.visit(body, self, locals, true)?;
                            bounded = Some(image);
                        }
                        bounded.as_ref()?.delta(u, false)?
                    };
                    changes.push((u, d));
                }
                let breaks = t.sides.iter().any(|s| s.0);
                cycle.breaks = breaks;
                cycle.early = t.returns;
                if t.sides.is_empty() && step.unsigned_abs() == 1 {
                    if let (Some(start), Some(stop)) =
                        (initial.singleton(), progress.driver.singleton())
                    {
                        sweep = Some((driver, counter.output, start, stop, step));
                    }
                }
                Proof::envelopes(driver, op, limit, step, changes, breaks, |id| {
                    locals.get(&id).map(|w| (w.range, w.family))
                })?
            }
            _ => return None,
        };
        for (u, d) in domains {
            let w = *locals.get(&u.input)?;
            self.coverage.loops.insert((site.offset, u.output), d);
            let current = Word::ranged(w.family, Range::from_bounds(d.iteration))
                .with_origin(Origin::Header(site.offset, u.output));
            frame.header(u.input, current, site.offset, w.range, d);
            locals.define(
                u.output,
                None,
                Word::ranged(w.family, Range::from_bounds(d.exit))
                    .with_origin(Origin::Header(site.offset, u.input)),
            );
            super::join_bounds(
                &mut self.coverage.version_bounds,
                u.input,
                Range::from_bounds(d.header),
            );
            super::join_bounds(
                &mut self.coverage.version_bounds,
                u.output,
                Range::from_bounds(d.exit),
            );
        }
        for u in carried {
            if let Some(&before) = self.collections.roots.get(&u.input) {
                let head = self.collections.fresh_root()?;
                let exit = self.collections.fresh_root()?;
                let region = sweep.and_then(|(driver, output, start, stop, step)| {
                    let (Shift(base, offset), value) = (*t.stores.get(&u.binding)?)?;
                    if base != Some(driver) {
                        return None;
                    }
                    let lo = start
                        .min(stop)
                        .checked_add(i128::from(step < 0))?
                        .checked_add(offset.singleton()?)?;
                    let hi = start
                        .max(stop)
                        .checked_sub(i128::from(step > 0))?
                        .checked_add(offset.singleton()?)?;
                    Some(Region {
                        forward: step > 0,
                        positions: Range(lo, hi),
                        values: value,
                        driver: output,
                        offset: offset.singleton()?,
                    })
                });
                cycle.arrays.insert(
                    u.binding,
                    Roots {
                        before,
                        head,
                        exit,
                        region,
                    },
                );
                self.collections.roots.insert(u.input, head);
                if let Some(r) = region {
                    self.collections.sweep(head, exit, before, site.offset, r);
                }
            }
        }
        self.enter_loop(condition, c, &mut frame);
        let continues = self.block(body, c, &mut frame, ret);
        for u in carried {
            if let Some(roots) = cycle.arrays.get(&u.binding) {
                self.collections.roots.insert(u.input, roots.before);
                self.collections.roots.insert(u.output, roots.exit);
            } else if continues && matches!(condition.kind, TermKind::Bool(true)) {
                if let Some(d) = self.coverage.loops.get(&(site.offset, u.output)) {
                    let actual = frame.get(&u.output)?.range;
                    if actual.0 < d.header.lo || actual.1 > d.header.hi {
                        return None;
                    }
                }
            }
        }
        self.coverage.cycles.insert(site.offset, cycle);
        Some(())
    }
}
