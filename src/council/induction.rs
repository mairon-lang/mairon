//! Proof rules for finite paths through an iteration. The transition producer
//! supplies symbolic expressions. Every arm must independently imply the
//! proposed recurrence. No instruction is erased from the semantic subject.
use super::interval::{LoopDomain, Progress, Range};
use crate::check::native::{Arithmetic, Block, Carry, Comparison, Exit, Expr, NumFamily};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Linear {
    coefficients: BTreeMap<usize, i128>,
    constant: i128,
}
impl Linear {
    pub fn evaluate(&self, mut read: impl FnMut(usize) -> Option<i128>) -> Option<i128> {
        let mut result = self.constant;
        for (&id, &c) in &self.coefficients {
            result = result.checked_add(read(id)?.checked_mul(c)?)?;
        }
        Some(result)
    }
    fn variable(id: usize) -> Self {
        Self {
            coefficients: [(id, 1)].into(),
            constant: 0,
        }
    }
    fn scaled(mut self, by: i128) -> Option<Self> {
        self.constant = self.constant.checked_mul(by)?;
        for v in self.coefficients.values_mut() {
            *v = v.checked_mul(by)?;
        }
        self.coefficients.retain(|_, v| *v != 0);
        Some(self)
    }
    fn plus(mut self, rhs: Self) -> Option<Self> {
        self.constant = self.constant.checked_add(rhs.constant)?;
        for (k, v) in rhs.coefficients {
            let w = self.coefficients.entry(k).or_default();
            *w = w.checked_add(v)?;
            if *w == 0 {
                self.coefficients.remove(&k);
            }
        }
        (self.coefficients.len() <= 128).then_some(self)
    }
    fn subtract(self, rhs: Self) -> Option<Self> {
        self.plus(rhs.scaled(-1)?)
    }
}

type Env = HashMap<usize, Linear>;
fn read(env: &Env, id: usize) -> Linear {
    env.get(&id)
        .cloned()
        .unwrap_or_else(|| Linear::variable(id))
}
pub(crate) type Callee = (Vec<usize>, Expr);
type Resolver<'a> = dyn Fn(usize) -> Option<Callee> + 'a;

fn compose(
    e: &Expr,
    env: &Env,
    resolve: &Resolver,
    budget: &mut usize,
    depth: usize,
) -> Option<Linear> {
    *budget = budget.checked_sub(1)?;
    if depth > 96 {
        return None;
    }
    let child = |x, budget: &mut usize| compose(x, env, resolve, budget, depth + 1);
    match e {
        Expr::Constant(n) => Some(Linear {
            constant: *n,
            ..Default::default()
        }),
        Expr::Local(id) => Some(read(env, *id)),
        Expr::Negate(x) => child(x, budget)?.scaled(-1),
        Expr::Binary(op, x, y) => {
            let a = child(x, budget)?;
            let b = child(y, budget)?;
            match op {
                Arithmetic::Add => a.plus(b),
                Arithmetic::Subtract => a.subtract(b),
                Arithmetic::Multiply if a.coefficients.is_empty() => b.scaled(a.constant),
                Arithmetic::Multiply if b.coefficients.is_empty() => a.scaled(b.constant),
                _ => None,
            }
        }
        Expr::Call(id, _, args) => {
            let (params, term) = resolve(*id)?;
            if params.len() != args.len() {
                return None;
            }
            let mut frame = Env::new();
            for (p, arg) in params.into_iter().zip(args) {
                frame.insert(p, child(arg, budget)?);
            }
            compose(&term, &frame, resolve, budget, depth + 1)
        }
        _ => None,
    }
}

/// Evaluate a linear form on checked equations x = x0 + k_site * delta.
/// Each distinct header index must cancel independently. This refines only
/// the result of an already checked expression, never its intermediates.
pub(super) fn conserved(
    expr: &Expr,
    equation: impl Fn(usize) -> Option<(usize, Range, i128)>,
) -> Option<Range> {
    let form = compose(expr, &Env::new(), &|_| None, &mut 16384, 0)?;
    let mut slopes = BTreeMap::<usize, i128>::new();
    let mut range = Range::literal(form.constant);
    for (id, c) in form.coefficients {
        let (site, initial, delta) = equation(id)?;
        let slope = slopes.entry(site).or_default();
        *slope = slope.checked_add(c.checked_mul(delta)?)?;
        let a = c.checked_mul(initial.0)?;
        let b = c.checked_mul(initial.1)?;
        range.0 = range.0.checked_add(a.min(b))?;
        range.1 = range.1.checked_add(a.max(b))?;
    }
    slopes.values().all(|&s| s == 0).then_some(range)
}

#[derive(Clone)]
enum Flow {
    Resume,
    Transfer(bool, Vec<(usize, usize)>),
    Return(Linear),
}
#[derive(Clone)]
struct Path {
    flow: Flow,
    env: Env,
    region: Range,
}
const UNIVERSE: Range = Range(i64::MIN as i128, u64::MAX as i128);

/// Partition the mathematical driver domain, including the two disjoint
/// intervals of a disequality. Keeping overlaps would double count a term.
fn split(range: Range, op: Comparison, n: i128) -> Vec<(bool, Range)> {
    let mut result = Vec::new();
    for (taken, cmp) in [(true, op), (false, op.negated())] {
        let mut add = |c| {
            if let Some(r) = range.branch(c, n, true) {
                result.push((taken, r))
            }
        };
        if cmp == Comparison::Unequal {
            add(Comparison::Less);
            add(Comparison::Greater);
        } else {
            add(cmp);
        }
    }
    result
}

fn paths(
    block: &Block,
    mut path: Path,
    driver: usize,
    resolve: &Resolver,
    budget: &mut usize,
) -> Option<Vec<Path>> {
    *budget = budget.checked_sub(1)?;
    for (id, e) in &block.bindings {
        let value =
            compose(e, &path.env, resolve, budget, 0).unwrap_or_else(|| Linear::variable(*id));
        path.env.insert(*id, value);
    }
    match &block.exit {
        Exit::Resume => Some(vec![path]),
        Exit::Return(value) => {
            path.flow = Flow::Return(compose(value, &path.env, resolve, budget, 0)?);
            Some(vec![path])
        }
        Exit::Transfer { leaves, versions } => {
            path.flow = Flow::Transfer(*leaves, versions.clone());
            Some(vec![path])
        }
        Exit::Loop {
            site: _,
            changes: _,
            condition,
            body,
            carried,
            next,
        } => {
            // Compose the verified inner exit as another assignment vector.
            // Fixed crossings suffice even when the carried inputs are symbolic.
            let proof = Proof::derive(condition, body, carried, resolve, budget)?;
            let initial = read(&path.env, proof.driver);
            let limit = compose(proof.limit, &path.env, resolve, budget, 0)?;
            if !initial.coefficients.is_empty() || !limit.coefficients.is_empty() {
                return None;
            }
            let (k, returned) = proof.finish(initial.constant, limit.constant)?;
            if let Some(value) = returned {
                let mut result = Linear {
                    constant: value.constant,
                    ..Default::default()
                };
                for (id, c) in value.coefficients {
                    result = result.plus(read(&path.env, id).scaled(c)?)?;
                }
                path.flow = Flow::Return(result);
                return Some(vec![path]);
            }
            for change in proof.updates {
                let mut value = read(&path.env, change.edge.input);
                value.constant = value.constant.checked_add(change.displacement(
                    initial.constant,
                    proof.step,
                    k,
                )?)?;
                path.env.insert(change.edge.output, value);
            }
            paths(next, path, driver, resolve, budget)
        }
        Exit::Join {
            branch,
            joins,
            next,
        } => {
            let (id, op, n) = branch.narrow()?;
            let shift = read(&path.env, id).subtract(Linear::variable(driver))?;
            if !shift.coefficients.is_empty() {
                return None;
            }
            let threshold = n.checked_sub(shift.constant)?;
            if threshold == i128::MIN || threshold == i128::MAX {
                return None;
            }
            let mut results = Vec::new();
            for (taken, region) in split(path.region, op, threshold) {
                *budget = budget.checked_sub(path.env.len())?;
                let index = usize::from(!taken);
                let arm = branch.arms()?[index];
                for mut edge in paths(
                    arm,
                    Path {
                        region,
                        flow: Flow::Resume,
                        env: path.env.clone(),
                    },
                    driver,
                    resolve,
                    budget,
                )? {
                    if !matches!(edge.flow, Flow::Resume) {
                        if results.len() >= 128 {
                            return None;
                        }
                        results.push(edge);
                        continue;
                    }
                    for j in joins {
                        let value = read(&edge.env, j.incoming[index]?);
                        edge.env.insert(j.version, value);
                    }
                    results.extend(paths(next, edge, driver, resolve, budget)?);
                    if results.len() > 128 {
                        return None;
                    }
                }
            }
            Some(results)
        }
        _ => None,
    }
}

pub(crate) struct Piece {
    pub region: Range,
    pub slope: i128,
    pub offset: i128,
}
pub(crate) struct Update {
    pub edge: Carry,
    pub pieces: Vec<Piece>,
}
pub(crate) struct Proof<'a> {
    pub driver: usize,
    pub limit: &'a Expr,
    pub op: Comparison,
    pub step: i128,
    pub updates: Vec<Update>,
    breaks: Vec<Range>,
    returns: Vec<(Range, Linear)>,
}
impl<'a> Proof<'a> {
    pub fn establish(
        guard: &'a Expr,
        body: &Block,
        carried: &[Carry],
        resolve: &Resolver,
    ) -> Option<Self> {
        Self::derive(guard, body, carried, resolve, &mut 16384)
    }
    fn derive(
        guard: &'a Expr,
        body: &Block,
        carried: &[Carry],
        resolve: &Resolver,
        budget: &mut usize,
    ) -> Option<Self> {
        let Expr::Compare(op, l, r) = guard else {
            return None;
        };
        let changes = |e: &Expr| {
            if let Expr::Local(id) = e {
                carried.iter().any(|u| u.input == *id).then_some(*id)
            } else {
                None
            }
        };
        let (driver, op, limit) = match (changes(l), changes(r)) {
            (Some(id), None) => (id, *op, &**r),
            (None, Some(id)) => (id, op.swapped(), &**l),
            _ => return None,
        };
        if !matches!(limit, Expr::Local(_) | Expr::Constant(_)) {
            return None;
        }
        let edges = paths(
            body,
            Path {
                env: Env::new(),
                flow: Flow::Resume,
                region: UNIVERSE,
            },
            driver,
            resolve,
            budget,
        )?;
        if edges.is_empty() || edges.len().checked_mul(carried.len())? > 16384 {
            return None;
        }
        let mut breaks = Vec::new();
        let mut returns = Vec::new();
        for path in &edges {
            match &path.flow {
                Flow::Transfer(true, _) => breaks.push(path.region),
                Flow::Return(value) => returns.push((path.region, value.clone())),
                _ => (),
            }
        }
        let mut updates = Vec::new();
        let mut step = None;
        for &edge in carried {
            let mut pieces = Vec::new();
            for path in &edges {
                let (version, leave) = match &path.flow {
                    Flow::Resume => (edge.output, false),
                    Flow::Transfer(leaves, versions) => {
                        let i = versions.binary_search_by_key(&edge.binding, |x| x.0).ok()?;
                        (versions[i].1, *leaves)
                    }
                    Flow::Return(_) => continue,
                };
                let mut diff = read(&path.env, version).subtract(Linear::variable(edge.input))?;
                let slope = diff.coefficients.remove(&driver).unwrap_or(0);
                if !diff.coefficients.is_empty() {
                    return None;
                }
                if edge.input == driver && !(leave && diff.constant == 0 && slope == 0) {
                    if slope != 0 || step.is_some_and(|s| s != diff.constant) {
                        return None;
                    }
                    step = Some(diff.constant);
                }
                pieces.push(Piece {
                    region: path.region,
                    slope,
                    offset: diff.constant,
                });
            }
            updates.push(Update { edge, pieces });
        }
        let step = step?;
        if !matches!(
            (op, step),
            (Comparison::Less, 1..) | (Comparison::Greater, ..=-1)
        ) {
            return None;
        }
        Some(Self {
            driver,
            op,
            limit,
            step,
            updates,
            breaks,
            returns,
        })
    }

    /// Find the first reachable exit edge algebraically. Returns use the
    /// incoming state at k, whereas breaks include their partial final step.
    pub fn finish(&self, start: i128, limit: i128) -> Option<(i128, Option<Linear>)> {
        let count = super::interval::crossings(start, self.op, limit, self.step)?;
        let hit = |r: Range| -> Option<Option<i128>> {
            let k = if self.step > 0 {
                super::interval::crossings(start, Comparison::Less, r.0, self.step)?
            } else {
                super::interval::crossings(start, Comparison::Greater, r.1, self.step)?
            };
            if k >= count {
                return Some(None);
            }
            let x = start.checked_add(k.checked_mul(self.step)?)?;
            Some((r.0 <= x && x <= r.1).then_some(k))
        };
        let mut first = count;
        let mut result = None;
        for r in &self.breaks {
            if let Some(k) = hit(*r)? {
                first = first.min(k + 1);
            }
        }
        for (r, value) in &self.returns {
            if let Some(k) = hit(*r)? {
                if k < first {
                    first = k;
                    result = Some(value.clone());
                }
            }
        }
        if let Some(value) = &mut result {
            for change in &self.updates {
                if let Some(&coefficient) = value.coefficients.get(&change.edge.input) {
                    let delta = change.displacement(start, self.step, first)?;
                    value.constant = value
                        .constant
                        .checked_add(coefficient.checked_mul(delta)?)?;
                }
            }
        }
        Some((first, result))
    }

    pub fn active(
        &self,
        initial: Range,
        limit: Range,
        family: NumFamily,
    ) -> Option<(Range, Range, Progress)> {
        let progress = Progress::verify(initial, self.op, limit, self.step)?;
        let (header, _) = progress.bounds(initial, self.step, true, family)?;
        crate::check::native::compare_strategy(header.bounds(), limit.bounds())?;
        let mut active = match self.op {
            Comparison::Less => header.branch(self.op, limit.1, true),
            Comparison::Greater => header.branch(self.op, limit.0, true),
            _ => None,
        }
        .unwrap_or(initial);
        if progress.steps.1 > 0 {
            if self.step > 0 {
                active.1 = active.1.min(progress.driver.1.checked_sub(self.step)?);
            } else {
                active.0 = active.0.max(progress.driver.0.checked_sub(self.step)?);
            }
        }
        Some((header, active, progress))
    }

    pub fn domains(
        &self,
        initial: Range,
        limit: Range,
        changes: &[crate::check::native::Bounds],
        mut lookup: impl FnMut(usize) -> Option<(Range, NumFamily)>,
    ) -> Option<Vec<(Carry, LoopDomain)>> {
        let (header, active, progress) = self.active(initial, limit, lookup(self.driver)?.1)?;
        if changes.len() != self.updates.len() {
            return None;
        }
        let mut result = Vec::new();
        for (change, &claim) in self.updates.iter().zip(changes) {
            let (x, family) = lookup(change.edge.input)?;
            let d = Range::from_bounds(claim);
            if d.0 > d.1 {
                return None;
            }
            // A linear inequality on a closed interval holds iff it holds at
            // both endpoints. We accept any sufficient enclosure.
            for p in &change.pieces {
                let lo = active.0.max(p.region.0);
                let hi = active.1.min(p.region.1);
                if lo > hi {
                    continue;
                }
                for x in [lo, hi] {
                    let v = p.slope.checked_mul(x)?.checked_add(p.offset)?;
                    if v < d.0 || v > d.1 {
                        return None;
                    }
                }
            }
            let envelope = |steps: Range| -> Option<Range> {
                let mut bounds = None;
                for k in [steps.0, steps.1] {
                    let r = Range(
                        x.0.checked_add(k.checked_mul(d.0)?)?,
                        x.1.checked_add(k.checked_mul(d.1)?)?,
                    );
                    bounds = Some(bounds.map_or(r, |prior: Range| prior.join(r)));
                }
                bounds
            };
            let (head, iteration, exit) = if change.edge.input == self.driver {
                (header, active, progress.driver)
            } else {
                let exit = envelope(progress.steps)?;
                (
                    x.join(exit),
                    envelope(Range(0, (progress.steps.1 - 1).max(0)))?,
                    exit,
                )
            };
            if !head.fits_native() || (family == NumFamily::Natural && head.0 < 0) {
                return None;
            }
            result.push((
                change.edge,
                LoopDomain {
                    change: claim,
                    header: head.bounds(),
                    iteration: iteration.bounds(),
                    exit: if !self.breaks.is_empty() { head } else { exit }.bounds(),
                },
            ));
        }
        Some(result)
    }
}

impl Update {
    /// Integrate each disjoint affine segment over the exact iteration range.
    /// Binary search locates cut points in logarithmic time, never running the body.
    pub fn displacement(&self, start: i128, step: i128, count: i128) -> Option<i128> {
        let cut = |threshold: i128| -> Option<i128> {
            let (mut lo, mut hi) = (0i128, count);
            while lo < hi {
                let m = lo + (hi - lo) / 2;
                let x = start.checked_add(step.checked_mul(m)?)?;
                if (step > 0 && x < threshold) || (step < 0 && x >= threshold) {
                    lo = m + 1;
                } else {
                    hi = m;
                }
            }
            Some(lo)
        };
        let mut total = 0i128;
        for p in &self.pieces {
            let a = cut(p.region.0)?;
            let b = cut(p.region.1 + 1)?;
            let n = (b - a).abs();
            if n == 0 {
                continue;
            }
            let value = |k: i128| {
                start
                    .checked_add(step.checked_mul(k)?)?
                    .checked_mul(p.slope)?
                    .checked_add(p.offset)
            };
            let first = value(a.min(b))?;
            let last = value(a.max(b) - 1)?;
            let pair = first.checked_add(last)?;
            let sum = if n % 2 == 0 {
                (n / 2).checked_mul(pair)?
            } else {
                n.checked_mul(pair / 2)?
            };
            total = total.checked_add(sum)?;
        }
        Some(total)
    }
}
