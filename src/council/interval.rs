//! Solver-free mathematical interval and finite-bound domain reasoning over `i128`.
use crate::check::native::{eval_arithmetic, Arithmetic, Bounds, Comparison, IntRep, NumFamily};
use crate::{
    parser::{Exit, Expression, Program, Refinement, Statement},
    Diagnostic,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    ops::RangeInclusive,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Range(pub(crate) i128, pub(crate) i128);

/// Keep zero independently of the most recent other disequality.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Exclusions {
    pub(crate) zero: bool,
    other: Option<i128>,
}

impl Exclusions {
    pub(crate) fn with_zero(zero: bool) -> Self {
        Self { zero, other: None }
    }

    pub(crate) fn insert(&mut self, value: i128) {
        if value == 0 {
            self.zero = true;
        } else {
            self.other = Some(value);
        }
    }

    pub(crate) fn contains(self, value: i128) -> bool {
        (value == 0 && self.zero) || self.other == Some(value)
    }

    pub(crate) fn extend_shifted(&mut self, base: Self, shift: i128) {
        if base.zero {
            self.insert(shift);
        }
        if let Some(k) = base.other.and_then(|k| k.checked_add(shift)) {
            self.insert(k);
        }
    }
}

pub(super) type Equation = ((usize, Option<usize>), Range, i128);

/// A scoped map from logical versions to mathematical facts. A direct read
/// copies the current value and can share its fact entry with the original.
/// A computed value has its own entry. Branches fork the map so that arm-local
/// facts and aliases only survive through checked continuation inputs.
#[derive(Clone)]
pub(crate) struct ValueFacts<T> {
    versions: HashMap<usize, usize>,
    facts: HashMap<usize, T>,
    // Indexed by immutable fact slot so snapshots retain their own equation.
    equations: HashMap<usize, Equation>,
    partners: HashMap<usize, (usize, i128)>,
    ordered: BTreeSet<(usize, usize)>,
}

impl<T> Default for ValueFacts<T> {
    fn default() -> Self {
        Self {
            versions: HashMap::new(),
            facts: HashMap::new(),
            equations: HashMap::new(),
            partners: HashMap::new(),
            ordered: BTreeSet::new(),
        }
    }
}

impl<T> ValueFacts<T> {
    pub(crate) fn order(&mut self, smaller: usize, larger: usize) {
        if let (Some(&a), Some(&b)) = (self.versions.get(&smaller), self.versions.get(&larger)) {
            if self.ordered.len() < 128 {
                self.ordered.insert((a, b));
            }
        }
    }

    pub(crate) fn ordered(&self, smaller: usize, larger: usize) -> bool {
        self.versions
            .get(&smaller)
            .zip(self.versions.get(&larger))
            .is_some_and(|(&a, &b)| self.ordered.contains(&(a, b)))
    }

    pub(crate) fn header(
        &mut self,
        version: usize,
        value: T,
        site: usize,
        initial: Range,
        domain: LoopDomain,
    ) {
        self.define(version, None, value);
        if let Some(pair) = domain.partner {
            self.partners.insert(version, pair);
            // Parameterize x+y=c by x=t and y=c-t. The free parameter is
            // local to this pair and independent of any visit index.
            let (other, total) = pair;
            let (origin, coefficient) = if version < other { (0, 1) } else { (total, -1) };
            self.equations.insert(
                self.versions[&version],
                (
                    (site, Some(version.min(other))),
                    Range::literal(origin),
                    coefficient,
                ),
            );
        }
        let change = domain.change;
        if domain.indexed && change.lo == change.hi {
            self.equations
                .insert(self.versions[&version], ((site, None), initial, change.lo));
        }
    }

    pub(crate) fn complement(&self, id: usize, r: Range) -> Option<(usize, Range)> {
        let &(other, total) = self.partners.get(&id)?;
        Some((
            other,
            Range(total.checked_sub(r.1)?, total.checked_sub(r.0)?),
        ))
    }
    pub(crate) fn conserved(&self, expr: &crate::check::native::Expr) -> Option<Range> {
        if self.equations.is_empty() {
            return None;
        }
        super::induction::conserved(expr, |id| {
            self.equations.get(self.versions.get(&id)?).copied()
        })
    }

    // The operation has already passed intermediate safety checks. Record
    // its equation in a fresh slot without changing any source snapshot.
    pub(crate) fn computed(&mut self, version: usize, expr: &crate::check::native::Expr, value: T) {
        if let crate::check::native::Expr::Local(source) = expr {
            return self.define(version, Some(*source), value);
        }
        let derived = if self.equations.is_empty() {
            None
        } else {
            super::induction::derived(expr, |id| {
                self.equations.get(self.versions.get(&id)?).copied()
            })
        };
        self.define(version, None, value);
        if let Some(eq) = derived {
            self.equations.insert(self.versions[&version], eq);
        }
    }

    pub(crate) fn retain_refinements(&mut self, edge: &Self)
    where
        T: Copy,
    {
        // Arm-local slots can be reused after the join.
        self.ordered = edge
            .ordered
            .iter()
            .copied()
            .filter(|(a, b)| self.facts.contains_key(a) && self.facts.contains_key(b))
            .collect();
        for (origin, fact) in &mut self.facts {
            if let Some(incoming) = edge.facts.get(origin) {
                *fact = *incoming;
            }
        }
    }

    pub(crate) fn values_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.facts.values_mut()
    }

    pub(crate) fn join_refinements(
        &mut self,
        left: &Self,
        right: &Self,
        mut merge: impl FnMut(&mut T, &T, &T),
    ) {
        self.ordered = left
            .ordered
            .intersection(&right.ordered)
            .copied()
            .filter(|(a, b)| self.facts.contains_key(a) && self.facts.contains_key(b))
            .collect();
        for (slot, fact) in &mut self.facts {
            if let (Some(a), Some(b)) = (left.facts.get(slot), right.facts.get(slot)) {
                merge(fact, a, b)
            }
        }
    }

    pub(crate) fn define(&mut self, version: usize, source: Option<usize>, value: T) {
        if let Some((other, _)) = self.partners.remove(&version) {
            self.partners.remove(&other);
        }
        // Fact slots and source versions occupy separate namespaces. Rebinding
        // a header never redirects earlier snapshots of the same version.
        let slot = source
            .and_then(|id| self.versions.get(&id).copied())
            .unwrap_or_else(|| {
                let slot = self.facts.len();
                self.facts.insert(slot, value);
                slot
            });
        self.versions.insert(version, slot);
    }

    pub(crate) fn get(&self, version: &usize) -> Option<&T> {
        self.facts.get(self.versions.get(version)?)
    }

    pub(crate) fn get_mut(&mut self, version: &usize) -> Option<&mut T> {
        self.facts.get_mut(self.versions.get(version)?)
    }
}

/// Domains at the three distinct control-flow boundaries.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LoopDomain {
    pub indexed: bool,
    pub partner: Option<(usize, i128)>,
    pub change: Bounds,
    pub header: Bounds,
    pub iteration: Bounds,
    pub exit: Bounds,
}

/// Exact number of successful tests of a strict monotone guard. This is
/// mathematics over the admitted inputs, independent of the runtime width.
pub(crate) fn crossings(x: i128, op: Comparison, limit: i128, step: i128) -> Option<i128> {
    let (distance, speed) = match op {
        Comparison::Less if step > 0 => (limit.checked_sub(x)?, step),
        Comparison::Greater if step < 0 => (x.checked_sub(limit)?, step.checked_neg()?),
        _ => return None,
    };
    if distance <= 0 {
        return Some(0);
    }
    Some(1 + (distance - 1) / speed)
}

/// Relational induction for translations. The same k indexes every cell.
/// k=0 establishes the initial vector. A successful guard implies k<N
/// by strict monotonicity. Each checked translation advances its coordinate
/// to k+1, so correlations survive even when individual intervals widen.
pub(crate) struct Progress {
    pub driver: Range,
    pub steps: Range,
}
impl Progress {
    pub(crate) fn verify(initial: Range, op: Comparison, limit: Range, step: i128) -> Option<Self> {
        let a = crossings(initial.0, op, limit.1, step)?;
        let b = crossings(initial.1, op, limit.0, step)?;
        let steps = Range(a.min(b), a.max(b));
        let driver = if let Some(k) = steps.singleton() {
            let distance = k.checked_mul(step)?;
            Range(
                initial.0.checked_add(distance)?,
                initial.1.checked_add(distance)?,
            )
        } else {
            let last = match op {
                Comparison::Less => Range(limit.0, limit.1.checked_sub(1)?.checked_add(step)?),
                Comparison::Greater => Range(limit.0.checked_add(1)?.checked_add(step)?, limit.1),
                _ => return None,
            };
            if steps.0 == 0 {
                // An initially false guard preserves its input. Even when
                // the limit straddles the start, no run moves backwards.
                if step > 0 {
                    Range(initial.0, initial.1.max(last.1))
                } else {
                    Range(initial.0.min(last.0), initial.1)
                }
            } else {
                last
            }
        };
        Some(Self { driver, steps })
    }
    pub(crate) fn bounds(
        &self,
        initial: Range,
        delta: i128,
        driver: bool,
        family: NumFamily,
    ) -> Option<(Range, Range)> {
        let exit = if driver {
            self.driver
        } else {
            let a = self.steps.0.checked_mul(delta)?;
            let b = self.steps.1.checked_mul(delta)?;
            Range(
                initial.0.checked_add(a.min(b))?,
                initial.1.checked_add(a.max(b))?,
            )
        };
        let header = initial.join(exit);
        (header.fits_native() && (family != NumFamily::Natural || header.0 >= 0))
            .then_some((header, exit))
    }
}

impl Range {
    /// Storage for an unreachable continuation of a product with no
    /// returning edge. Never supplies a value or narrows a returning arm.
    pub(super) fn uninhabited_output(family: NumFamily) -> Self {
        match family {
            NumFamily::Natural => Self(0, u64::MAX.into()),
            NumFamily::Integer => Self(i64::MIN.into(), i64::MAX.into()),
        }
    }
    pub(crate) fn bounds(self) -> Bounds {
        Bounds {
            lo: self.0,
            hi: self.1,
        }
    }

    pub(crate) fn from_bounds(b: Bounds) -> Self {
        Self(b.lo, b.hi)
    }

    pub(crate) fn join(self, other: Self) -> Self {
        Self(self.0.min(other.0), self.1.max(other.1))
    }

    pub(crate) fn literal(n: i128) -> Self {
        Self(n, n)
    }

    pub(crate) fn singleton(self) -> Option<i128> {
        (self.0 == self.1).then_some(self.0)
    }

    pub(crate) fn fits_native(self) -> bool {
        IntRep::for_bounds(self.bounds()).is_some()
    }

    pub(crate) fn negate(self) -> Option<Self> {
        let lo = self.1.checked_neg()?;
        let hi = self.0.checked_neg()?;
        let r = Self(lo, hi);
        r.fits_native().then_some(r)
    }

    /// Hull of values satisfying the comparison on this arm. Interior holes
    /// stay in the hull, so subsequent checks remain conservative.
    pub(crate) fn branch(self, op: Comparison, k: i128, taken: bool) -> Option<Self> {
        use Comparison::*;
        let op = if taken { op } else { op.negated() };
        let Self(lo, hi) = self;
        let range = match op {
            Equal => Self(lo.max(k), hi.min(k)),
            Unequal if k == lo => Self(lo.checked_add(1)?, hi),
            Unequal if k == hi => Self(lo, hi.checked_sub(1)?),
            Unequal => self,
            Less => Self(lo, hi.min(k.checked_sub(1)?)),
            LessEqual => Self(lo, hi.min(k)),
            Greater => Self(lo.max(k.checked_add(1)?), hi),
            GreaterEqual => Self(lo.max(k), hi),
        };
        (range.0 <= range.1).then_some(range)
    }

    pub(crate) fn arithmetic_with_exclusion(
        self,
        op: Arithmetic,
        b: Self,
        family: NumFamily,
        excludes_zero: bool,
    ) -> Option<Self> {
        if !excludes_zero
            || !matches!(op, Arithmetic::Divide | Arithmetic::Remainder)
            || b.0 > 0
            || b.1 < 0
        {
            return self.arithmetic(op, b, family);
        }
        // An absent half is empty; failure on a present half rejects the operation.
        let mut result = None;
        if b.0 < 0 {
            result = Some(self.arithmetic(op, Self(b.0, -1), family)?);
        }
        if b.1 > 0 {
            let positive = self.arithmetic(op, Self(1, b.1), family)?;
            result = Some(result.map_or(positive, |negative| negative.join(positive)));
        }
        result
    }

    /// Sound interval arithmetic with Euclidean division/remainder.
    /// Enforces `family` nonnegativity (`Natural => lo >= 0`) and native 64-bit
    /// representability (including rejecting the `i64::MIN / -1` x86-64 IDIV trap).
    pub(crate) fn arithmetic(self, op: Arithmetic, b: Self, family: NumFamily) -> Option<Self> {
        let a = self;
        let r = match op {
            Arithmetic::Add => Range(a.0.checked_add(b.0)?, a.1.checked_add(b.1)?),
            Arithmetic::Subtract => return a.subtract(b, i128::MIN..=i128::MAX, family),
            Arithmetic::Multiply => {
                let c1 = a.0.checked_mul(b.0)?;
                let c2 = a.0.checked_mul(b.1)?;
                let c3 = a.1.checked_mul(b.0)?;
                let c4 = a.1.checked_mul(b.1)?;
                Range(c1.min(c2).min(c3).min(c4), c1.max(c2).max(c3).max(c4))
            }
            Arithmetic::Divide => {
                if b.0 <= 0 && b.1 >= 0 {
                    return None; // Divisor may be zero.
                }
                if a.0 <= i128::from(i64::MIN) && b.0 <= -1 && b.1 >= -1 {
                    return None; // Avoid x86-64 IDIV i64::MIN / -1 overflow trap.
                }
                let c1 = eval_arithmetic(Arithmetic::Divide, a.0, b.0)?;
                let c2 = eval_arithmetic(Arithmetic::Divide, a.0, b.1)?;
                let c3 = eval_arithmetic(Arithmetic::Divide, a.1, b.0)?;
                let c4 = eval_arithmetic(Arithmetic::Divide, a.1, b.1)?;
                Range(c1.min(c2).min(c3).min(c4), c1.max(c2).max(c3).max(c4))
            }
            Arithmetic::Remainder => {
                if b.0 <= 0 && b.1 >= 0 {
                    return None; // Divisor may be zero.
                }
                if a.0 <= i128::from(i64::MIN) && b.0 <= -1 && b.1 >= -1 {
                    return None; // Avoid x86-64 IDIV i64::MIN / -1 overflow trap.
                }
                if let (Some(av), Some(bv)) = (a.singleton(), b.singleton()) {
                    let v = eval_arithmetic(Arithmetic::Remainder, av, bv)?;
                    Range(v, v)
                } else {
                    let max_abs_b = b.0.checked_abs()?.max(b.1.checked_abs()?);
                    let hi = max_abs_b.checked_sub(1)?;
                    let hi = if a.0 >= 0 { hi.min(a.1) } else { hi };
                    Range(0, hi)
                }
            }
        };
        if family == NumFamily::Natural && r.0 < 0 {
            return None;
        }
        r.fits_native().then_some(r)
    }

    /// Intersect the interval bounds for the mathematical difference with
    /// facts established about this same difference on the current path.
    pub(super) fn subtract(
        self,
        rhs: Self,
        bounds: RangeInclusive<i128>,
        family: NumFamily,
    ) -> Option<Self> {
        let lo = self.0.checked_sub(rhs.1)?.max(*bounds.start());
        let hi = self.1.checked_sub(rhs.0)?.min(*bounds.end());
        if lo > hi {
            return None;
        }
        if family == NumFamily::Natural && lo < 0 {
            return None;
        }
        let r = Self(lo, hi);
        r.fits_native().then_some(r)
    }
}

pub(crate) struct Domain {
    pub(crate) family: NumFamily,
    pub(crate) range: Range,
    excluded: BTreeSet<i128>,
}

impl Domain {
    /// An inert backing-cell encoding for an inactive sum arm. At most
    /// one more candidate than the number of exclusions is inspected.
    pub(crate) fn representative(&self) -> Option<i128> {
        (self.range.0..=self.range.1).find(|n| !self.excluded.contains(n))
    }
    pub(super) fn permits(&self, value: i128) -> bool {
        self.range.bounds().contains_value(value) && !self.excluded.contains(&value)
    }

    /// Returns true iff this domain is a `natural` refinement admitting every
    /// integer in the complete two-byte acquisition domain `0..=65535` with no
    /// excluded values inside `0..=65535`.
    pub(crate) fn is_complete_u16(&self) -> bool {
        self.family == NumFamily::Natural
            && self.range == Range(0, u16::MAX as i128)
            && self.excluded.range(0..=(u16::MAX as i128)).next().is_none()
    }

    /// Returns true iff every mathematical integer admitted by `other` is also
    /// admitted by `self` (same family, bounding interval containment, and every
    /// exclusion of `self` within `other.range` is also excluded by `other`).
    pub(crate) fn contains_domain(&self, other: &Self) -> bool {
        self.family == other.family
            && self.range.0 <= other.range.0
            && other.range.1 <= self.range.1
            && self
                .excluded
                .range(other.range.0..=other.range.1)
                .all(|v| other.excluded.contains(v))
    }

    pub(super) fn contains(&self, range: Range) -> bool {
        self.contains_where(range, |_| true)
    }

    pub(super) fn contains_where(&self, range: Range, possible: impl Fn(i128) -> bool) -> bool {
        self.range.0 <= range.0
            && range.1 <= self.range.1
            && !self
                .excluded
                .range(range.0..=range.1)
                .any(|&value| possible(value))
    }
}

pub(crate) fn domain(ty: &Refinement<'_>) -> Option<Domain> {
    let family = NumFamily::from_name(ty.base.text)?;
    let conditions = ty
        .conditions
        .iter()
        .map(|(op, k)| Some((Comparison::resolve(*op).ok()?, *k)));
    make_domain(family, conditions)
}

/// Construct a finite, inhabited, natively representable domain from a family
/// and conjunction of constant comparisons. Returns `None` if unbounded, empty,
/// or unrepresentable.
pub(super) fn make_domain(
    family: NumFamily,
    conditions: impl Iterator<Item = Option<(Comparison, i128)>>,
) -> Option<Domain> {
    let mut lo: Option<i128> = match family {
        NumFamily::Natural => Some(0),
        NumFamily::Integer => None,
    };
    let mut hi: Option<i128> = None;
    let mut excluded = BTreeSet::new();
    for condition in conditions {
        let (op, k) = condition?;
        match op {
            Comparison::Equal => {
                lo = Some(lo.map_or(k, |l| l.max(k)));
                hi = Some(hi.map_or(k, |h| h.min(k)));
            }
            Comparison::GreaterEqual => lo = Some(lo.map_or(k, |l| l.max(k))),
            Comparison::Greater => {
                let k1 = k.checked_add(1)?;
                lo = Some(lo.map_or(k1, |l| l.max(k1)));
            }
            Comparison::LessEqual => hi = Some(hi.map_or(k, |h| h.min(k))),
            Comparison::Less => {
                let k1 = k.checked_sub(1)?;
                hi = Some(hi.map_or(k1, |h| h.min(k1)));
            }
            Comparison::Unequal => {
                excluded.insert(k);
            }
        }
    }
    let lo = lo?;
    let hi = hi?;
    if lo > hi {
        return None;
    }
    let span = hi.checked_sub(lo)?;
    let excluded_in = excluded.range(lo..=hi).count() as i128;
    if excluded_in > span {
        return None;
    }
    let range = Range(lo, hi);
    if !range.fits_native() {
        return None;
    }
    Some(Domain {
        family,
        range,
        excluded,
    })
}

fn evaluate(
    e: &Expression<'_>,
    env: &HashMap<&str, (NumFamily, Range)>,
    family: NumFamily,
) -> Option<Range> {
    let r = match e {
        Expression::Atom(t) if t.kind == "number" => {
            let n = t.integer().ok()?;
            if family == NumFamily::Natural && n < 0 {
                return None;
            }
            Range(n, n)
        }
        Expression::Negate(_, inner) => {
            if family != NumFamily::Integer {
                return None;
            }
            if let Expression::Atom(t) = &**inner {
                if t.kind == "number" {
                    let n = t.integer().ok()?.checked_neg()?;
                    let r = Range(n, n);
                    return r.fits_native().then_some(r);
                }
            }
            return evaluate(inner, env, NumFamily::Integer)?.negate();
        }
        Expression::Atom(t) if t.boolean() => return None,
        Expression::Atom(t) => {
            let &(f, r) = env.get(t.text)?;
            if f != family {
                return None;
            }
            r
        }
        Expression::Binary(op, a, b) => {
            let a = evaluate(a, env, family)?;
            let b = evaluate(b, env, family)?;
            return a.arithmetic(Arithmetic::resolve(*op).ok()?, b, family);
        }
        _ => return None,
    };
    r.fits_native().then_some(r)
}

pub fn evidence(programs: &[Program<'_>]) -> Result<Value, Diagnostic> {
    let mut proved = serde_json::Map::new();
    let mut uncovered = Vec::new();
    for p in programs {
        let mut names = HashSet::from([
            "natural",
            "integer",
            "bool",
            "FileRead",
            "FileHandle",
            "Unseen",
            "UnseenSource",
        ]);
        let mut types = HashMap::new();
        for token in p
            .resources
            .iter()
            .copied()
            .chain(p.types.iter().map(|t| t.name))
        {
            if !names.insert(token.text) {
                return Err(
                    token.error("interval evidence requires distinct, non-reserved type names")
                );
            }
        }
        for ty in &p.types {
            if NumFamily::from_name(ty.base.text).is_none() {
                return Err(ty
                    .base
                    .error("interval evidence requires natural or integer refinement bases"));
            }
            let d = domain(ty).ok_or_else(|| {
                ty.name
                    .error("interval evidence requires inhabited refinement types")
            })?;
            types.insert(ty.name.text, d);
        }
        let mut functions = HashSet::new();
        for f in &p.functions {
            if matches!(f.name.text, "Unseen" | "UnseenSource") || !functions.insert(f.name.text) {
                return Err(f
                    .name
                    .error("interval evidence requires distinct, non-reserved function names"));
            }
            let mut parameters = HashSet::new();
            for (name, _) in &f.parameters {
                if !parameters.insert(name.text) {
                    return Err(name.error("interval evidence requires distinct parameter names"));
                }
            }
            let prove = || -> Option<Range> {
                if !f.effects.is_empty() || f.result.inner.is_some() || f.result.borrow.is_some() {
                    return None;
                }
                let mut env = HashMap::new();
                for (n, t) in &f.parameters {
                    if t.inner.is_some() || t.borrow.is_some() {
                        return None;
                    }
                    let d = types.get(t.name.text)?;
                    env.insert(n.text, (d.family, d.range));
                }
                let (ret_family, ret_domain) =
                    if let Some(fam) = NumFamily::from_name(f.result.name.text) {
                        (fam, None)
                    } else {
                        let d = types.get(f.result.name.text)?;
                        (d.family, Some(d))
                    };
                for s in &f.body.statements {
                    let Statement::Bind {
                        name,
                        annotation: None,
                        value,
                        ..
                    } = s
                    else {
                        return None;
                    };
                    let r = evaluate(value, &env, ret_family)?;
                    if env.insert(name.text, (ret_family, r)).is_some() {
                        return None;
                    }
                }
                let Exit::Return(value) = &f.body.exit else {
                    return None;
                };
                let r = evaluate(value, &env, ret_family)?;
                ret_domain.is_none_or(|d| d.contains(r)).then_some(r)
            };
            if let Some(Range(lo, hi)) = prove() {
                proved.insert(f.name.offset.to_string(), json!([lo, hi]));
            } else {
                uncovered.push(f.name.offset);
            }
        }
    }
    Ok(json!({"rule":"bounded-integer-interval-v1","proved":proved,"uncovered":uncovered}))
}

#[cfg(test)]
mod tests {
    use super::{Bounds, LoopDomain, Range, ValueFacts};
    use crate::check::native::Expr;

    #[test]
    fn ordering_follows_snapshots_not_reassigned_or_loop_carried_values() {
        let mut values = ValueFacts::default();
        for id in [1, 2] {
            values.define(id, None, ());
            values.computed(id + 2, &Expr::Local(id), ());
        }
        values.order(1, 2);
        assert!(values.ordered(3, 4));
        let bounds = Range(0, 10).bounds();
        let domain = LoopDomain {
            indexed: false,
            partner: None,
            change: Bounds::singleton(0),
            header: bounds,
            iteration: bounds,
            exit: bounds,
        };
        for id in [1, 2] {
            let mut changed = values.clone();
            changed.computed(id, &Expr::Constant(5), ());
            assert!(!changed.ordered(1, 2));
            assert!(changed.ordered(3, 4));
            let mut iteration = values.clone();
            iteration.header(id, (), 10, Range(0, 10), domain);
            assert!(!iteration.ordered(1, 2));
            assert!(iteration.ordered(3, 4));
        }
    }

    #[test]
    fn arm_local_ordering_cannot_survive_fact_slot_reuse() {
        let mut outer = ValueFacts::default();
        outer.define(1, None, ());
        let arm = |id| {
            let mut edge = outer.clone();
            edge.define(id, None, ());
            edge.order(1, id);
            edge.order(id, 1);
            edge
        };
        let (a, b) = (arm(2), arm(3));
        let mut single = outer.clone();
        single.retain_refinements(&a);
        outer.join_refinements(&a, &b, |_, _, _| {});
        for mut joined in [single, outer] {
            joined.define(4, None, ());
            assert!(!joined.ordered(1, 4));
            assert!(!joined.ordered(4, 1));
        }
    }

    #[test]
    fn ordering_capacity_preserves_known_pairs_without_inventing_new_ones() {
        let mut values = ValueFacts::default();
        values.define(0, None, ());
        for id in 1..=129 {
            values.define(id, None, ());
            values.order(0, id);
        }
        for id in 1..=128 {
            assert!(values.ordered(0, id));
            assert!(!values.ordered(id, 0));
        }
        assert!(!values.ordered(0, 129));
    }

    #[test]
    fn shifted_exclusions_preserve_only_representable_translations() {
        use super::Exclusions;
        for (value, shift, expected) in [
            (5, -5, 0),
            (-5, 5, 0),
            (0, 5, 5),
            (0, -5, -5),
            (6, -5, 1),
            (5, 0, 5),
            (0, 0, 0),
        ] {
            let mut base = Exclusions::default();
            base.insert(value);
            let mut translated = Exclusions::default();
            translated.extend_shifted(base, shift);
            assert!(translated.contains(expected));
            assert_eq!(translated.contains(0), expected == 0);
            assert!(!translated.contains(7));
        }
        for (value, shift) in [(i128::MAX, 1), (i128::MIN, -1)] {
            let mut base = Exclusions::default();
            base.insert(value);
            let mut translated = Exclusions::default();
            translated.extend_shifted(base, shift);
            assert!(translated == Exclusions::default());
        }
    }

    #[test]
    fn split_divisors_cover_every_small_euclidean_result() {
        use super::{Arithmetic::*, NumFamily::Integer, Range};
        let intervals: Vec<_> = (-5..=5)
            .flat_map(|lo| (lo..=5).map(move |hi| Range(lo, hi)))
            .collect();
        for &a in &intervals {
            for &b in &intervals {
                for excluded in [false, true] {
                    let infer = |op| a.arithmetic_with_exclusion(op, b, Integer, excluded);
                    let (q, r) = (infer(Divide), infer(Remainder));
                    if b == Range(0, 0) || (!excluded && b.bounds().contains_value(0)) {
                        assert_eq!((q, r), (None, None));
                        continue;
                    }
                    for x in a.0..=a.1 {
                        for y in (b.0..=b.1).filter(|&y| y != 0) {
                            let rem = ((x % y) + y.abs()) % y.abs();
                            let quot = (x - rem) / y;
                            assert!(q.unwrap().bounds().contains_value(quot));
                            assert!(r.unwrap().bounds().contains_value(rem));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn nonzero_does_not_remove_signed_division_overflow() {
        use super::{Arithmetic::*, NumFamily::Integer, Range};
        let min = i128::from(i64::MIN);
        let max = i128::from(i64::MAX);
        for op in [Divide, Remainder] {
            assert_eq!(
                Range(min, max).arithmetic_with_exclusion(op, Range(-1, 1), Integer, true),
                None
            );
            assert!(Range(min, max)
                .arithmetic_with_exclusion(op, Range(min, -2), Integer, true)
                .is_some());
            for magnitude in [
                1, 2, 3, 10, 100, 127, 128, 255, 256, 32767, 32768, 2147483647, 2147483648, max,
            ] {
                let a = Range(-magnitude, magnitude);
                let expected = if op == Divide { a } else { Range(0, max) };
                assert_eq!(
                    a.arithmetic_with_exclusion(op, Range(min, max), Integer, true),
                    Some(expected)
                );
            }
        }
    }

    #[test]
    fn translation_domains_cover_all_small_prefixes_and_exits() {
        use super::{crossings, Comparison, NumFamily, Progress, Range};
        for lo in -5..=5 {
            for hi in lo..=5 {
                for min in -5..=5 {
                    for max in min..=5 {
                        for step in [-4, -2, -1, 1, 2, 4] {
                            let op = if step > 0 {
                                Comparison::Less
                            } else {
                                Comparison::Greater
                            };
                            let proof =
                                Progress::verify(Range(lo, hi), op, Range(min, max), step).unwrap();
                            let (header, exit) = proof
                                .bounds(Range(lo, hi), step, true, NumFamily::Integer)
                                .unwrap();
                            let (side, last) = proof
                                .bounds(Range(2, 2), -3, false, NumFamily::Integer)
                                .unwrap();
                            for x in lo..=hi {
                                for limit in min..=max {
                                    let mut current = x;
                                    let mut k = 0;
                                    loop {
                                        assert!(header.bounds().contains_value(current));
                                        assert!(side.bounds().contains_value(2 - 3 * k));
                                        if (step > 0 && current >= limit)
                                            || (step < 0 && current <= limit)
                                        {
                                            break;
                                        }
                                        current += step;
                                        k += 1;
                                    }
                                    assert_eq!(crossings(x, op, limit, step), Some(k));
                                    assert!(exit.bounds().contains_value(current));
                                    assert!(last.bounds().contains_value(2 - 3 * k));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn infer(source: &str) -> serde_json::Value {
        let p = crate::parser::parse(crate::lexer::lex(source).unwrap(), source.len()).unwrap();
        super::evidence(&[p]).unwrap()
    }

    #[test]
    fn dangerous_intermediates_and_excluded_results_have_no_certificate() {
        for expression in ["0-1", "2/0", "3%0", "3"] {
            let source = format!(
                "type Allowed = natural where itself <= 65535 && itself != 3 function f()->Allowed {{return {expression}}}"
            );
            assert!(
                infer(&source)["proved"].as_object().unwrap().is_empty(),
                "{expression}"
            );
        }
    }

    #[test]
    fn certified_ranges_cover_every_concrete_input_in_representative_cases() {
        struct Case {
            family: &'static str,
            expression: &'static str,
            inputs: std::ops::RangeInclusive<i128>,
            evaluate: fn(i128) -> i128,
        }
        for case in [
            Case {
                family: "natural",
                expression: "n+1",
                inputs: 0..=65534,
                evaluate: |n| n + 1,
            },
            Case {
                family: "natural",
                expression: "n-1",
                inputs: 1..=65535,
                evaluate: |n| n - 1,
            },
            Case {
                family: "natural",
                expression: "2*n",
                inputs: 0..=32767,
                evaluate: |n| 2 * n,
            },
            Case {
                family: "natural",
                expression: "65535/n",
                inputs: 1..=65535,
                evaluate: |n| 65535i128.div_euclid(n),
            },
            Case {
                family: "natural",
                expression: "n%7",
                inputs: 0..=65535,
                evaluate: |n| n.rem_euclid(7),
            },
            Case {
                family: "integer",
                expression: "n / -3",
                inputs: -100..=100,
                evaluate: |n| n.div_euclid(-3),
            },
            Case {
                family: "integer",
                expression: "n % -3",
                inputs: -100..=100,
                evaluate: |n| n.rem_euclid(-3),
            },
        ] {
            let source = format!(
                "type Input = {} where itself >= {} && itself <= {} function f(n:Input)->{} {{return {}}}",
                case.family, case.inputs.start(), case.inputs.end(), case.family, case.expression
            );
            let record = infer(&source);
            let key = source.find("f(").unwrap().to_string();
            let range = &record["proved"][key];
            let certified =
                i128::from(range[0].as_i64().unwrap())..=i128::from(range[1].as_i64().unwrap());
            for input in case.inputs {
                assert!(
                    certified.contains(&(case.evaluate)(input)),
                    "{} at {input}",
                    case.expression
                );
            }
        }
    }

    #[test]
    fn input_exclusions_check_inhabitance_without_narrowing_endpoints() {
        let source = "type Input = natural where itself <= 1 && itself != 0 && itself != 0
                      function keep(n:Input)->natural {return n}
                      function divide(n:Input)->natural {return 100/n}";
        let record = infer(source);
        assert_eq!(
            record["proved"][source.find("keep(").unwrap().to_string()],
            serde_json::json!([0, 1])
        );
        assert_eq!(
            record["uncovered"],
            serde_json::json!([source.find("divide(").unwrap()])
        );
    }
}
