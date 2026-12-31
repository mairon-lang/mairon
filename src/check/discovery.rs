//! Candidate production only. Nothing here issues an admission token.
//! Interpret one semantic region over intervals, join reachable edges and
//! widen changing endpoints to guard thresholds. Council checks the result
//! from scratch against the ordinary body, including every intermediate.
use super::native::{Block, Bounds, Carry, Certificate, Expr, Sum};
use crate::council::induction::{self, EnvRanges, Proof};
use crate::council::interval::Range;
use std::collections::BTreeSet;

/// Propose a pair of linear inequalities per coordinate. Singleton changes
/// are exact affine equalities against the common visit index.
pub(crate) fn changes<L>(
    proof: &crate::council::induction::Proof<L>,
    active: Range,
) -> Option<Vec<Bounds>> {
    proof
        .updates
        .iter()
        .map(|u| {
            let mut hull: Option<Range> = None;
            for piece in &u.pieces {
                let mut a = active.0.max(piece.region.0);
                let mut b = active.1.min(piece.region.1);
                if a > b {
                    continue;
                }
                if piece.slope < 0 {
                    std::mem::swap(&mut a, &mut b);
                }
                let at = |x: i128| piece.slope.checked_mul(x)?.checked_add(piece.offset);
                let image = Range(at(a)?, at(b)?);
                hull = Some(hull.map_or(image, |h| h.join(image)));
            }
            Some(hull.unwrap_or(Range::literal(0)).bounds())
        })
        .collect()
}

pub(crate) fn propose(
    guard: &Expr,
    body: &Block,
    carried: &[Carry],
    lookup: impl Fn(usize) -> Option<(Range, super::native::NumFamily)>,
    resolve: &dyn Fn(usize) -> Option<induction::Callee>,
) -> Option<Certificate> {
    if let Some(t) = Proof::establish(guard, body, carried, resolve) {
        let (initial, family) = lookup(t.driver)?;
        let limit = match t.limit {
            Expr::Local(id) => lookup(*id)?.0,
            Expr::Constant(n) => Range::literal(*n),
            _ => return None,
        };
        if let Some((_, active, _)) = t.active(initial, limit, family) {
            if let Some(bounds) = changes(&t, active) {
                let proof = Certificate::Indexed(bounds);
                if induction::verify(guard, body, carried, &proof, &lookup, resolve).is_some() {
                    return Some(proof);
                }
            }
        }
    }
    let mut candidate: EnvRanges = carried
        .iter()
        .filter_map(|u| Some((u.input, lookup(u.input)?.0)))
        .collect();
    let mut sums = Vec::new();
    let mut used = BTreeSet::new();
    let mut search = 16384usize;
    for (i, u) in carried.iter().enumerate() {
        let Some(x) = candidate.get(&u.input).and_then(|r| r.singleton()) else {
            continue;
        };
        if used.contains(&u.input) {
            continue;
        }
        for v in &carried[i + 1..] {
            if search == 0 {
                break;
            }
            search -= 1;
            let Some(y) = candidate.get(&v.input).and_then(|r| r.singleton()) else {
                continue;
            };
            if used.contains(&v.input) {
                continue;
            }
            let mut sum = Sum {
                left: u.input,
                right: v.input,
                total: x.checked_add(y)?,
            };
            if induction::preserves(body, carried, &sum, &mut search).is_none() {
                std::mem::swap(&mut sum.left, &mut sum.right);
                if induction::preserves(body, carried, &sum, &mut search).is_none() {
                    continue;
                }
            }
            sums.push(sum);
            used.extend([u.input, v.input]);
            break;
        }
    }
    let mut thresholds = BTreeSet::new();
    if let Some((_, _, bound)) = guard.narrow() {
        thresholds.insert(bound);
    }
    let mut budget = 16384;
    for _ in 0..32 {
        let after = induction::transfer(
            &sums,
            carried,
            body,
            induction::entering(guard, candidate.clone()),
            &mut thresholds,
            &mut budget,
        )?;
        let mut next = candidate.clone();
        for edge in carried {
            let Some(&old) = candidate.get(&edge.input) else {
                continue;
            };
            let mut r = old.join(*after.get(&edge.output)?);
            if r.0 < old.0 {
                if let Some(&k) = thresholds.range(..=r.0).next_back() {
                    r.0 = k
                }
            }
            if r.1 > old.1 {
                if let Some(&k) = thresholds.range(r.1..).next() {
                    r.1 = k
                }
            }
            next.insert(edge.input, r);
        }
        for sum in &sums {
            for id in [sum.left, sum.right] {
                let (other, r) = sum.reflect(id, next[&id])?;
                next.insert(other, next[&other].join(r));
            }
        }
        if candidate == next {
            let intervals = carried
                .iter()
                .map(|u| next.get(&u.input).map(|r| r.bounds()))
                .collect();
            return Some(Certificate::Inductive { intervals, sums });
        }
        candidate = next;
    }
    None
}
