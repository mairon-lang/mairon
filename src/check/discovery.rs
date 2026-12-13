//! Candidate production only. Nothing here issues an admission token.
//! Interpret one semantic region over intervals, join reachable edges and
//! widen changing endpoints to guard thresholds. Council checks the result
//! from scratch against the ordinary body, including every intermediate.
use super::native::{Block, Bounds, Exit, Expr, NumFamily};
use crate::council::interval::Range;
use std::collections::{BTreeSet, HashMap};
type Env = HashMap<usize, Range>;

/// Propose a pair of linear inequalities per coordinate. Singleton changes
/// are exact affine equalities against the common visit index.
pub(crate) fn changes(
    proof: &crate::council::induction::Proof,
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

fn expr(e: &Expr, env: &Env) -> Option<Range> {
    match e {
        Expr::Constant(n) => Some(Range::literal(*n)),
        Expr::Local(id) => env.get(id).copied(),
        Expr::Negate(x) => expr(x, env)?.negate(),
        Expr::Binary(op, x, y) => expr(x, env)?.arithmetic(*op, expr(y, env)?, NumFamily::Integer),
        _ => None,
    }
}

fn transfer(
    b: &Block,
    mut env: Env,
    thresholds: &mut BTreeSet<i128>,
    budget: &mut usize,
) -> Option<Env> {
    *budget = budget.checked_sub(b.bindings.len() + 1)?;
    for (id, e) in &b.bindings {
        env.insert(*id, expr(e, &env)?);
    }
    match &b.exit {
        Exit::Resume => Some(env),
        Exit::Join {
            branch,
            joins,
            next,
        } => {
            let mut merged = HashMap::new();
            for (index, arm) in branch.arms()?.into_iter().enumerate() {
                let mut edge = env.clone();
                if let Some((id, cmp, k)) = branch.narrow() {
                    thresholds.insert(k);
                    let Some(r) = edge.get(&id)?.branch(cmp, k, index == 0) else {
                        continue;
                    };
                    edge.insert(id, r);
                }
                let after = transfer(arm, edge, thresholds, budget)?;
                for j in joins {
                    let r = *after.get(&j.incoming[index]?)?;
                    merged
                        .entry(j.version)
                        .and_modify(|prior: &mut Range| *prior = prior.join(r))
                        .or_insert(r);
                }
            }
            env.extend(merged);
            transfer(next, env, thresholds, budget)
        }
        _ => None,
    }
}

pub(crate) fn interval(
    body: &Block,
    input: usize,
    output: usize,
    initial: Range,
) -> Option<Bounds> {
    let mut candidate = initial;
    let mut thresholds = BTreeSet::new();
    let mut budget = 16384;
    for _ in 0..32 {
        let after = transfer(
            body,
            [(input, candidate)].into(),
            &mut thresholds,
            &mut budget,
        )?;
        let mut next = candidate.join(*after.get(&output)?);
        if next == candidate {
            return Some(candidate.bounds());
        }
        if next.0 < candidate.0 {
            if let Some(&k) = thresholds.range(..=next.0).next_back() {
                next.0 = k;
            }
        }
        if next.1 > candidate.1 {
            if let Some(&k) = thresholds.range(next.1..).next() {
                next.1 = k;
            }
        }
        candidate = next;
    }
    None
}
