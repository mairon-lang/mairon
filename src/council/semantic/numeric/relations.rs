use super::{Comparison, Difference, Origin};
use std::{collections::HashMap, ops::RangeInclusive};

/// A bound on `target - source` for two resolved word origins.
struct Edge {
    source: Origin,
    target: Origin,
    upper: i64,
}

#[derive(Default)]
pub(super) struct Relations {
    edges: Vec<Edge>,
    rows: HashMap<Origin, HashMap<Origin, i64>>,
}

impl Relations {
    pub(super) fn len(&self) -> usize {
        self.edges.len()
    }

    pub(super) fn restore(&mut self, len: usize) {
        if self.len() != len {
            self.edges.truncate(len);
            self.rows.clear();
        }
    }

    pub(super) fn assume(&mut self, difference: Difference, op: Comparison) {
        use Comparison::*;
        let (left, right) = difference.origins;
        let delta = difference.delta;
        let before = self.len();
        let mut add = |source, target, upper| {
            self.edges.push(Edge {
                source,
                target,
                upper,
            });
        };
        let upper = delta.checked_neg();
        match op {
            Equal => {
                if let Some(upper) = upper {
                    add(right, left, upper);
                }
                add(left, right, delta);
            }
            Less | LessEqual => {
                if let Some(upper) =
                    upper.and_then(|k| k.checked_sub(i64::from(matches!(op, Less))))
                {
                    add(right, left, upper);
                }
            }
            Greater | GreaterEqual => {
                if let Some(upper) = delta.checked_sub(i64::from(matches!(op, Greater))) {
                    add(left, right, upper);
                }
            }
            Unequal => {}
        }
        if self.len() != before {
            self.rows.clear();
        }
    }

    pub(super) fn bounds(&mut self, difference: Difference) -> RangeInclusive<i64> {
        let (left, right) = difference.origins;
        let lo = self
            .upper(left, right)
            .and_then(|k| difference.delta.checked_sub(k));
        let hi = self
            .upper(right, left)
            .and_then(|k| difference.delta.checked_add(k));
        lo.unwrap_or(i64::MIN)..=hi.unwrap_or(i64::MAX)
    }

    fn upper(&mut self, source: Origin, target: Origin) -> Option<i64> {
        // Only origins in the bounded branch stack can start useful paths.
        if !self.edges.iter().any(|edge| edge.source == source) {
            return None;
        }
        self.rows
            .entry(source)
            .or_insert_with(|| reachable_bounds(&self.edges, source))
            .get(&target)
            .copied()
    }
}

fn reachable_bounds(edges: &[Edge], source: Origin) -> HashMap<Origin, i64> {
    let mut bounds = HashMap::from([(source, 0i64)]);
    // Each improvement comes from extending a path of actual guard facts.
    // After one pass per edge, further improvement indicates a negative
    // cycle. Leave that row inconclusive.
    for _ in 0..=edges.len() {
        let mut changed = false;
        for edge in edges {
            let Some(prefix) = bounds.get(&edge.source) else {
                continue;
            };
            let Some(upper) = prefix.checked_add(edge.upper) else {
                return HashMap::new();
            };
            if bounds.get(&edge.target).is_none_or(|&best| upper < best) {
                bounds.insert(edge.target, upper);
                changed = true;
            }
        }
        if !changed {
            return bounds;
        }
    }
    HashMap::new()
}
