use super::{Arithmetic, Comparison, NumFamily, Offset, Origin, Word};
use std::{collections::HashMap, rc::Rc};

mod polynomials;
use polynomials::Polynomial;

/// Each key denotes a constant-free expression over immutable origins.
#[derive(Clone, Default)]
pub(super) struct Bounds(HashMap<Rc<Polynomial>, i64>);

impl Bounds {
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn join(&mut self, other: &Self) {
        self.0.retain(|key, bound| {
            if let Some(&right) = other.0.get(key) {
                *bound = (*bound).max(right);
                true
            } else {
                false
            }
        });
    }

    pub(super) fn assume(&mut self, other: Self) {
        for (key, upper) in other.0 {
            self.0
                .entry(key)
                .and_modify(|k| *k = (*k).min(upper))
                .or_insert(upper);
        }
    }

    pub(super) fn implies(&self, goal: Self) -> bool {
        !goal.0.is_empty()
            && goal
                .0
                .iter()
                .all(|(key, limit)| self.0.get(key).is_some_and(|bound| bound <= limit))
    }
}

// Reusing a local can double the number of terms without adding much source.
// Keep expansion bounded and fall back to a binary identity at this limit.
const MAX_GROUP_TERMS: usize = 16;

#[derive(Eq, Hash, PartialEq)]
enum Identity {
    Binary(Arithmetic, Offset, Offset),
    Group {
        op: Arithmetic,
        terms: Box<[Offset]>,
        constant: i64,
    },
}

struct Entry {
    identity: Rc<Identity>,
    polynomial: Option<Rc<Polynomial>>,
}

#[derive(Default)]
pub(super) struct ArithmeticOrigins {
    ids: HashMap<Rc<Identity>, usize>,
    identities: Vec<Entry>,
    polynomial_ids: HashMap<Rc<Polynomial>, usize>,
}

impl ArithmeticOrigins {
    pub(super) fn comparison(&self, left: Word, op: Comparison, right: Word) -> Option<Bounds> {
        use Comparison::*;
        if left.family != NumFamily::Natural || right.family != left.family {
            return None;
        }
        let a = self.operand_polynomial(left.offset?)?;
        let b = self.operand_polynomial(right.offset?)?;
        let mut bounds = Bounds::default();
        for (lhs, rhs, cmp) in [(&a, &b, op), (&b, &a, op.swapped())] {
            if matches!(cmp, Less | LessEqual | Equal) {
                let (key, limit) = lhs.clone().subtract(rhs.clone())?.upper(cmp == Less)?;
                // A constant comparison needs no relational evidence.
                if key == Polynomial::default() {
                    return None;
                }
                bounds.0.insert(Rc::new(key), limit);
            }
        }
        Some(bounds)
    }

    pub(super) fn exact_division(
        &self,
        op: Arithmetic,
        left: Offset,
        right: Offset,
    ) -> Option<Offset> {
        if !matches!(op, Arithmetic::Divide | Arithmetic::Remainder) || right.origin.is_some() {
            return None;
        }
        let quotient = self.operand_polynomial(left)?.exact_quotient(right.delta)?;
        if matches!(op, Arithmetic::Remainder) {
            return Some(Offset {
                origin: None,
                delta: 0,
            });
        }
        quotient.as_offset().or_else(|| {
            self.polynomial_ids.get(&quotient).map(|&id| Offset {
                origin: Some(Origin::Arithmetic(id)),
                delta: 0,
            })
        })
    }

    pub(super) fn origin(&mut self, op: Arithmetic, left: Offset, right: Offset) -> Origin {
        let identity = if matches!(op, Arithmetic::Add | Arithmetic::Multiply) {
            self.group(op, left, right)
                .unwrap_or_else(|| Identity::Binary(op, left.min(right), left.max(right)))
        } else {
            Identity::Binary(op, left, right)
        };
        if let Some(&id) = self.ids.get(&identity) {
            return Origin::Arithmetic(id);
        }
        // A polynomial can equate different checked trees. Keep the existing
        // grouping identity as well, so grouping works even at expansion limits.
        let polynomial = self.polynomial(op, left, right);
        if let Some(id) = polynomial
            .as_ref()
            .and_then(|key| self.polynomial_ids.get(key))
            .copied()
        {
            self.ids.insert(Rc::new(identity), id);
            return Origin::Arithmetic(id);
        }
        let id = self.identities.len();
        let identity = Rc::new(identity);
        let polynomial = polynomial.map(|key| {
            let key = Rc::new(key);
            self.polynomial_ids.insert(Rc::clone(&key), id);
            key
        });
        self.identities.push(Entry {
            identity: Rc::clone(&identity),
            polynomial,
        });
        self.ids.insert(identity, id);
        Origin::Arithmetic(id)
    }

    fn polynomial(&self, op: Arithmetic, left: Offset, right: Offset) -> Option<Polynomial> {
        if !matches!(
            op,
            Arithmetic::Add | Arithmetic::Subtract | Arithmetic::Multiply
        ) {
            return None;
        }
        let lhs = self.operand_polynomial(left)?;
        let rhs = self.operand_polynomial(right)?;
        match op {
            Arithmetic::Add => lhs.add(rhs),
            Arithmetic::Subtract => lhs.subtract(rhs),
            Arithmetic::Multiply => lhs.multiply(&rhs),
            _ => None,
        }
    }

    fn operand_polynomial(&self, operand: Offset) -> Option<Polynomial> {
        let polynomial = match operand.origin {
            Some(Origin::Arithmetic(id)) => self.identities[id].polynomial.as_deref().cloned(),
            _ => None,
        };
        polynomial
            .unwrap_or_else(|| Polynomial::atom(operand.origin))
            .shift(operand.delta)
    }

    fn group(&self, op: Arithmetic, left: Offset, right: Offset) -> Option<Identity> {
        let mut terms = Vec::new();
        let mut constant = 0i64;
        for mut operand in [left, right] {
            if matches!(op, Arithmetic::Add) {
                constant = constant.checked_add(operand.delta)?;
                operand.delta = 0;
                if operand.origin.is_none() {
                    continue;
                }
            }
            if let Some((children, shift)) = self.children(op, operand) {
                if terms.len() + children.len() > MAX_GROUP_TERMS {
                    return None;
                }
                constant = constant.checked_add(shift)?;
                terms.extend_from_slice(children);
            } else {
                if terms.len() == MAX_GROUP_TERMS {
                    return None;
                }
                terms.push(operand);
            }
        }
        terms.sort_unstable();
        Some(Identity::Group {
            op,
            terms: terms.into_boxed_slice(),
            constant,
        })
    }

    fn children(&self, incoming: Arithmetic, operand: Offset) -> Option<(&[Offset], i64)> {
        let Offset {
            origin: Some(Origin::Arithmetic(id)),
            delta: 0,
        } = operand
        else {
            return None;
        };
        match self.identities[id].identity.as_ref() {
            Identity::Group {
                op,
                terms,
                constant,
            } if *op == incoming => Some((terms, *constant)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_subexpressions_stop_expanding_at_the_group_limit() {
        let mut table = ArithmeticOrigins::default();
        let mut operand = Offset {
            origin: Some(Origin::Local(1)),
            delta: 0,
        };
        let Origin::Arithmetic(mut id) = table.origin(Arithmetic::Add, operand, operand) else {
            unreachable!()
        };
        for _ in 1..MAX_GROUP_TERMS.ilog2() {
            operand.origin = Some(Origin::Arithmetic(id));
            let Origin::Arithmetic(next) = table.origin(Arithmetic::Add, operand, operand) else {
                unreachable!()
            };
            id = next;
        }
        assert!(
            matches!(table.identities[id].identity.as_ref(), Identity::Group { terms, .. } if terms.len() == MAX_GROUP_TERMS)
        );
        operand.origin = Some(Origin::Arithmetic(id));
        table.origin(Arithmetic::Add, operand, operand);
        assert!(matches!(
            table.identities.last().unwrap().identity.as_ref(),
            Identity::Binary(..)
        ));
    }
}
