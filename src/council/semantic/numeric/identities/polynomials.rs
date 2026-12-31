use super::Origin;
use std::collections::BTreeMap;

// Bound both Cartesian expansion work and each retained factor list.
const MAX_MONOMIALS: usize = 16;
const MAX_FACTORS: usize = 16;

/// A sum of integer coefficients times sorted products of word origins.
/// Empty factors denote a constant and zero coefficients are omitted.
#[derive(Clone, Default, Eq, Hash, PartialEq)]
pub(in super::super) struct Polynomial(BTreeMap<Box<[Origin]>, i64>);

impl Polynomial {
    pub(super) fn atom(origin: Option<Origin>) -> Self {
        let mut polynomial = Self::default();
        if let Some(origin) = origin {
            polynomial.0.insert(Box::new([origin]), 1);
        }
        polynomial
    }

    pub(super) fn shift(mut self, delta: i64) -> Option<Self> {
        self.accumulate(Box::new([]), delta)?;
        Some(self)
    }

    pub(super) fn add(mut self, right: Self) -> Option<Self> {
        for (factors, coefficient) in right.0 {
            self.accumulate(factors, coefficient)?;
        }

        Some(self)
    }

    pub(super) fn subtract(mut self, right: Self) -> Option<Self> {
        for (factors, coefficient) in right.0 {
            self.accumulate(factors, coefficient.checked_neg()?)?;
        }
        Some(self)
    }

    pub(super) fn upper(mut self, strict: bool) -> Option<(Self, i64)> {
        let constant = self.0.remove(&[][..]).unwrap_or(0);
        let limit = constant.checked_neg()?.checked_sub(i64::from(strict))?;
        Some((self, limit))
    }

    pub(super) fn multiply(&self, right: &Self) -> Option<Self> {
        if self.0.len() * right.0.len() > MAX_MONOMIALS {
            return None;
        }
        let mut product = Self::default();
        for (left, a) in &self.0 {
            for (right, b) in &right.0 {
                if left.len() + right.len() > MAX_FACTORS {
                    return None;
                }
                let mut factors = Vec::with_capacity(left.len() + right.len());
                factors.extend_from_slice(left);
                factors.extend_from_slice(right);
                factors.sort_unstable();
                product.accumulate(factors.into_boxed_slice(), a.checked_mul(*b)?)?;
            }
        }
        Some(product)
    }

    pub(super) fn exact_quotient(mut self, divisor: i64) -> Option<Self> {
        if divisor <= 0 {
            return None;
        }
        for coefficient in self.0.values_mut() {
            if *coefficient % divisor != 0 {
                return None;
            }
            *coefficient /= divisor;
        }
        Some(self)
    }

    pub(super) fn as_offset(&self) -> Option<super::Offset> {
        let mut terms = self.0.iter();
        let (first, constant) = match terms.next() {
            Some((factors, &coefficient)) if factors.is_empty() => (terms.next(), coefficient),
            first => (first, 0),
        };
        let origin = match first {
            None => None,
            Some((factors, 1)) if terms.next().is_none() => {
                let [origin] = factors.as_ref() else {
                    return None;
                };
                Some(*origin)
            }
            _ => return None,
        };
        Some(super::Offset {
            origin,
            delta: constant,
        })
    }

    fn accumulate(&mut self, factors: Box<[Origin]>, coefficient: i64) -> Option<()> {
        let previous = self.0.get(&factors).copied().unwrap_or(0);
        let coefficient = previous.checked_add(coefficient)?;
        if coefficient == 0 {
            self.0.remove(&factors);
        } else {
            self.0.insert(factors, coefficient);
        }
        (self.0.len() <= MAX_MONOMIALS).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comparison_normalization_rejects_unrepresentable_bounds() {
        let min = Polynomial::default().shift(i64::MIN).unwrap();
        assert!(min.clone().upper(false).is_none());
        assert!(Polynomial::default().subtract(min).is_none());
        let max = Polynomial::default().shift(i64::MAX).unwrap();
        assert_eq!(max.upper(true).unwrap().1, i64::MIN);
    }

    #[test]
    fn polynomial_expansion_drops_unrepresentable_coefficients_and_terms() {
        let max = Polynomial::default().shift(i64::MAX).unwrap();
        assert!(max.clone().shift(1).is_none());
        assert!(max
            .multiply(&Polynomial::default().shift(2).unwrap())
            .is_none());

        let mut sum = Polynomial::default();
        for id in 0..MAX_MONOMIALS {
            sum = sum.add(Polynomial::atom(Some(Origin::Local(id)))).unwrap();
        }
        assert!(sum.multiply(&sum).is_none());
        assert!(sum
            .add(Polynomial::atom(Some(Origin::Local(MAX_MONOMIALS))))
            .is_none());

        let atom = Polynomial::atom(Some(Origin::Local(0)));
        let mut power = atom.clone();
        for _ in 1..MAX_FACTORS {
            power = power.multiply(&atom).unwrap();
        }
        assert!(power.multiply(&atom).is_none());
    }
}
