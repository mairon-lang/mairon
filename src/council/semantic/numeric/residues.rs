use super::Arithmetic;

/// A checked number equals `residue` plus an integer multiple of `step`.
/// Step zero denotes a single value and step one permits every number.
#[derive(Clone, Copy)]
pub(super) struct Residue {
    step: u64,
    residue: i128,
}

impl Residue {
    pub(super) const ANY: Self = Self {
        step: 1,
        residue: 0,
    };

    pub(super) fn literal(value: i128) -> Self {
        Self {
            step: 0,
            residue: value,
        }
    }

    fn normalize(step: u64, value: i128) -> Self {
        if step == 0 {
            Self::literal(value)
        } else {
            Self {
                step,
                residue: value.rem_euclid(i128::from(step)),
            }
        }
    }

    pub(super) fn allows(self, value: i128) -> bool {
        if self.step == 0 {
            value == self.residue
        } else {
            value.rem_euclid(i128::from(self.step)) == self.residue
        }
    }

    pub(super) fn negate(self) -> Self {
        match self.residue.checked_neg() {
            Some(neg) => Self::normalize(self.step, neg),
            None => Self::ANY,
        }
    }

    pub(super) fn arithmetic(self, op: Arithmetic, right: Self, alias_delta: Option<i64>) -> Self {
        let (a, b) = (self.step, right.step);
        let (x, y) = (self.residue, right.residue);
        let (step, value) = match op {
            Arithmetic::Add => {
                if let Some(base) = alias_delta
                    .and_then(|delta| x.checked_mul(2)?.checked_add(i128::from(delta)))
                    .filter(|_| a.checked_mul(2).is_some())
                {
                    return Self::normalize(a * 2, base);
                }
                let Some(sum) = x.checked_add(y) else {
                    return Self::ANY;
                };
                (gcd(a, b), sum)
            }
            Arithmetic::Subtract => {
                let Some(diff) = x.checked_sub(y) else {
                    return Self::ANY;
                };
                (gcd(a, b), diff)
            }
            Arithmetic::Multiply => {
                let Some(ay) = u64::try_from(i128::from(a).checked_mul(y.abs()).unwrap_or(-1)).ok()
                else {
                    return Self::ANY;
                };
                let Some(bx) = u64::try_from(i128::from(b).checked_mul(x.abs()).unwrap_or(-1)).ok()
                else {
                    return Self::ANY;
                };
                let Some(ab) = a.checked_mul(b) else {
                    return Self::ANY;
                };
                let Some(prod) = x.checked_mul(y) else {
                    return Self::ANY;
                };
                (gcd(gcd(ay, bx), ab), prod)
            }
            Arithmetic::Divide | Arithmetic::Remainder => return Self::ANY,
        };
        Self::normalize(step, value)
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
