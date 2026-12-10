use super::Arithmetic;

/// A checked word equals `residue` plus an integer multiple of `step`.
/// Step zero denotes a single value and step one permits every word.
#[derive(Clone, Copy)]
pub(super) struct Residue {
    step: u16,
    residue: u16,
}

impl Residue {
    pub(super) const ANY: Self = Self {
        step: 1,
        residue: 0,
    };

    pub(super) fn literal(value: u16) -> Self {
        Self {
            step: 0,
            residue: value,
        }
    }

    fn normalize(step: u64, value: i64) -> Self {
        match u16::try_from(step) {
            Ok(0) => u16::try_from(value).map_or(Self::ANY, Self::literal),
            Ok(step) => Self {
                step,
                residue: value.rem_euclid(i64::from(step)) as u16,
            },
            Err(_) => Self::ANY,
        }
    }

    pub(super) fn allows(self, value: u64) -> bool {
        let residue = u64::from(self.residue);
        if self.step == 0 {
            value == residue
        } else {
            value % u64::from(self.step) == residue
        }
    }

    pub(super) fn arithmetic(self, op: Arithmetic, right: Self, alias_delta: Option<i64>) -> Self {
        let (a, b) = (u64::from(self.step), u64::from(right.step));
        let (x, y) = (u64::from(self.residue), u64::from(right.residue));
        let (step, value) = match op {
            Arithmetic::Add => {
                // If the right word equals the left plus a fixed offset,
                // the sum is twice the left word plus that offset.
                if let Some(base) = alias_delta
                    .and_then(|delta| (2 * x as i64).checked_add(delta))
                    .filter(|_| u16::try_from(2 * a).is_ok())
                {
                    return Self::normalize(2 * a, base);
                }
                (gcd(a, b), (x + y) as i64)
            }
            Arithmetic::Subtract => (gcd(a, b), x as i64 - y as i64),
            Arithmetic::Multiply => {
                // (x + a*i)(y + b*j) differs from x*y by a multiple
                // of the common divisor of a*y, b*x and a*b.
                (gcd(gcd(a * y, b * x), a * b), (x * y) as i64)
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
