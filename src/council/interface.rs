//! Arithmetic definition of the one-word product ABI. Declaration traversal,
//! expression evaluation and individual projections are checked separately.
use crate::parser::Program;
pub(crate) struct Digit {
    pub low: i128,
    pub radix: i128,
    pub stride: i128,
}
pub(crate) struct Layout {
    pub digits: Vec<Digit>,
    pub family: &'static str,
    pub maximum: i128,
}
impl Layout {
    pub fn new(p: &Program, coordinates: &[&str]) -> Option<Self> {
        let mut family = None;
        let mut stride = 1i128;
        let mut digits = vec![];
        let width = 60usize.checked_div(coordinates.len()).unwrap_or(60).min(60);
        for &ty in coordinates {
            let (low, high) = if let Some(d) = p.composites.iter().find(|d| d.name.text == ty) {
                (0, i128::try_from(d.variants.len()).ok()? - 1)
            } else if ty == "bool" {
                (0, 1)
            } else if ty == "unit" {
                (0, 0)
            } else {
                let refinement = p.types.iter().find(|r| r.name.text == ty);
                let base = match refinement.map_or(ty, |r| r.base.text) {
                    "integer" => "integer",
                    "natural" => "natural",
                    _ => return None,
                };
                if family.replace(base).is_some_and(|f| f != base) {
                    return None;
                }
                if let Some(r) = refinement {
                    let range = super::interval::domain(r)?.range;
                    (range.0, range.1)
                } else if base == "integer" {
                    let n = 1i128.checked_shl(width.checked_sub(1)? as u32)?;
                    (-n, n - 1)
                } else {
                    (0, (1i128 << width) - 1)
                }
            };
            let radix = high.checked_sub(low)?.checked_add(1)?;
            if radix < 1 {
                return None;
            }
            digits.push(Digit { low, radix, stride });
            stride = stride.checked_mul(radix)?;
        }
        let family = family.unwrap_or("natural");
        let maximum = stride - 1;
        if maximum
            > if family == "natural" {
                u64::MAX as i128
            } else {
                i64::MAX as i128
            }
        {
            return None;
        }
        Some(Self {
            digits,
            family,
            maximum,
        })
    }
}
