//! Small checked linear implication kernel. Atoms are immutable argument
//! coordinates, never names of mutable storage. All arithmetic is partial.
use super::structure::Proposition;
use super::structure::Proposition::*;
use std::collections::BTreeMap;

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Form(i128, BTreeMap<usize, i128>);
impl Form {
    pub fn arg(i: usize) -> Self {
        Self(0, [(i, 1)].into())
    }
    pub fn literal(n: i128) -> Self {
        Self(n, BTreeMap::new())
    }
    pub fn combine(&self, op: &str, b: &Self) -> Option<Self> {
        let sign = match op {
            "+" => 1,
            "-" => -1,
            _ => return None,
        };
        let mut r = self.clone();
        r.0 = r.0.checked_add(b.0.checked_mul(sign)?)?;
        for (&i, &k) in &b.1 {
            let x = r.1.entry(i).or_default();
            *x = x.checked_add(k.checked_mul(sign)?)?;
            if *x == 0 {
                r.1.remove(&i);
            }
        }
        Some(r)
    }
    fn of(p: &Proposition) -> Option<Self> {
        match p {
            Input(i) => Some(Self::arg(*i)),
            Literal(n) => Some(Self::literal(*n)),
            Negative(x) => Self::default().combine("-", &Self::of(x)?),
            Binary(op, a, b) => Self::of(a)?.combine(op, &Self::of(b)?),
        }
    }
}
#[derive(Default, Clone)]
pub(crate) struct Context {
    equal: Vec<Form>,
    nonnegative: Vec<Form>,
}
impl Context {
    pub fn assume(&mut self, p: &Proposition) {
        if let Binary(op, a, b) = p {
            if let (Some(x), Some(y)) = (Form::of(a), Form::of(b)) {
                self.condition(&x, op, &y, true)
            }
        }
    }
    pub fn condition(&mut self, x: &Form, op: &str, y: &Form, taken: bool) {
        let Some(z) = x.combine("-", y) else { return };
        match (op, taken) {
            ("==", true) | ("!=", false) => self.equal.push(z),
            (">" | ">=", true) | ("<" | "<=", false) => self.nonnegative.push(z),
            ("<" | "<=", true) | (">" | ">=", false) => {
                if let Some(v) = y.combine("-", x) {
                    self.nonnegative.push(v)
                }
            }
            _ => {}
        }
    }
    pub fn proves(&self, x: &Form, op: &str, y: &Form) -> bool {
        let Some(z) = x.combine("-", y) else {
            return false;
        };
        let direct = |r: &Form| match op {
            "==" => r == &Form::default(),
            ">=" => {
                self.nonnegative.contains(r)
                    || (r.0 >= 0
                        && r.1
                            .iter()
                            .all(|(&i, &k)| k > 0 && self.nonnegative.contains(&Form::arg(i))))
            }
            _ => false,
        };
        direct(&z)
            || self.equal.iter().any(|e| {
                ["-", "+"]
                    .iter()
                    .any(|op| z.combine(op, e).as_ref().is_some_and(direct))
            })
    }
    // The returned modulus is strictly greater than the mathematical
    // result. Hence Euclidean reduction preserves the source expression.
    pub fn modulus(&self, z: &Form) -> Option<i128> {
        if !self.proves(z, ">=", &Form::default()) {
            return None;
        }
        for e in &self.equal {
            let n = e.0.checked_abs()?;
            if n > 0 && n <= i64::MAX as i128 && self.proves(&Form::literal(n), ">=", z) {
                return n.checked_add(1);
            }
        }
        None
    }
    pub fn natural(&mut self, i: usize, max: i128) {
        self.nonnegative.push(Form::arg(i));
        if let Some(b) = Form::literal(max).combine("-", &Form::arg(i)) {
            self.nonnegative.push(b)
        }
    }
}
