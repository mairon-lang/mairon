//! Independently verify finite parameter bounds, arithmetic/negation definedness,
//! intermediate representability, and inferred return bounds for every function
//! in topological call order.
use super::{Block, ContractSite, Exit, Expr, Function, Obligations, Result, Scalar, Table};
use crate::{
    check::native::{compare_strategy, Bounds, Comparison, IntRep, NumFamily},
    council::interval::Range,
};
use std::collections::HashMap;

pub(super) struct VerifiedDomains {
    pub(super) param_bounds: HashMap<(usize, usize), Bounds>,
    pub(super) return_bounds: HashMap<usize, Bounds>,
}

struct Checker<'a> {
    table: &'a Table<'a>,
    obligations: &'a Obligations<'a>,
    return_bounds: HashMap<usize, Bounds>,
}

pub(super) fn verify(
    functions: &[Function],
    table: &Table,
    obligations: &Obligations,
    call_depths: &HashMap<usize, (usize, usize)>,
) -> Result<VerifiedDomains> {
    let mut order: Vec<&Function> = functions.iter().collect();
    order.sort_unstable_by_key(|f| call_depths[&f.id].0);

    let mut checker = Checker {
        table,
        obligations,
        return_bounds: HashMap::new(),
    };
    let mut param_bounds = HashMap::new();

    for f in order {
        let mut locals = HashMap::new();
        for &(id, ty) in &f.parameters {
            if let Scalar::Num(family) = ty.scalar() {
                let obligation = checker
                    .obligations
                    .get(&(f.id, ContractSite::Parameter(id)))
                    .ok_or("public parameter requires finite mathematical bounds")?;
                let range = obligation.domain.range;
                if family == NumFamily::Natural && range.0 < 0 {
                    return Err("natural parameter domain cannot include negative values".into());
                }
                if !range.fits_native() {
                    return Err("parameter bounds exceed supported 64-bit representation".into());
                }
                locals.insert(id, (family, range));
                param_bounds.insert((f.id, id), range.bounds());
            }
        }
        let mut inferred_return: Option<Range> = None;
        checker.block(
            &f.body,
            f.id,
            f.result.family(),
            &mut locals,
            &mut inferred_return,
        )?;
        if let Some(family) = f.result.family() {
            let ret = inferred_return
                .ok_or("cannot establish finite return bounds for public function")?;
            if family == NumFamily::Natural && ret.0 < 0 {
                return Err("natural return domain cannot include negative values".into());
            }
            if IntRep::for_bounds(ret.bounds()).is_none() {
                return Err("inferred return bounds exceed supported 64-bit representation".into());
            }
            // If the function declares a refined return contract, we already checked
            // every arm against it; use the tighter of inferred vs declared domain.
            checker.return_bounds.insert(f.id, ret.bounds());
        }
    }
    Ok(VerifiedDomains {
        param_bounds,
        return_bounds: checker.return_bounds,
    })
}

impl Checker<'_> {
    fn require(&self, id: usize, site: ContractSite, r: Option<(NumFamily, Range)>) -> Result<()> {
        if let Some(domain) = self.obligations.get(&(id, site)) {
            if !r.is_some_and(|(f, r)| f == domain.domain.family && domain.domain.contains(r)) {
                let kind = match site {
                    ContractSite::Parameter(_) => "parameter",
                    ContractSite::Return => "return",
                };
                return Err(format!(
                    "cannot prove recorded {kind} refinement across the input domain"
                ));
            }
        }
        Ok(())
    }

    fn expr(
        &self,
        e: &Expr,
        locals: &HashMap<usize, (NumFamily, Range)>,
        expected: Option<NumFamily>,
    ) -> Result<Option<(NumFamily, Range)>> {
        Ok(match e {
            Expr::Constant(n) => {
                let family = if *n < 0 {
                    NumFamily::Integer
                } else {
                    expected.unwrap_or(NumFamily::Natural)
                };
                if family == NumFamily::Natural && *n < 0 {
                    return Err("negative literal in natural context".into());
                }
                let r = Range::literal(*n);
                if !r.fits_native() {
                    return Err("literal exceeds supported 64-bit representation".into());
                }
                Some((family, r))
            }
            Expr::Local(id) => locals.get(id).copied(),
            Expr::Bool(_) => None,
            Expr::Negate(inner) => {
                let (f, r) = self
                    .expr(inner, locals, Some(NumFamily::Integer))?
                    .ok_or("negation requires a whole-number operand")?;
                if f != NumFamily::Integer {
                    return Err("unary negation requires an integer operand".into());
                }
                let res = r
                    .negate()
                    .ok_or("cannot prove negation fits supported 64-bit representation")?;
                Some((NumFamily::Integer, res))
            }
            Expr::Compare(_, a, b) => {
                let hint = self.hint(a, locals).or_else(|| self.hint(b, locals));
                let la = self.expr(a, locals, hint)?;
                let lb = self.expr(b, locals, hint)?;
                if let (Some((fa, ra)), Some((fb, rb))) = (la, lb) {
                    if fa != fb {
                        return Err("cannot mix natural and integer in comparison".into());
                    }
                    compare_strategy(ra.bounds(), rb.bounds()).ok_or(
                        "comparison operands exceed common 64-bit signed or unsigned range",
                    )?;
                }
                None
            }
            Expr::Binary(op, a, b) => {
                let hint = expected
                    .or_else(|| self.hint(a, locals))
                    .or_else(|| self.hint(b, locals));
                let (fa, ra) = self
                    .expr(a, locals, hint)?
                    .ok_or("arithmetic requires whole-number operands")?;
                let (fb, rb) = self
                    .expr(b, locals, hint)?
                    .ok_or("arithmetic requires whole-number operands")?;
                if fa != fb {
                    return Err("cannot mix natural and integer in arithmetic".into());
                }
                let res = ra
                    .arithmetic(*op, rb, fa)
                    .ok_or("cannot prove public arithmetic is defined across the input domain")?;
                Some((fa, res))
            }
            Expr::Call(id, _, args) => {
                let f = self.table[id];
                for ((param, sig), arg) in f.parameters.iter().zip(args) {
                    self.require(
                        *id,
                        ContractSite::Parameter(*param),
                        self.expr(arg, locals, sig.family())?,
                    )?;
                }
                match f.result.family() {
                    Some(family) => {
                        let range = if let Some(b) = self.return_bounds.get(id) {
                            Range::from_bounds(*b)
                        } else if let Some(o) = self.obligations.get(&(*id, ContractSite::Return)) {
                            o.domain.range
                        } else {
                            return Err("callee lacks established finite return bounds".into());
                        };
                        Some((family, range))
                    }
                    None => None,
                }
            }
        })
    }

    fn hint(&self, e: &Expr, locals: &HashMap<usize, (NumFamily, Range)>) -> Option<NumFamily> {
        match e {
            Expr::Constant(n) if *n < 0 => Some(NumFamily::Integer),
            Expr::Constant(_) | Expr::Bool(_) | Expr::Compare(..) => None,
            Expr::Negate(_) => Some(NumFamily::Integer),
            Expr::Local(id) => locals.get(id).map(|(f, _)| *f),
            Expr::Call(id, _, _) => self.table.get(id).and_then(|f| f.result.family()),
            Expr::Binary(_, a, b) => self.hint(a, locals).or_else(|| self.hint(b, locals)),
        }
    }

    fn branches(
        &self,
        (id, op, k): (usize, Comparison, i128),
        arms: [&Block; 2],
        function: usize,
        ret_family: Option<NumFamily>,
        locals: &mut HashMap<usize, (NumFamily, Range)>,
        inferred_return: &mut Option<Range>,
    ) -> Result<()> {
        let (family, original) = *locals
            .get(&id)
            .ok_or("missing public word range for guard")?;
        for (arm, taken) in arms.into_iter().zip([true, false]) {
            if let Some(range) = original.branch(op, k, taken) {
                locals.insert(id, (family, range));
                self.block(arm, function, ret_family, locals, inferred_return)?;
            }
        }
        if family == NumFamily::Natural && k < 0 {
            return Err("negative guard bound in natural comparison".into());
        }
        let bound_range = Range::literal(k);
        if !bound_range.fits_native() {
            return Err("guard bound exceeds supported 64-bit representation".into());
        }
        compare_strategy(original.bounds(), bound_range.bounds())
            .ok_or("guard comparison operands exceed common 64-bit signed or unsigned range")?;
        locals.insert(id, (family, original));
        Ok(())
    }

    fn block(
        &self,
        b: &Block,
        function: usize,
        ret_family: Option<NumFamily>,
        locals: &mut HashMap<usize, (NumFamily, Range)>,
        inferred_return: &mut Option<Range>,
    ) -> Result<()> {
        for (id, expr) in &b.bindings {
            if let Some(r) = self.expr(expr, locals, None)? {
                locals.insert(*id, r);
            }
        }
        match &b.exit {
            Exit::Return(e) => {
                let res = self.expr(e, locals, ret_family)?;
                self.require(function, ContractSite::Return, res)?;
                if let Some((_, r)) = res {
                    *inferred_return = Some(inferred_return.map_or(r, |prev| prev.join(r)));
                }
            }
            Exit::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => {
                self.branches(
                    (*local, *comparison, *bound),
                    [yes, no],
                    function,
                    ret_family,
                    locals,
                    inferred_return,
                )?;
            }
            Exit::When { condition, yes, no } => {
                self.expr(condition, locals, None)?;
                if let Expr::Compare(op, a, b) = condition {
                    if let (Expr::Local(local), Expr::Constant(k)) = (&**a, &**b) {
                        self.branches(
                            (*local, *op, *k),
                            [yes, no],
                            function,
                            ret_family,
                            locals,
                            inferred_return,
                        )?;
                    } else if let (Expr::Constant(k), Expr::Local(local)) = (&**a, &**b) {
                        let flipped = match op {
                            Comparison::Equal => Comparison::Equal,
                            Comparison::Unequal => Comparison::Unequal,
                            Comparison::Less => Comparison::Greater,
                            Comparison::LessEqual => Comparison::GreaterEqual,
                            Comparison::Greater => Comparison::Less,
                            Comparison::GreaterEqual => Comparison::LessEqual,
                        };
                        self.branches(
                            (*local, flipped, *k),
                            [yes, no],
                            function,
                            ret_family,
                            locals,
                            inferred_return,
                        )?;
                    } else {
                        self.block(yes, function, ret_family, locals, inferred_return)?;
                        self.block(no, function, ret_family, locals, inferred_return)?;
                    }
                } else {
                    self.block(yes, function, ret_family, locals, inferred_return)?;
                    self.block(no, function, ret_family, locals, inferred_return)?;
                }
            }
        }
        for (id, _) in &b.bindings {
            locals.remove(id);
        }
        Ok(())
    }
}
