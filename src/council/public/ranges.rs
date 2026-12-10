//! Check recorded call and return contracts for every body in the acyclic program.
use super::{Block, ContractSite, Exit, Expr, Function, Obligations, Result, Scalar, Table};
use crate::council::interval::{Range, WORD};
use std::collections::HashMap;

struct Checker<'a> {
    table: &'a Table<'a>,
    obligations: &'a Obligations<'a>,
}

pub(super) fn verify(
    functions: &[Function],
    table: &Table,
    obligations: &Obligations,
) -> Result<()> {
    let checker = Checker { table, obligations };
    for f in functions {
        let mut locals = HashMap::new();
        for &(id, ty) in &f.parameters {
            if ty.scalar() == Scalar::Word {
                let range = checker
                    .obligations
                    .get(&(f.id, ContractSite::Parameter(id)))
                    .map_or(WORD, |o| o.domain.range);
                locals.insert(id, range);
            }
        }
        checker.block(&f.body, f.id, &mut locals)?;
    }
    Ok(())
}

impl Checker<'_> {
    fn require(&self, id: usize, site: ContractSite, r: Option<Range>) -> Result<()> {
        if let Some(domain) = self.obligations.get(&(id, site)) {
            if !r.is_some_and(|r| domain.domain.contains(r)) {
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

    fn expr(&self, e: &Expr, locals: &HashMap<usize, Range>) -> Result<Option<Range>> {
        Ok(match e {
            Expr::Constant(n) => Some(Range::literal(*n)),
            Expr::Local(id) => locals.get(id).copied(),
            Expr::Bool(_) => None,
            Expr::Compare(_, a, b) => {
                self.expr(a, locals)?;
                self.expr(b, locals)?;
                None
            }
            Expr::Binary(op, a, b) => {
                let a = self.expr(a, locals)?;
                let b = self.expr(b, locals)?;
                Some(
                    a.zip(b).and_then(|(a, b)| a.arithmetic(*op, b)).ok_or(
                        "cannot prove public arithmetic is defined across the input domain",
                    )?,
                )
            }
            Expr::Call(id, _, args) => {
                // Type replay has already resolved the callee and checked arity.
                let f = self.table[id];
                for ((param, _), arg) in f.parameters.iter().zip(args) {
                    self.require(
                        *id,
                        ContractSite::Parameter(*param),
                        self.expr(arg, locals)?,
                    )?;
                }
                (f.result.scalar() == Scalar::Word).then(|| {
                    self.obligations
                        .get(&(*id, ContractSite::Return))
                        .map_or(WORD, |o| o.domain.range)
                })
            }
        })
    }

    fn branches(
        &self,
        (id, op, k): (usize, crate::check::native::Comparison, u64),
        arms: [&Block; 2],
        function: usize,
        locals: &mut HashMap<usize, Range>,
    ) -> Result<()> {
        let original = *locals
            .get(&id)
            .ok_or("missing public word range for guard")?;
        for (arm, taken) in arms.into_iter().zip([true, false]) {
            if let Some(range) = original.branch(op, k, taken) {
                locals.insert(id, range);
                self.block(arm, function, locals)?;
            }
        }
        locals.insert(id, original);
        Ok(())
    }

    fn block(&self, b: &Block, function: usize, locals: &mut HashMap<usize, Range>) -> Result<()> {
        for (id, expr) in &b.bindings {
            if let Some(r) = self.expr(expr, locals)? {
                locals.insert(*id, r);
            }
        }
        match &b.exit {
            Exit::Return(e) => {
                self.require(function, ContractSite::Return, self.expr(e, locals)?)?
            }
            Exit::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => {
                self.branches((*local, *comparison, *bound), [yes, no], function, locals)?;
            }
            Exit::When { condition, yes, no } => {
                self.expr(condition, locals)?;
                if let Expr::Compare(op, a, b) = condition {
                    if let (Expr::Local(local), Expr::Constant(k)) = (&**a, &**b) {
                        self.branches((*local, *op, (*k).into()), [yes, no], function, locals)?;
                    } else if let (Expr::Constant(k), Expr::Local(local)) = (&**a, &**b) {
                        let flipped = match op {
                            crate::check::native::Comparison::Equal => {
                                crate::check::native::Comparison::Equal
                            }
                            crate::check::native::Comparison::Unequal => {
                                crate::check::native::Comparison::Unequal
                            }
                            crate::check::native::Comparison::Less => {
                                crate::check::native::Comparison::Greater
                            }
                            crate::check::native::Comparison::LessEqual => {
                                crate::check::native::Comparison::GreaterEqual
                            }
                            crate::check::native::Comparison::Greater => {
                                crate::check::native::Comparison::Less
                            }
                            crate::check::native::Comparison::GreaterEqual => {
                                crate::check::native::Comparison::LessEqual
                            }
                        };
                        self.branches((*local, flipped, (*k).into()), [yes, no], function, locals)?;
                    } else {
                        self.block(yes, function, locals)?;
                        self.block(no, function, locals)?;
                    }
                } else {
                    self.block(yes, function, locals)?;
                    self.block(no, function, locals)?;
                }
            }
        }
        for (id, _) in &b.bindings {
            locals.remove(id);
        }
        Ok(())
    }
}
