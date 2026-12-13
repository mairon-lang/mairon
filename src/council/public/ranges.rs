//! Independently verify finite parameter bounds, arithmetic/negation definedness,
//! intermediate representability, and inferred return bounds for every function
//! in topological call order.
use super::{Block, ContractSite, Exit, Expr, Function, Obligations, Result, Scalar, Table};
use crate::{
    check::native::{compare_strategy, Bounds, Comparison, IntRep, NumFamily, Signature},
    council::interval::{Domain, Range, ValueFacts},
};
use std::collections::HashMap;

pub(super) struct VerifiedDomains {
    pub(super) param_bounds: HashMap<(usize, usize), Bounds>,
    pub(super) return_bounds: HashMap<usize, Bounds>,
    pub(super) joined_bounds: HashMap<usize, Bounds>,
    pub(super) loop_exits: HashMap<usize, Bounds>,
}

struct Checker<'a> {
    table: &'a Table<'a>,
    obligations: &'a Obligations<'a>,
    return_bounds: HashMap<usize, Bounds>,
    joined_bounds: HashMap<usize, Bounds>,
    loop_exits: HashMap<usize, Bounds>,
    binding_types: &'a HashMap<usize, Signature>,
}

#[derive(Clone, Copy)]
struct Word<'a> {
    family: NumFamily,
    range: Range,
    contract: Option<&'a Domain>,
    excluded: Option<i128>,
}

impl Word<'_> {
    fn new(family: NumFamily, range: Range) -> Self {
        Self {
            family,
            range,
            contract: None,
            excluded: None,
        }
    }

    fn permits(self, value: i128) -> bool {
        self.excluded != Some(value) && self.contract.is_none_or(|domain| domain.permits(value))
    }
}

type Locals<'a> = ValueFacts<Word<'a>>;

pub(super) fn verify(
    functions: &[Function],
    table: &Table,
    obligations: &Obligations,
    call_depths: &HashMap<usize, (usize, usize)>,
    binding_types: &HashMap<usize, Signature>,
) -> Result<VerifiedDomains> {
    let mut order: Vec<&Function> = functions.iter().collect();
    order.sort_unstable_by_key(|f| call_depths[&f.id].0);

    let mut checker = Checker {
        table,
        obligations,
        return_bounds: HashMap::new(),
        joined_bounds: HashMap::new(),
        loop_exits: HashMap::new(),
        binding_types,
    };
    let mut param_bounds = HashMap::new();

    for f in order {
        let mut locals = Locals::default();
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
                locals.define(
                    id,
                    None,
                    Word {
                        contract: Some(obligation.domain),
                        ..Word::new(family, range)
                    },
                );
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
            if inferred_return.is_none() && matches!(f.body.exit, Exit::Cycle { .. } | Exit::Repeat)
            {
                continue;
            }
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
        joined_bounds: checker.joined_bounds,
        loop_exits: checker.loop_exits,
    })
}

impl<'a> Checker<'a> {
    fn require(&self, id: usize, site: ContractSite, value: Option<Word<'_>>) -> Result<()> {
        if let Some(domain) = self.obligations.get(&(id, site)) {
            if !value.is_some_and(|word| {
                word.family == domain.domain.family
                    && domain
                        .domain
                        .contains_where(word.range, |k| word.permits(k))
            }) {
                let kind = match site {
                    ContractSite::Parameter(_) => "parameter",
                    ContractSite::Binding(_) => "binding",
                    ContractSite::Return => "return",
                };
                let version = match site {
                    ContractSite::Binding(id) => format!(" at value version {id}"),
                    _ => String::new(),
                };
                return Err(format!(
                    "cannot prove recorded {kind} refinement{version} across the input domain"
                ));
            }
        }
        Ok(())
    }

    fn expr(
        &self,
        e: &Expr,
        locals: &Locals<'a>,
        expected: Option<NumFamily>,
    ) -> Result<Option<Word<'a>>> {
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
                Some(Word::new(family, r))
            }
            Expr::Local(id) => locals.get(id).copied(),
            Expr::Bool(_) | Expr::Unit => None,
            Expr::Negate(inner) => {
                let word = self
                    .expr(inner, locals, Some(NumFamily::Integer))?
                    .ok_or("negation requires a whole-number operand")?;
                if word.family != NumFamily::Integer {
                    return Err("unary negation requires an integer operand".into());
                }
                let res = word
                    .range
                    .negate()
                    .ok_or("cannot prove negation fits supported 64-bit representation")?;
                Some(Word::new(NumFamily::Integer, res))
            }
            Expr::Compare(_, a, b) => {
                let hint = self.hint(a, locals).or_else(|| self.hint(b, locals));
                let la = self.expr(a, locals, hint)?;
                let lb = self.expr(b, locals, hint)?;
                if let (Some(a), Some(b)) = (la, lb) {
                    if a.family != b.family {
                        return Err("cannot mix natural and integer in comparison".into());
                    }
                    compare_strategy(a.range.bounds(), b.range.bounds()).ok_or(
                        "comparison operands exceed common 64-bit signed or unsigned range",
                    )?;
                }
                None
            }
            Expr::Binary(op, a, b) => {
                let hint = expected
                    .or_else(|| self.hint(a, locals))
                    .or_else(|| self.hint(b, locals));
                let a = self
                    .expr(a, locals, hint)?
                    .ok_or("arithmetic requires whole-number operands")?;
                let b = self
                    .expr(b, locals, hint)?
                    .ok_or("arithmetic requires whole-number operands")?;
                if a.family != b.family {
                    return Err("cannot mix natural and integer in arithmetic".into());
                }
                let res = a
                    .range
                    .arithmetic(*op, b.range, a.family)
                    .ok_or("cannot prove public arithmetic is defined across the input domain")?;
                Some(Word::new(a.family, res))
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
                        let bounds = self
                            .return_bounds
                            .get(id)
                            .ok_or("callee lacks established finite return bounds")?;
                        Some(Word {
                            contract: self
                                .obligations
                                .get(&(*id, ContractSite::Return))
                                .map(|o| o.domain),
                            ..Word::new(family, Range::from_bounds(*bounds))
                        })
                    }
                    None => None,
                }
            }
        })
    }

    fn hint(&self, e: &Expr, locals: &Locals) -> Option<NumFamily> {
        match e {
            Expr::Constant(n) if *n < 0 => Some(NumFamily::Integer),
            Expr::Constant(_) | Expr::Bool(_) | Expr::Unit | Expr::Compare(..) => None,
            Expr::Negate(_) => Some(NumFamily::Integer),
            Expr::Local(id) => locals.get(id).map(|word| word.family),
            Expr::Call(id, _, _) => self.table.get(id).and_then(|f| f.result.family()),
            Expr::Binary(_, a, b) => self.hint(a, locals).or_else(|| self.hint(b, locals)),
        }
    }

    fn branch(
        &mut self,
        branch: &Exit,
        function: usize,
        ret_family: Option<NumFamily>,
        locals: &Locals<'a>,
        inferred_return: &mut Option<Range>,
    ) -> Result<[Option<Locals<'a>>; 2]> {
        let arms = branch
            .arms()
            .ok_or("expected a conditional public region")?;
        if let Exit::When { condition, .. } = branch {
            self.expr(condition, locals, None)?;
        }
        let narrowed = if let Some((id, op, k)) = branch.narrow() {
            let original = *locals
                .get(&id)
                .ok_or("missing public word range for guard")?;
            if original.family == NumFamily::Natural && k < 0 {
                return Err("negative guard bound in natural comparison".into());
            }
            compare_strategy(original.range.bounds(), Bounds::singleton(k))
                .ok_or("guard comparison operands exceed common 64-bit signed or unsigned range")?;
            Some((id, op, k, original))
        } else {
            None
        };
        let mut edges = [None, None];
        for (index, arm) in arms.into_iter().enumerate() {
            let taken = index == 0;
            let mut arm_locals = locals.clone();
            if let Some((id, op, k, original)) = narrowed {
                let Some(range) = original.range.branch(op, k, taken) else {
                    continue;
                };
                let comparison = if taken { op } else { op.negated() };
                let excluded = if comparison == Comparison::Unequal {
                    Some(k)
                } else {
                    original.excluded
                };
                *arm_locals.get_mut(&id).unwrap() = Word {
                    range,
                    excluded,
                    ..original
                };
            }
            if self.block(arm, function, ret_family, &mut arm_locals, inferred_return)? {
                edges[index] = Some(arm_locals);
            }
        }
        Ok(edges)
    }

    fn block(
        &mut self,
        b: &Block,
        function: usize,
        ret_family: Option<NumFamily>,
        locals: &mut Locals<'a>,
        inferred_return: &mut Option<Range>,
    ) -> Result<bool> {
        for (id, expr) in &b.bindings {
            let r = self
                .expr(expr, locals, self.binding_types[id].family())
                .map_err(|error| {
                    if b.transitions.contains_key(id) {
                        format!("public binding value at version {id}: {error}")
                    } else {
                        error
                    }
                })?;
            self.require(function, ContractSite::Binding(*id), r)?;
            if let Some(r) = r {
                let source = if let Expr::Local(source) = expr {
                    Some(*source)
                } else {
                    None
                };
                locals.define(*id, source, r);
            }
        }
        match &b.exit {
            Exit::Loop {
                prefix,
                stop,
                condition,
                body,
                next,
            } => {
                use crate::council::interval::{Progress, Translation};
                let t = Translation::read(condition, body, *stop).ok_or("invalid loop")?;
                self.expr(condition, locals, None)?;
                let driver = *locals.get(&t.driver).ok_or("unknown loop driver")?;
                let limit = self
                    .expr(t.limit, locals, Some(driver.family))?
                    .ok_or("missing numerical limit")?;
                let progress = Progress::verify(driver.range, t.op, limit.range, t.step)
                    .ok_or("unproved loop progress")?;
                let mut invariant = locals.clone();
                for update in t.updates {
                    let x = *locals.get(&update.input).ok_or("missing initial range")?;
                    let controls = update.input == t.driver;
                    let (header, exit) = match update.delta {
                        Some(delta) => progress.bounds(x.range, delta, controls, x.family),
                        None => progress.accumulation(x.range, x.family),
                    }
                    .ok_or("unbounded loop state or invalid natural subtraction")?;
                    if controls {
                        compare_strategy(header.bounds(), limit.range.bounds())
                            .ok_or("invalid loop comparison width")?;
                    }
                    if let Some(stop) = stop.filter(|_| controls) {
                        if x.family == NumFamily::Natural && stop.bound < 0 {
                            return Err("negative natural stop".into());
                        }
                        compare_strategy(header.bounds(), Bounds::singleton(stop.bound))
                            .ok_or("invalid stop comparison")?;
                        if stop.returns() {
                            *inferred_return =
                                Some(inferred_return.map_or(header, |r| r.join(header)));
                        }
                    }
                    let exit = if stop.is_some_and(|s| !s.returns() && !s.skips()) {
                        header
                    } else {
                        exit
                    };
                    let word = Word::new(x.family, header);
                    self.require(function, ContractSite::Binding(update.output), Some(word))?;
                    invariant.define(update.output, None, word);
                    invariant.define(update.input, Some(update.output), word);
                    self.joined_bounds.insert(update.output, header.bounds());
                    self.loop_exits.insert(update.output, exit.bounds());
                    locals.define(update.output, None, Word::new(x.family, exit));
                }
                if let Some(work) = prefix {
                    if !self.block(work, function, ret_family, &mut invariant, inferred_return)? {
                        return Err("invalid iteration-local completion".into());
                    }
                }
                return self.block(next, function, ret_family, locals, inferred_return);
            }
            Exit::Cycle {
                input,
                output,
                invariant,
                body,
            } => {
                let mut header = locals.clone();
                if let Some(b) = invariant {
                    let x = *locals.get(input).ok_or("missing numeric cycle input")?;
                    let r = Range::from_bounds(*b);
                    if !r.fits_native()
                        || r.join(x.range) != r
                        || (x.family == NumFamily::Natural && r.0 < 0)
                    {
                        return Err("invalid cycle initialization".into());
                    }
                    header.define(*input, None, Word::new(x.family, r));
                }
                if !self.block(body, function, ret_family, &mut header, inferred_return)? {
                    return Err("invalid cyclic continuation".into());
                }
                if let Some(b) = invariant {
                    let r = Range::from_bounds(*b);
                    let back = header.get(output).ok_or("missing cycle output")?;
                    if r.join(back.range) != r {
                        return Err("cycle escapes inductive bounds".into());
                    }
                    self.joined_bounds.insert(*output, *b);
                }
                return Ok(false);
            }
            Exit::Repeat => return Ok(false),
            Exit::Resume => return Ok(true),
            Exit::Join {
                branch,
                joins,
                next,
            } => {
                let edges = self.branch(branch, function, ret_family, locals, inferred_return)?;
                if let Some(taken) = branch.terminating_literal_arm(joins, next) {
                    if edges[taken].is_some() {
                        return Err("unjustified unreachable numerical continuation".into());
                    }
                    return Ok(false);
                }
                match &edges {
                    // A returning arm can exhaust the numeric domain. Keep
                    // checking the emitted continuation with the unrefined
                    // outer facts when it needs no incoming assignments.
                    [None, None] if joins.is_empty() => (),
                    [None, None] => {
                        return Err("cannot establish domains for the public continuation".into())
                    }
                    [Some(edge), None] | [None, Some(edge)] => locals.retain_refinements(edge),
                    _ => {}
                }
                for join in joins {
                    let Some(family) = self.binding_types[&join.version].family() else {
                        continue;
                    };
                    let site = ContractSite::Binding(join.version);
                    let mut joined: Option<Range> = None;
                    for (edge, incoming) in edges.iter().zip(join.incoming) {
                        let Some(edge) = edge else { continue };
                        let word = incoming
                            .and_then(|id| edge.get(&id))
                            .copied()
                            .ok_or("missing independent public join bounds")?;
                        self.require(function, site, Some(word))?;
                        joined = Some(joined.map_or(word.range, |range| range.join(word.range)));
                    }
                    let range = joined
                        .filter(|range| range.fits_native())
                        .ok_or("joined public range exceeds supported native representation")?;
                    self.joined_bounds.insert(join.version, range.bounds());
                    locals.define(
                        join.version,
                        None,
                        Word {
                            contract: self
                                .obligations
                                .get(&(function, site))
                                .map(|obligation| obligation.domain),
                            ..Word::new(family, range)
                        },
                    );
                }
                return self.block(next, function, ret_family, locals, inferred_return);
            }
            Exit::Return(e) => {
                let res = self.expr(e, locals, ret_family)?;
                self.require(function, ContractSite::Return, res)?;
                if let Some(word) = res {
                    *inferred_return =
                        Some(inferred_return.map_or(word.range, |prev| prev.join(word.range)));
                }
            }
            branch => {
                self.branch(branch, function, ret_family, locals, inferred_return)?;
            }
        }
        Ok(false)
    }
}
