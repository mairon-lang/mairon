//! Independently verify finite parameter bounds, arithmetic/negation definedness,
//! intermediate representability, and inferred return bounds for every function
//! in topological call order.
use super::{Block, ContractSite, Exit, Expr, Function, Obligations, Result, Scalar, Table};
use crate::{
    check::native::{
        compare_strategy, Arithmetic, Bounds, Comparison, IntRep, NumFamily, Signature,
    },
    council::interval::{Domain, Exclusions, Range, ValueFacts},
};
use std::collections::HashMap;

// Each request represents an entire product of possible inputs at a call.
// Named parameters always use their full contract. The wire program already
// contains the call edges and expressions: no trusted interval hints needed.
type Request = (usize, Vec<Bounds>);

fn widen<K: std::hash::Hash + Eq>(map: &mut HashMap<K, Bounds>, key: K, r: Range) -> Result<()> {
    let b = map.entry(key).or_insert(r.bounds());
    *b = Range::from_bounds(*b).join(r).bounds();
    IntRep::for_bounds(*b).ok_or("combined domains exceed supported representation")?;
    Ok(())
}

pub(super) struct VerifiedDomains {
    pub(super) operations: super::VerifiedOperations,
    pub(super) param_bounds: HashMap<(usize, usize), Bounds>,
    pub(super) return_bounds: HashMap<usize, Bounds>,
    pub(super) joined_bounds: HashMap<usize, Bounds>,
    pub(super) loop_exits: HashMap<(usize, usize), crate::council::interval::LoopDomain>,
}

struct Checker<'a> {
    operations: std::cell::RefCell<super::VerifiedOperations>,
    fuel: std::cell::Cell<usize>,
    pending: std::cell::RefCell<Option<Request>>,
    summaries: HashMap<Request, Option<Range>>,
    products: &'a crate::council::interface::Products,
    table: &'a Table<'a>,
    obligations: &'a Obligations<'a>,
    return_bounds: HashMap<usize, Bounds>,
    joined_bounds: HashMap<usize, Bounds>,
    loop_exits: HashMap<(usize, usize), crate::council::interval::LoopDomain>,
    binding_types: &'a HashMap<usize, Signature>,
}

#[derive(Clone, Copy)]
struct Word<'a> {
    family: NumFamily,
    range: Range,
    contract: Option<&'a Domain>,
    excluded: Exclusions,
}

impl Word<'_> {
    fn new(family: NumFamily, range: Range) -> Self {
        Self {
            family,
            range,
            contract: None,
            excluded: Exclusions::default(),
        }
    }

    fn permits(self, value: i128) -> bool {
        self.range.bounds().contains_value(value)
            && !self.excluded.contains(value)
            && self.contract.is_none_or(|domain| domain.permits(value))
    }
}

type Locals<'a> = ValueFacts<Word<'a>>;

pub(super) fn verify(
    functions: &[Function],
    table: &Table,
    obligations: &Obligations,
    call_depths: &HashMap<usize, (usize, usize)>,
    binding_types: &HashMap<usize, Signature>,
    products: &crate::council::interface::Products,
) -> Result<VerifiedDomains> {
    let mut order: Vec<&Function> = functions.iter().collect();
    order.sort_unstable_by_key(|f| call_depths[&f.id].0);

    let mut checker = Checker {
        operations: Default::default(),
        fuel: std::cell::Cell::new(super::MAX_PROOF),
        pending: Default::default(),
        summaries: HashMap::new(),
        products,
        table,
        obligations,
        return_bounds: HashMap::new(),
        joined_bounds: HashMap::new(),
        loop_exits: HashMap::new(),
        binding_types,
    };
    let mut param_bounds = HashMap::new();

    let mut work: Vec<Request> = order
        .into_iter()
        .rev()
        .filter(|f| {
            !products.reads.contains_key(&f.id)
                && !f
                    .parameters
                    .iter()
                    .any(|(_, ty)| matches!(ty, Signature::Num(_)))
        })
        .map(|f| (f.id, vec![]))
        .collect();
    let mut fuel = super::MAX_PROOF;
    let mut checked = std::collections::HashSet::new();
    while let Some(request) = work.pop() {
        let f = table[&request.0];
        fuel = fuel
            .checked_sub(1 + f.parameters.len() + f.body.bindings.len())
            .ok_or("calling context replay budget exhausted")?;
        let mut coordinates = request.1.iter();
        let mut locals = Locals::default();
        for &(id, ty) in &f.parameters {
            if let Scalar::Num(family) = ty.scalar() {
                let contract = checker
                    .obligations
                    .get(&(f.id, ContractSite::Parameter(id)))
                    .map(|o| o.domain);
                let range = match (ty, contract) {
                    (Signature::Num(_), None) => {
                        Range::from_bounds(*coordinates.next().ok_or("missing input coordinate")?)
                    }
                    (Signature::Refined(..), Some(d)) => d.range,
                    _ => return Err("invalid parameter contract".into()),
                };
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
                        contract,
                        ..Word::new(family, range)
                    },
                );
                widen(&mut param_bounds, (f.id, id), range)?;
            }
        }
        let mut inferred_return: Option<Range> = None;
        if coordinates.next().is_some() {
            return Err("extra input coordinate".into());
        }
        let result = checker.block(
            &f.body,
            f.id,
            f.result.family(),
            &mut locals,
            &mut inferred_return,
        );
        // Suspend at an unsummarized edge. The acyclic graph was checked
        // before range replay. Never assume a pending summary, even briefly.
        if let Some(child) = checker.pending.take() {
            work.push(request);
            work.push(child);
            continue;
        }
        result?;
        if !checked.insert(f.id) && f.body.cyclic() {
            return Err("multiple input domains require a common inductive proof".into());
        }
        checker.summaries.insert(request, inferred_return);
        // Every reachable Return above must supply all numeric fields.
        // No update means there was no reachable return at all.
        if let Some(fields) = products.outputs.get(&f.id) {
            for slot in fields {
                if let Some(family) = table[slot].result.family() {
                    checker
                        .return_bounds
                        .entry(*slot)
                        .or_insert_with(|| Range::uninhabited_output(family).bounds());
                }
            }
        }
        if let Some(family) = f.result.family() {
            if inferred_return.is_none() && f.body.cyclic() {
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
            widen(&mut checker.return_bounds, f.id, ret)?;
        }
    }
    if functions
        .iter()
        .any(|f| !products.reads.contains_key(&f.id) && !checked.contains(&f.id))
    {
        return Err("incomplete calling context coverage for public function".into());
    }
    Ok(VerifiedDomains {
        operations: checker.operations.into_inner(),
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
        self.fuel.set(
            self.fuel
                .get()
                .checked_sub(1)
                .ok_or("expression replay budget exhausted")?,
        );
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
                let nonnegative = matches!((op, a.as_ref(), b.as_ref()),
                    (Arithmetic::Subtract, Expr::Local(x), Expr::Local(y)) if locals.ordered(*y, *x));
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
                let res = if nonnegative {
                    a.range.subtract(b.range, 0..=i128::MAX, a.family)
                } else {
                    a.range
                        .arithmetic_with_exclusion(*op, b.range, a.family, !b.permits(0))
                }
                .ok_or("cannot prove public arithmetic is defined across the input domain")?;
                // Equal trees can occur in several paths. Combine their
                // proven results only after checking each path separately.
                let mut operations = self.operations.borrow_mut();
                if matches!(op, Arithmetic::Divide | Arithmetic::Remainder) {
                    widen(&mut operations.divisors, e.clone(), b.range)?;
                }
                widen(&mut operations.results, e.clone(), res)?;
                Some(Word::new(a.family, res))
            }
            Expr::Call(id, _, args) => {
                let f = self.table[id];
                let mut row = vec![];
                for ((param, sig), arg) in f.parameters.iter().zip(args) {
                    let value = self.expr(arg, locals, sig.family())?;
                    if let Signature::Num(family) = sig {
                        let word = value
                            .filter(|w| w.family == *family)
                            .ok_or("missing argument domain or mismatched numerical family")?;
                        row.push(word.range.bounds());
                    }
                    self.require(*id, ContractSite::Parameter(*param), value)?;
                }
                if !row.is_empty() {
                    if self.products.reads.contains_key(id) {
                        return Err("inferred parameters on aggregate reader".into());
                    }
                    let request = (*id, row);
                    let Some(summary) = self.summaries.get(&request) else {
                        self.pending.replace(Some(request));
                        return Err("missing calling context summary".into());
                    };
                    if let Some(family) = f.result.family() {
                        return Ok(Some(Word {
                            contract: self
                                .obligations
                                .get(&(*id, ContractSite::Return))
                                .map(|o| o.domain),
                            ..Word::new(family, summary.ok_or("no verified numerical return")?)
                        }));
                    }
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
            if let Exit::When {
                condition: Expr::Compare(op, a, b),
                ..
            } = branch
            {
                if let (Expr::Local(x), Expr::Local(y)) = (a.as_ref(), b.as_ref()) {
                    match if taken { *op } else { op.negated() } {
                        Comparison::Less | Comparison::LessEqual => arm_locals.order(*x, *y),
                        Comparison::Greater | Comparison::GreaterEqual => arm_locals.order(*y, *x),
                        Comparison::Equal => {
                            arm_locals.order(*x, *y);
                            arm_locals.order(*y, *x);
                        }
                        Comparison::Unequal => {}
                    }
                }
            }
            if let Some((id, op, k, original)) = narrowed {
                let Some(range) = original.range.branch(op, k, taken) else {
                    continue;
                };
                let comparison = if taken { op } else { op.negated() };
                let mut excluded = original.excluded;
                if comparison == Comparison::Unequal {
                    excluded.insert(k);
                }
                if let Some((other, r)) = arm_locals.complement(id, range) {
                    if let Some(w) = arm_locals.get_mut(&other) {
                        w.range = r;
                    }
                }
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
            let site = ContractSite::Binding(*id);
            let mut checked = r;
            if self.obligations.contains_key(&(function, site)) {
                if let (Some(word), Some(range)) = (&mut checked, locals.conserved(expr)) {
                    word.range = range;
                }
            }
            self.require(function, site, checked)?;
            if let Some(r) = r {
                locals.computed(*id, expr, r);
            }
        }
        match &b.exit {
            Exit::Loop {
                site,
                proof,
                condition,
                body,
                next,
                carried,
            } => {
                let domains = crate::council::induction::verify(
                    condition,
                    body,
                    carried,
                    proof,
                    |id| locals.get(&id).map(|w| (w.range, w.family)),
                    &|id| super::callee(self.table, id),
                )
                .ok_or("unproved inductive domains")?;
                let mut invariant = locals.clone();
                for (u, d) in domains {
                    let x = *locals.get(&u.input).ok_or("missing carried input")?;
                    invariant.header(
                        u.input,
                        Word::new(x.family, Range::from_bounds(d.iteration)),
                        *site,
                        x.range,
                        d,
                    );
                    self.loop_exits.insert((*site, u.output), d);
                    locals.define(
                        u.output,
                        None,
                        Word::new(x.family, Range::from_bounds(d.exit)),
                    );
                }
                self.expr(condition, &invariant, None)?;
                if let Some((id, Comparison::Unequal, 0)) = condition.narrow() {
                    if let Some(word) = invariant.get_mut(&id) {
                        word.excluded.insert(0);
                    }
                }
                if !self.block(body, function, ret_family, &mut invariant, inferred_return)? {
                    return Err("invalid backedge".into());
                }
                return self.block(next, function, ret_family, locals, inferred_return);
            }
            Exit::Unreachable => return Ok(false),
            Exit::Transfer { .. } => return Ok(false),
            Exit::Resume => return Ok(true),
            Exit::Join {
                branch,
                joins,
                next,
            } => {
                let mut edges =
                    self.branch(branch, function, ret_family, locals, inferred_return)?;
                if let (Some(join), Some((id, op, 0))) = (joins.first(), branch.narrow()) {
                    if matches!(op, Comparison::Equal | Comparison::Unequal) {
                        let zero_arm = usize::from(op == Comparison::Unequal);
                        let excluded = match locals.get(&id) {
                            Some(w) if !w.permits(0) => Some(zero_arm),
                            Some(w) if w.range.singleton() == Some(0) => Some(1 - zero_arm),
                            _ => None,
                        };
                        self.operations
                            .borrow_mut()
                            .excluded_edges
                            .entry((function, join.version))
                            .and_modify(|prior| {
                                if *prior != excluded {
                                    *prior = None;
                                }
                            })
                            .or_insert(excluded);
                        if let Some(index) = excluded {
                            edges[index] = None;
                        }
                    }
                }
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
                    [Some(a), Some(b)] => locals.join_refinements(a, b, |w, x, y| {
                        w.excluded.zero = !x.permits(0) && !y.permits(0);
                    }),
                }
                for join in joins {
                    let Some(family) = self.binding_types[&join.version].family() else {
                        continue;
                    };
                    let site = ContractSite::Binding(join.version);
                    let mut joined: Option<Range> = None;
                    let mut nonzero = true;
                    for (edge, incoming) in edges.iter().zip(join.incoming) {
                        let Some(edge) = edge else { continue };
                        let word = incoming
                            .and_then(|id| edge.get(&id))
                            .copied()
                            .ok_or("missing independent public join bounds")?;
                        self.require(function, site, Some(word))?;
                        nonzero &= !word.permits(0);
                        joined = Some(joined.map_or(word.range, |range| range.join(word.range)));
                    }
                    let range = joined
                        .filter(|range| range.fits_native())
                        .ok_or("joined public range exceeds supported native representation")?;
                    widen(&mut self.joined_bounds, join.version, range)?;
                    locals.define(
                        join.version,
                        None,
                        Word {
                            excluded: Exclusions::with_zero(nonzero),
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
                if let Some(slots) = self.products.outputs.get(&function) {
                    let start = b
                        .bindings
                        .len()
                        .checked_sub(slots.len())
                        .ok_or("incomplete aggregate return")?;
                    for (&slot, (id, _)) in slots.iter().zip(&b.bindings[start..]) {
                        let sig = self.table[&slot].result;
                        if self.binding_types[id].scalar() != sig.scalar() {
                            return Err("result field signature mismatch".into());
                        }
                        if sig.family().is_some() {
                            let word = *locals.get(id).ok_or("missing result field bound")?;
                            self.require(slot, ContractSite::Return, Some(word))?;
                            let range = self
                                .return_bounds
                                .get(&slot)
                                .map_or(word.range, |b| Range::from_bounds(*b).join(word.range));
                            if !range.fits_native() {
                                return Err("aggregate field exceeds native bounds".into());
                            }
                            self.return_bounds.insert(slot, range.bounds());
                        }
                    }
                }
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
