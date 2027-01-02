//! Sufficient integer proofs over resolved source, including effectful
//! functions. Inconclusive ranges and comparisons keep their Forge obligations.
use crate::{
    check::{
        native::{Arithmetic, Comparison, IntRep, NumFamily},
        typed::{Body, Contract, End, Instruction, Term, TermKind, TypedProject},
        Type,
    },
    council::interval::{domain, Domain, Exclusions, Range, ValueFacts},
    lexer::Token,
    Diagnostic,
};
use std::collections::{HashMap, HashSet};

mod arrays;
mod cycles;
pub(crate) use cycles::{Cycle, Region};
mod identities;
mod relations;
mod residues;
use identities::ArithmeticOrigins;
use relations::Relations;
use residues::Residue;

#[derive(serde::Serialize)]
struct Obligation {
    function: usize,
    offset: usize,
    kind: &'static str,
}

/// True and false edges in source order. A returning or transferring arm
/// executes its body but contributes no incoming version to the continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BranchFlow {
    pub(crate) entered: [bool; 2],
    pub(crate) resumes: [bool; 2],
}

impl BranchFlow {
    pub(crate) fn continues(self) -> bool {
        self.resumes.contains(&true)
    }

    pub(crate) fn incoming(self, mut versions: [Option<usize>; 2]) -> [Option<usize>; 2] {
        for (version, resumes) in versions.iter_mut().zip(self.resumes) {
            if !resumes {
                *version = None;
            }
        }
        versions
    }
}

#[derive(Default, serde::Serialize)]
pub(crate) struct Coverage {
    #[serde(skip)]
    branches: HashMap<(usize, usize), BranchFlow>,
    #[serde(skip)]
    converged: bool,
    #[serde(skip)]
    pub(crate) cycles: HashMap<usize, Cycle>,
    #[serde(skip)]
    pub(crate) cycle_failures: HashMap<usize, &'static str>,
    #[serde(skip)]
    pub(crate) inputs: Inputs,
    #[serde(skip)]
    pub(crate) summaries: HashMap<usize, Returns>,
    #[serde(skip)]
    pub(crate) evidence: crate::check::native::Evidence,
    #[serde(skip)]
    pub(crate) loops: HashMap<(usize, usize), crate::council::interval::LoopDomain>,
    proved: Vec<Obligation>,
    forge_checked: Vec<Obligation>,
    trusted_returns: Vec<Obligation>,
    #[serde(skip)]
    inferred_returns: HashMap<usize, crate::check::native::Bounds>,
    #[serde(skip)]
    pub(crate) expr_bounds: HashMap<usize, crate::check::native::Bounds>,
    // Update site, changed field, preserved sibling. A missing observation on
    // any input row prevents exporting a partial hull to the source checker.
    #[serde(skip)]
    pub(crate) preserved_fields: HashMap<(usize, usize, usize), Option<Range>>,
    #[serde(skip)]
    pub(crate) version_bounds: HashMap<usize, crate::check::native::Bounds>,
    #[serde(skip)]
    unproved_binding: Option<Diagnostic>,
    #[serde(skip)]
    unproved_index: Option<(usize, usize)>,
}

fn join_bounds(map: &mut HashMap<usize, crate::check::native::Bounds>, key: usize, range: Range) {
    if !range.fits_native() {
        return;
    }
    let b = range.bounds();
    map.entry(key)
        .and_modify(|old| {
            old.lo = old.lo.min(b.lo);
            old.hi = old.hi.max(b.hi);
        })
        .or_insert(b);
}

impl Coverage {
    pub(crate) fn branch_flow(&self, function: usize, branch: &End<'_>) -> BranchFlow {
        if self.converged {
            if let Some(flow) = branch
                .guard_site()
                .and_then(|site| self.branches.get(&(function, site)))
            {
                return *flow;
            }
        }
        // No observation is not a proof of exclusion.
        BranchFlow {
            entered: [true; 2],
            resumes: [true; 2],
        }
    }

    pub(crate) fn require_complete(&self) -> Result<(), Diagnostic> {
        if let Some((offset, width)) = self.unproved_index {
            return Err(Diagnostic(
                offset,
                width,
                crate::Message {
                    code: "F1105",
                    category: "bounds",
                    details: None,
                    text: "Council cannot independently establish array index bounds".into(),
                },
            ));
        }
        if let Some(o) = self.forge_checked.first().or(self.trusted_returns.first()) {
            return Err(Diagnostic(
                o.offset,
                1,
                format!(
                    "Council cannot independently establish {} in array module",
                    o.kind
                )
                .into(),
            ));
        }
        Ok(())
    }

    pub(crate) fn inferred_returns(&self) -> &HashMap<usize, crate::check::native::Bounds> {
        &self.inferred_returns
    }

    pub(crate) fn require_binding_proofs(&mut self) -> Result<(), Diagnostic> {
        self.unproved_binding.take().map_or(Ok(()), Err)
    }
}

#[derive(Clone, Default)]
struct Locals {
    fields: HashMap<Offset, Range>,
    active: HashMap<usize, usize>,
    excluded_tags: HashMap<usize, HashSet<usize>>,
    words: ValueFacts<Word>,
    comparisons: HashMap<(Origin, Origin, i64), bool>,
    bounds: identities::Bounds,
}
impl Locals {
    fn restrict_field(&self, mut word: Word) -> Option<Word> {
        if let Some(r) = word.offset.and_then(|key| self.fields.get(&key)) {
            word.range = Range(word.range.0.max(r.0), word.range.1.min(r.1));
            if word.range.0 > word.range.1 {
                return None;
            }
        }
        Some(word)
    }
}
impl std::ops::Deref for Locals {
    type Target = ValueFacts<Word>;
    fn deref(&self) -> &Self::Target {
        &self.words
    }
}
impl std::ops::DerefMut for Locals {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.words
    }
}

impl Difference {
    fn key(self) -> Option<(Origin, Origin, i64)> {
        let (a, b) = self.origins;
        if a < b {
            Some((a, b, self.delta))
        } else {
            Some((b, a, self.delta.checked_neg()?))
        }
    }
}

#[derive(Clone, Copy)]
enum Guard {
    Known(bool),
    Field(Offset, Range, Comparison, i128),
    Literal(usize, Comparison, i128),
    Difference(Difference, Comparison),
}

/// A mathematical difference between two distinct word origins, adjusted by
/// a constant. Each operand has previously been checked as a word.
#[derive(Clone, Copy)]
struct Difference {
    origins: (Origin, Origin),
    delta: i64,
}

impl Difference {
    fn between(left: Word, right: Word) -> Option<Self> {
        let (left, right) = (left.offset?, right.offset?);
        let origins = (left.origin?, right.origin?);
        (origins.0 != origins.1).then_some(Self {
            origins,
            delta: left.delta.checked_sub(right.delta)?,
        })
    }
}

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Origin {
    Field(usize, usize),
    Element(usize),
    Header(usize, usize),
    Local(usize),
    Arithmetic(usize),
}

/// A checked word may also equal an immutable word origin plus an offset.
/// A missing origin denotes a constant. Without an offset, the word carries
/// only its range and residue.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Offset {
    origin: Option<Origin>,
    delta: i64,
}

impl Offset {
    fn arithmetic(self, op: Arithmetic, right: Self) -> Option<Self> {
        let origin = match (op, self.origin, right.origin) {
            (Arithmetic::Add, None, origin)
            | (Arithmetic::Add | Arithmetic::Subtract, origin, None) => origin,
            (Arithmetic::Subtract, left, right) if left == right => None,
            _ => return None,
        };
        let delta = match op {
            Arithmetic::Add => self.delta.checked_add(right.delta)?,
            Arithmetic::Subtract => self.delta.checked_sub(right.delta)?,
            _ => return None,
        };
        Some(Self { origin, delta })
    }
}

#[derive(Clone, Copy)]
struct Word {
    family: NumFamily,
    range: Range,
    offset: Option<Offset>,
    residue: Residue,
    contract: Option<usize>,
    excluded: Exclusions,
}

impl Word {
    fn ranged(family: NumFamily, range: Range) -> Self {
        Self {
            family,
            range,
            offset: None,
            residue: range.singleton().map_or(Residue::ANY, Residue::literal),
            contract: None,
            excluded: Default::default(),
        }
    }

    fn literal(family: NumFamily, value: i128) -> Self {
        Self {
            family,
            range: Range::literal(value),
            offset: i64::try_from(value).ok().map(|delta| Offset {
                origin: None,
                delta,
            }),
            residue: Residue::literal(value),
            contract: None,
            excluded: Default::default(),
        }
    }

    fn with_origin(mut self, origin: Origin) -> Self {
        self.offset.get_or_insert(Offset {
            origin: Some(origin),
            delta: 0,
        });
        self
    }

    fn negate(self) -> Option<Self> {
        if self.family != NumFamily::Integer {
            return None;
        }
        let range = self.range.negate()?;
        let offset = match self.offset {
            Some(Offset {
                origin: None,
                delta,
            }) => delta.checked_neg().map(|delta| Offset {
                origin: None,
                delta,
            }),
            _ => None,
        };
        Some(Self {
            family: NumFamily::Integer,
            range,
            offset,
            residue: range
                .singleton()
                .map_or_else(|| self.residue.negate(), Residue::literal),
            contract: None,
            excluded: Default::default(),
        })
    }

    fn arithmetic(self, op: Arithmetic, right: Self, relations: &mut Relations) -> Option<Self> {
        if self.family != right.family {
            return None;
        }
        let family = self.family;
        let offset = self
            .offset
            .and_then(|left| left.arithmetic(op, right.offset?));
        let range = match offset {
            Some(Offset {
                origin: None,
                delta,
            }) => {
                let v = i128::from(delta);
                if family == NumFamily::Natural && v < 0 {
                    return None;
                }
                let r = Range::literal(v);
                r.fits_native().then_some(r)?
            }
            _ if matches!(op, Arithmetic::Subtract) => {
                let bounds = Difference::between(self, right)
                    .map(|difference| relations.bounds(difference))
                    .unwrap_or(i128::MIN..=i128::MAX);
                self.range.subtract(right.range, bounds, family)?
            }
            _ => self.range.arithmetic_with_exclusion(
                op,
                right.range,
                family,
                right.excluded.zero,
            )?,
        };
        let residue = range.singleton().map_or_else(
            || {
                let alias_delta = self.offset.zip(right.offset).and_then(|(left, right)| {
                    if left.origin.is_some() && left.origin == right.origin {
                        right.delta.checked_sub(left.delta)
                    } else {
                        None
                    }
                });
                self.residue.arithmetic(op, right.residue, alias_delta)
            },
            Residue::literal,
        );
        Some(Self {
            family,
            range,
            offset,
            residue,
            contract: None,
            excluded: Default::default(),
        })
    }
}

// A row is a product of ranges in signature order, restricted to inferred
// coordinates. Different rows form a union, never a Cartesian product.
pub(crate) type Inputs = std::collections::BTreeMap<usize, Vec<Vec<Range>>>;
pub(crate) type Returns = std::collections::BTreeMap<Vec<Range>, Range>;

const MAX_ROWS: usize = 1024;
#[derive(Default)]
struct InputBudget {
    edges: usize,
    processed: usize,
    stored: usize,
}

impl InputBudget {
    fn record(&mut self, rows: &mut Vec<Vec<Range>>, row: Vec<Range>) -> bool {
        self.edges += 1;
        self.processed += row.len();
        if self.edges > crate::budget::TOKENS || self.processed > crate::budget::TOKENS {
            return false;
        }
        if rows.contains(&row) {
            return true;
        }
        if rows.len() >= MAX_ROWS || self.stored + row.len() > crate::budget::TOKENS {
            return false;
        }
        self.stored += row.len();
        rows.push(row);
        true
    }
}

pub(crate) fn check(ir: &TypedProject<'_>) -> Result<Coverage, Diagnostic> {
    let mut inputs = Inputs::new();
    let mut fuel = 1_000_000usize;
    loop {
        let mut coverage = pass(ir, &inputs, &mut fuel)?;
        if coverage.inputs == inputs {
            coverage.converged =
                coverage.require_complete().is_ok() && coverage.unproved_binding.is_none();
            return Ok(coverage);
        }
        inputs = std::mem::take(&mut coverage.inputs);
    }
}

fn pass(ir: &TypedProject<'_>, inputs: &Inputs, fuel: &mut usize) -> Result<Coverage, Diagnostic> {
    let mut domains = HashMap::new();
    for (_, ty) in &ir.refinements {
        if NumFamily::from_name(ty.base.text).is_none() || ty.conditions.is_empty() {
            return Err(ty
                .name
                .error("Council numeric replay: invalid refinement declaration"));
        }
        if let Some(d) = domain(ty) {
            domains.insert(ty.name.offset, d);
        }
    }
    let mut replay = Replay {
        aggregates: HashMap::new(),
        collections: arrays::Collections::default(),
        exhausted: false,
        budget: InputBudget::default(),
        fields: HashMap::new(),
        ir,
        domains,
        established_returns: HashSet::new(),
        inferred_returns: HashMap::new(),
        relations: Relations::default(),
        arithmetic_origins: ArithmeticOrigins::default(),
        coverage: Coverage::default(),
    };
    let mut order: Vec<_> = ir.functions.iter().collect();
    order.sort_unstable_by_key(|f| std::cmp::Reverse(ir.bounds[&f.contract.name.offset].0));
    let slots: HashSet<_> = ir.outputs.values().flatten().copied().collect();
    let signatures: HashMap<_, _> = ir
        .functions
        .iter()
        .map(|f| (f.contract.name.offset, f.contract.result))
        .collect();
    for f in order {
        let c = &f.contract;
        if slots.contains(&c.name.offset) {
            continue;
        }
        let inferred = c
            .parameters
            .iter()
            .any(|(p, _)| matches!(p.ty, Type::Num(_, None)));
        let default = [Vec::new()];
        let rows = if inferred {
            inputs.get(&c.name.offset).map_or(&[][..], Vec::as_slice)
        } else {
            &default
        };
        if rows.is_empty() {
            continue;
        }
        let fallback_before = replay.coverage.forge_checked.len();
        let trusted_before = replay.coverage.trusted_returns.len();
        let mut ret_range: Option<Range> = None;
        let mut summaries = Returns::new();
        let mut aggregates = arrays::AggregateReturns::new();
        for row in rows {
            let mut values = row.iter();
            let mut locals = Locals::default();
            replay.arithmetic_origins = ArithmeticOrigins::default();
            replay.collections = arrays::Collections::default();
            replay.collections.remaining = *fuel;
            let before = replay.coverage.evidence.0.len();
            let cycles_before = replay.coverage.cycles.len();
            let used = replay.coverage.proved.len() + replay.coverage.forge_checked.len();
            for (p, _) in &c.parameters {
                let id = p.name.offset;
                if matches!(p.ty, Type::Array(_) | Type::Record(_)) {
                    replay.collections.parameter(id);
                }
                if let Type::Num(family, None) = p.ty {
                    let r = *values
                        .next()
                        .ok_or_else(|| p.name.error("missing input coordinate"))?;
                    locals.define(
                        id,
                        None,
                        Word::ranged(family, r).with_origin(Origin::Local(id)),
                    );
                    join_bounds(&mut replay.coverage.version_bounds, id, r);
                }
                if let Type::Num(family, Some(refinement)) = p.ty {
                    if let Some(word) = replay.refined_word(family, refinement.name.offset) {
                        locals.define(id, None, word.with_origin(Origin::Local(id)));
                        join_bounds(&mut replay.coverage.version_bounds, id, word.range);
                    }
                }
            }
            let mut result = None;
            replay.block(&f.body, c, &mut locals, &mut result);
            if matches!(c.result, Type::Array(_) | Type::Record(_)) {
                aggregates.insert(
                    row.clone(),
                    std::mem::take(&mut replay.collections.returned).into(),
                );
            }
            if let Some(r) = result {
                ret_range = Some(ret_range.map_or(r, |prior| prior.join(r)));
                if inferred {
                    summaries.insert(row.clone(), r);
                }
            }
            let work = 1
                + c.parameters.len()
                + replay.coverage.proved.len()
                + replay.coverage.forge_checked.len()
                - used;
            *fuel = replay
                .collections
                .remaining
                .checked_sub(work)
                .filter(|_| !replay.exhausted)
                .ok_or_else(|| {
                    c.name.property(
                        "F1502",
                        "resource-limit",
                        "input domain discovery budget exhausted",
                    )
                })?;
            if rows.len() > 1
                && (replay.coverage.evidence.0.len() != before
                    || replay.coverage.cycles.len() != cycles_before)
            {
                return Err(c.name.property(
                    "F1105",
                    "bounds",
                    "multiple input domains require a common inductive proof",
                ));
            }
        }
        if replay.coverage.forge_checked.len() == fallback_before
            && replay.coverage.trusted_returns.len() == trusted_before
        {
            replay.established_returns.insert(c.name.offset);
            // Publish only after every row has passed, including every return
            // path. A partial relation must never rule out a caller's inputs.
            if aggregates.len() == rows.len() {
                replay.aggregates.insert(c.name.offset, aggregates);
            }
            if inferred && summaries.len() == rows.len() {
                replay.coverage.summaries.insert(c.name.offset, summaries);
            }
            if let Some(outputs) = ir.outputs.get(&c.name.offset) {
                for &slot in outputs {
                    replay.established_returns.insert(slot);
                    let range = match replay.fields.get(&slot) {
                        Some(r) => *r,
                        None => match signatures[&slot] {
                            Type::Num(family, None) => Some(Range::uninhabited_output(family)),
                            _ => None,
                        },
                    };
                    if let Some(r) = range {
                        replay.inferred_returns.insert(slot, r);
                        replay.coverage.inferred_returns.insert(slot, r.bounds());
                    }
                }
            }
            if let Some(r) = ret_range {
                replay.inferred_returns.insert(c.name.offset, r);
                replay
                    .coverage
                    .inferred_returns
                    .insert(c.name.offset, r.bounds());
            }
        }
    }
    Ok(replay.coverage)
}

struct Replay<'a, 'r> {
    budget: InputBudget,
    exhausted: bool,
    fields: HashMap<usize, Option<Range>>,
    ir: &'r TypedProject<'a>,
    domains: HashMap<usize, Domain>,
    established_returns: HashSet<usize>,
    inferred_returns: HashMap<usize, Range>,
    relations: Relations,
    arithmetic_origins: ArithmeticOrigins,
    aggregates: HashMap<usize, arrays::AggregateReturns>,
    collections: arrays::Collections,
    coverage: Coverage,
}

impl Replay<'_, '_> {
    fn nonzero(&self, word: Word) -> bool {
        !word.range.bounds().contains_value(0)
            || word.excluded.zero
            || word
                .contract
                .and_then(|id| self.domains.get(&id))
                .is_some_and(|d| !d.permits(0))
    }

    fn arithmetic(
        &mut self,
        op: Arithmetic,
        left: Word,
        mut right: Word,
        locals: Option<&Locals>,
    ) -> Option<Word> {
        right.excluded.zero = self.nonzero(right);
        let mark = self.relations.len();
        if op == Arithmetic::Subtract {
            if let Some(diff) = Difference::between(left, right) {
                if let Some(locals) = locals {
                    self.spend(1)?;
                    if self
                        .arithmetic_origins
                        .comparison(left, Comparison::GreaterEqual, right)
                        .is_some_and(|goal| locals.bounds.implies(goal))
                    {
                        self.relations.assume(diff, Comparison::GreaterEqual);
                    }
                }
                for cmp in [
                    Comparison::Equal,
                    Comparison::GreaterEqual,
                    Comparison::Greater,
                    Comparison::LessEqual,
                    Comparison::Less,
                ] {
                    if self.collections.relates(left, cmp, right) {
                        self.relations.assume(diff, cmp);
                    }
                }
            }
        }
        let result = left.arithmetic(op, right, &mut self.relations);
        self.relations.restore(mark);
        let mut result = result?;
        if let (None, Some(left_off), Some(right_off)) = (result.offset, left.offset, right.offset)
        {
            if let Some(exact) = self
                .arithmetic_origins
                .exact_division(op, left_off, right_off)
            {
                if exact.origin.is_none() {
                    let v = i128::from(exact.delta);
                    if result.family == NumFamily::Natural && v < 0 {
                        return None;
                    }
                    return IntRep::for_bounds(crate::check::native::Bounds::singleton(v))
                        .map(|_| Word::literal(result.family, v));
                }
                result.offset = Some(exact);
            } else {
                result =
                    result.with_origin(self.arithmetic_origins.origin(op, left_off, right_off));
            }
        }
        self.collections.restrict(result)
    }

    fn refined_word(&self, family: NumFamily, contract: usize) -> Option<Word> {
        let domain = self.domains.get(&contract)?;
        Some(Word {
            contract: Some(contract),
            ..Word::ranged(family, domain.range)
        })
    }

    fn note(&mut self, c: &Contract<'_>, site: Token<'_>, kind: &'static str, proved: bool) {
        let entry = Obligation {
            function: c.name.offset,
            offset: site.offset,
            kind,
        };
        if proved {
            self.coverage.proved.push(entry);
        } else {
            self.coverage.forge_checked.push(entry);
        }
    }

    fn contract(
        &mut self,
        c: &Contract<'_>,
        site: Token<'_>,
        kind: &'static str,
        expect: Type<'_>,
        word: Option<Word>,
    ) -> bool {
        let proved = match expect {
            Type::Num(family, None) => {
                word.is_some_and(|w| w.family == family && w.range.fits_native())
            }
            Type::Num(family, Some(ty)) => word.is_some_and(|w| {
                w.family == family
                    && self.domains.get(&ty.name.offset).is_some_and(|d| {
                        d.contains_where(w.range, |k| {
                            !w.excluded.contains(k)
                                && w.residue.allows(k)
                                && w.contract.is_none_or(|id| self.domains[&id].permits(k))
                        })
                    })
            }),
            _ => return true,
        };
        self.note(c, site, kind, proved);
        proved
    }

    fn term(&mut self, term: &Term<'_>, c: &Contract<'_>, locals: &Locals) -> Option<Word> {
        let result = self
            .term_inner(term, c, locals)
            .and_then(|w| locals.restrict_field(w));
        if let Some(word) = result {
            join_bounds(&mut self.coverage.expr_bounds, term.site.offset, word.range);
        }
        result
    }

    fn term_inner(&mut self, term: &Term<'_>, c: &Contract<'_>, locals: &Locals) -> Option<Word> {
        match &term.kind {
            TermKind::Record(op) => self.record(term, op, c, locals),
            TermKind::Array(items) => {
                self.construct(term.site.offset, term.ty, items, c, locals);
                None
            }
            TermKind::Update(_) => {
                self.exhausted = true;
                None
            }
            TermKind::Length(owner, _) => {
                let Type::Array(shape) = owner.declaration.ty else {
                    return None;
                };
                Some(Word::literal(
                    NumFamily::Natural,
                    i128::from(u64::try_from(shape.count).ok()?),
                ))
            }
            TermKind::Select(r) => self.select(term.site, r, c, locals),
            TermKind::Literal(value) => {
                let family = match term.ty {
                    Type::Num(f, _) => f,
                    _ => NumFamily::Natural,
                };
                Some(Word::literal(family, *value))
            }
            TermKind::Negate(inner) => {
                let val = self.term(inner, c, locals);
                let result = val.and_then(Word::negate);
                self.note(c, term.site, "arithmetic", result.is_some());
                result
            }
            TermKind::Bool(_) | TermKind::Unit | TermKind::Borrow(..) => None,
            TermKind::Read(local) => locals.get(&local.version).copied(),
            TermKind::Compare(_, left, right) => {
                self.term(left, c, locals);
                self.term(right, c, locals);
                None
            }
            TermKind::Acquire(inner) => {
                self.term(inner, c, locals);
                None
            }
            TermKind::Wrap(inner) => {
                let word = self.term(inner, c, locals);
                if let Type::Num(family, _) = inner.ty {
                    self.contract(
                        c,
                        inner.site,
                        "protected_constructor",
                        Type::Num(family, None),
                        word,
                    );
                }
                None
            }
            TermKind::Arithmetic(op, left, right) => {
                let a = self.term(left, c, locals);
                let b = self.term(right, c, locals);
                let result = a
                    .zip(b)
                    .and_then(|(a, b)| self.arithmetic(*op, a, b, Some(locals)));
                self.note(c, term.site, "arithmetic", result.is_some());
                result
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                let callee = &self.ir.functions[*target].contract;
                let mut covered = true;
                let mut row = vec![];
                let mut complete = true;
                for (arg, (parameter, _)) in arguments.iter().zip(&callee.parameters) {
                    let word = self.term(arg, c, locals);
                    if let Type::Num(family, None) = parameter.ty {
                        if let Some(w) = word.filter(|w| {
                            w.family == family
                                && w.range.fits_native()
                                && (family != NumFamily::Natural || w.range.0 >= 0)
                        }) {
                            row.push(w.range)
                        } else {
                            complete = false
                        }
                    }
                    covered &= self.contract(c, arg.site, "argument", parameter.ty, word);
                }
                // During discovery a changed request may have no summary
                // yet. Never reuse a result proved for a different input.
                let id = callee.name.offset;
                if covered && complete && matches!(callee.result, Type::Array(_) | Type::Record(_))
                {
                    self.collections.receive(
                        term.site.offset,
                        self.aggregates.get(&id).and_then(|rows| rows.get(&row)),
                    );
                }
                let contextual = complete && !row.is_empty();
                let returned = if contextual {
                    let r = self
                        .coverage
                        .summaries
                        .get(&id)
                        .and_then(|m| m.get(&row))
                        .copied();
                    self.exhausted |= !self
                        .budget
                        .record(self.coverage.inputs.entry(id).or_default(), row);
                    r
                } else {
                    self.inferred_returns.get(&id).copied()
                };
                match callee.result {
                    Type::Num(family, Some(ty))
                        if covered && self.established_returns.contains(&callee.name.offset) =>
                    {
                        let mut word = self.refined_word(family, ty.name.offset)?;
                        if let Some(r) = returned.filter(|_| contextual) {
                            word.range = r;
                        }
                        Some(word)
                    }
                    Type::Num(family, None)
                        if covered && self.established_returns.contains(&callee.name.offset) =>
                    {
                        returned.map(|r| Word::ranged(family, r))
                    }
                    _ => None,
                }
            }
        }
    }

    fn guard(
        &mut self,
        condition: &Term<'_>,
        c: &Contract<'_>,
        locals: &mut Locals,
    ) -> (Option<Guard>, [identities::Bounds; 2]) {
        let mut bounds = Default::default();
        let guard = self.evaluate_guard(condition, c, locals, &mut bounds);
        (guard, bounds)
    }

    fn evaluate_guard(
        &mut self,
        condition: &Term<'_>,
        c: &Contract<'_>,
        locals: &mut Locals,
        bounds: &mut [identities::Bounds; 2],
    ) -> Option<Guard> {
        let TermKind::Compare(op, left, right) = &condition.kind else {
            self.term(condition, c, locals);
            return None;
        };
        let a = self.term(left, c, locals);
        let b = self.term(right, c, locals);
        if let (Some(x), Some(y)) = (a, b) {
            self.spend(2)?;
            *bounds = [*op, op.negated()].map(|cmp| {
                self.arithmetic_origins
                    .comparison(x, cmp, y)
                    .unwrap_or_default()
            });
        }
        if self.ir.array_source {
            let (x, y) = (a?, b?);
            for (term, lhs, rhs, operation) in [(left, x, y, *op), (right, y, x, op.swapped())] {
                if let Some(k) = rhs.range.singleton() {
                    if let Some(g) = arrays::comparison(locals, lhs, operation, k) {
                        // A bound local also carries exclusions (notably a nonzero
                        // divisor), which an interval on its field cannot express.
                        if let (Guard::Field(..), TermKind::Read(local)) = (g, &term.kind) {
                            return Some(Guard::Literal(local.version, operation, k));
                        }
                        return Some(g);
                    }
                    if let (TermKind::Read(local), Some(k)) = (&left.kind, y.range.singleton()) {
                        return Some(Guard::Literal(local.version, *op, k));
                    }
                }
            }
        }
        match (&left.kind, &right.kind) {
            (TermKind::Read(l), TermKind::Literal(k)) => Some(Guard::Literal(l.version, *op, *k)),
            (TermKind::Literal(k), TermKind::Read(r)) => {
                Some(Guard::Literal(r.version, op.swapped(), *k))
            }
            _ => Some(Guard::Difference(Difference::between(a?, b?)?, *op)),
        }
    }

    fn enter_loop(&mut self, condition: &Term<'_>, c: &Contract<'_>, frame: &mut Locals) {
        if let Some(Guard::Literal(id, Comparison::Unequal, 0)) = self.guard(condition, c, frame).0
        {
            if let Some(word) = frame.get_mut(&id) {
                word.excluded.insert(0);
            }
        }
    }

    fn induction(
        &mut self,
        site: usize,
        condition: &Term,
        body: &Body,
        carried: &[crate::check::native::Carry],
        locals: &mut Locals,
    ) -> Option<Locals> {
        use crate::check::native::Exit;
        let guard = self.ir.native_expr(condition).ok()?;
        let region = self.ir.native_block(body).ok()?;
        let resolve = |id| {
            let f = self
                .ir
                .functions
                .iter()
                .find(|f| f.contract.name.offset == id)?;
            if !f.contract.effects.is_empty() {
                return None;
            }
            let b = self.ir.native_block(&f.body).ok()?;
            if !b.bindings.is_empty() {
                return None;
            }
            let Exit::Return(value) = b.exit else {
                return None;
            };
            Some((
                f.contract
                    .parameters
                    .iter()
                    .map(|(p, _)| p.name.offset)
                    .collect(),
                value,
            ))
        };
        let lookup = |id| locals.get(&id).map(|w| (w.range, w.family));
        let proof = crate::check::discovery::propose(&guard, &region, carried, lookup, &resolve)?;
        let domains =
            crate::council::induction::verify(&guard, &region, carried, &proof, lookup, &resolve)?;
        self.coverage.evidence.0.insert(site, proof);
        let mut invariant = locals.clone();
        for (u, d) in domains {
            let word = *locals.get(&u.input)?;
            self.coverage.loops.insert((site, u.output), d);
            let current = Word::ranged(word.family, Range::from_bounds(d.iteration))
                .with_origin(Origin::Header(site, u.output));
            invariant.header(u.input, current, site, word.range, d);
            locals.define(
                u.output,
                None,
                Word::ranged(word.family, Range::from_bounds(d.exit))
                    .with_origin(Origin::Local(u.output)),
            );
        }
        Some(invariant)
    }

    fn block(
        &mut self,
        body: &Body<'_>,
        c: &Contract<'_>,
        locals: &mut Locals,
        ret_range: &mut Option<Range>,
    ) -> bool {
        for statement in &body.statements {
            let (id, binding, value, obligation) = match statement {
                Instruction::Bind(binding, value) => (
                    binding.name.offset,
                    *binding,
                    value,
                    binding.annotation.map(|_| (binding.name, "binding")),
                ),
                Instruction::Set(target, value) => (
                    target.site.offset,
                    target.declaration,
                    value,
                    Some((target.site, "assignment")),
                ),
                Instruction::Loop {
                    site,
                    condition,
                    body,
                    carried,
                } => {
                    if self.ir.array_source {
                        let mut reason = "a stable finite loop limit and a single carried counter";
                        if self
                            .cycle(statement, c, locals, ret_range, &mut reason)
                            .is_none()
                        {
                            self.coverage.cycle_failures.insert(site.offset, reason);
                            self.note(c, *site, "loop induction", false);
                            self.coverage.unproved_binding.get_or_insert_with(|| {
                                site.property("F1105", "bounds", format!("cannot establish {reason}"))
                                    .evidence(serde_json::json!({"abstraction":"loop-invariant","obligation":"consecution"}))
                            });
                            return false;
                        }
                        continue;
                    }
                    if let Some(mut invariant) =
                        self.induction(site.offset, condition, body, carried, locals)
                    {
                        self.enter_loop(condition, c, &mut invariant);
                        self.block(body, c, &mut invariant, ret_range);
                    } else {
                        self.coverage.unproved_binding.get_or_insert_with(|| {
                            site.property(
                                "F1105",
                                "bounds",
                                "cannot establish finite inductive domains on every loop edge",
                            )
                        });
                        return false;
                    }
                    continue;
                }
                Instruction::Close { .. } => continue,
                Instruction::Branch {
                    site,
                    branch,
                    joins,
                } => {
                    let edges = self.branch(branch, c, locals, ret_range);
                    match &edges {
                        [None, None] => return false,
                        [Some(edge), None] | [None, Some(edge)] => {
                            locals.retain_refinements(edge);
                            locals.comparisons.clone_from(&edge.comparisons);
                            self.spend(edge.fields.len());
                            locals.fields.clone_from(&edge.fields);
                            locals.bounds.clone_from(&edge.bounds);
                            locals.active.clone_from(&edge.active);
                            locals.excluded_tags.clone_from(&edge.excluded_tags);
                        }
                        [Some(a), Some(b)] => {
                            locals.bounds.clone_from(&a.bounds);
                            locals.bounds.join(&b.bounds);
                            locals.join_refinements(a, b, |w, x, y| {
                                if self.ir.array_source {
                                    w.range = x.range.join(y.range);
                                }
                                w.excluded.zero = self.nonzero(*x) && self.nonzero(*y);
                            });
                        }
                    }
                    for join in joins {
                        if self.ir.array_source {
                            let fork = match branch.as_ref() {
                                End::When { condition, .. } => condition.site.offset,
                                _ => site.offset,
                            };
                            self.collections.join(fork, join, &edges);
                        }
                        let Some(family) = join.family else { continue };
                        let mut range: Option<Range> = None;
                        let mut known = true;
                        let mut nonzero = true;
                        for (edge, incoming) in edges.iter().zip(join.incoming) {
                            let Some(edge) = edge else { continue };
                            match incoming.and_then(|id| edge.get(&id)) {
                                Some(word) if word.family == family => {
                                    nonzero &= self.nonzero(*word);
                                    range = Some(range.map_or(word.range, |r| r.join(word.range)));
                                }
                                _ => known = false,
                            }
                        }
                        if let Some(range) = range.filter(|range| known && range.fits_native()) {
                            let mut word = Word::ranged(family, range)
                                .with_origin(Origin::Local(join.version));
                            if self.ir.array_source {
                                let common = edges
                                    .iter()
                                    .zip(join.incoming)
                                    .filter_map(|(edge, id)| {
                                        edge.as_ref().map(|e| id.and_then(|i| e.get(&i)?.offset))
                                    })
                                    .reduce(|a, b| if a == b { a } else { None })
                                    .flatten();
                                word.offset = common.or(word.offset);
                            }
                            word.excluded.zero = nonzero;
                            let word = Word {
                                contract: edges
                                    .iter()
                                    .zip(join.incoming)
                                    .filter_map(|(edge, version)| {
                                        edge.as_ref().map(|edge| {
                                            version
                                                .and_then(|id| edge.get(&id))
                                                .and_then(|word| word.contract)
                                        })
                                    })
                                    .reduce(|left, right| if left == right { left } else { None })
                                    .flatten(),
                                ..word
                            };
                            locals.define(join.version, None, word);
                            join_bounds(&mut self.coverage.version_bounds, join.version, range);
                        } else if self.coverage.unproved_binding.is_none() {
                            self.coverage.unproved_binding = Some(site.property(
                                "F1105",
                                "bounds",
                                "Council cannot independently establish a finite numerical domain for a joined binding",
                            ));
                        }
                    }
                    continue;
                }
            };
            let before = self.coverage.forge_checked.len();
            if matches!(binding.ty, Type::Array(_) | Type::Record(_)) {
                self.collection(id, binding.ty, value, c, locals);
                continue;
            }
            let word = self.term(value, c, locals);
            if let Some((site, kind)) = obligation {
                let mut checked = word;
                if let (Some(w), Type::Num(_, Some(_))) = (&mut checked, binding.ty) {
                    if let Some(range) = self
                        .ir
                        .native_expr(value)
                        .ok()
                        .and_then(|e| locals.conserved(&e))
                    {
                        w.range = range;
                    }
                }
                let contract = self.contract(c, site, kind, binding.ty, checked);
                if (!contract || before != self.coverage.forge_checked.len())
                    && self.coverage.unproved_binding.is_none()
                {
                    self.coverage.unproved_binding = Some(site.property(
                        "F1105",
                        "bounds",
                        format!(
                            "Council cannot independently establish finite bounds, arithmetic safety or the declared contract for {kind} '{}'",
                            site.text
                        ),
                    ));
                }
            }
            if let Some(word) = word {
                join_bounds(&mut self.coverage.version_bounds, id, word.range);
                let word = word.with_origin(Origin::Local(id));
                if let Ok(e) = self.ir.native_expr(value) {
                    locals.computed(id, &e, word)
                } else {
                    locals.define(id, None, word)
                }
            }
        }
        match &body.exit {
            End::Unreachable(_) | End::Transfer { .. } => return false,
            End::Fallthrough { .. } => return true,
            End::Return { value, trusted } => {
                // Every terminal binding is checked above. A missing range
                // on any arm prevents inference for that coordinate.
                if let Some(outputs) = self.ir.outputs.get(&c.name.offset) {
                    for (&slot, statement) in outputs.iter().rev().zip(body.statements.iter().rev())
                    {
                        let r = match statement {
                            Instruction::Bind(binding, _) => {
                                locals.get(&binding.name.offset).map(|w| w.range)
                            }
                            _ => None,
                        };
                        self.fields
                            .entry(slot)
                            .and_modify(|prior| *prior = prior.zip(r).map(|(a, b)| a.join(b)))
                            .or_insert(r);
                    }
                }
                let word = if matches!(c.result, Type::Array(_) | Type::Record(_)) {
                    self.return_collection(value, c, locals);
                    None
                } else {
                    self.term(value, c, locals)
                };
                if let Some(w) = word {
                    *ret_range = Some(ret_range.map_or(w.range, |r| r.join(w.range)));
                }
                if let Some(site) = trusted {
                    self.coverage.trusted_returns.push(Obligation {
                        function: c.name.offset,
                        offset: site.offset,
                        kind: "return",
                    });
                    if let Type::Num(family, _) = c.result {
                        self.contract(c, value.site, "return_word", Type::Num(family, None), word);
                    }
                } else {
                    self.contract(c, value.site, "return", c.result, word);
                }
            }
            branch => {
                self.branch(branch, c, locals, ret_range);
            }
        }
        false
    }

    fn branch(
        &mut self,
        branch: &End<'_>,
        c: &Contract<'_>,
        locals: &mut Locals,
        ret_range: &mut Option<Range>,
    ) -> [Option<Locals>; 2] {
        let Some(arms) = branch.arms() else {
            return [None, None];
        };
        let mut bounds = Default::default();
        let guard = match branch {
            End::If {
                local,
                comparison,
                bound,
                ..
            } => Some(Guard::Literal(local.version, *comparison, *bound)),
            End::When { condition, .. } => {
                let (guard, facts) = self.guard(condition, c, locals);
                bounds = facts;
                if self.ir.array_source {
                    if let Some(g) = guard {
                        self.collections.guards.insert(condition.site.offset, g);
                    }
                }
                guard
            }
            _ => None,
        };
        let narrowed = match guard {
            Some(Guard::Literal(id, op, k)) => locals.get(&id).map(|&w| (id, op, k, w)),
            _ => None,
        };
        let mut edges = [None, None];
        let mut entered = [false; 2];
        for (index, arm) in arms.into_iter().enumerate() {
            let outcome = index == 0;
            let contradictory = narrowed.is_some_and(|(_, op, k, w)| {
                k == 0
                    && (if outcome { op } else { op.negated() }) == Comparison::Equal
                    && self.nonzero(w)
            });
            if self.ir.array_source
                && (contradictory
                    || branch.literal_arm().is_some_and(|taken| taken != index)
                    || matches!(guard,Some(Guard::Known(b)) if b!=outcome)
                    || narrowed
                        .is_some_and(|(_, op, k, w)| w.range.branch(op, k, outcome).is_none()))
            {
                continue;
            }
            if self.spend(locals.bounds.len()).is_none() {
                return [None, None];
            }
            if self.spend(locals.fields.len()).is_none() {
                return [None, None];
            }
            let mut locals = locals.clone();
            if let Some(Guard::Field(key, r, op, k)) = guard {
                if let Some(range) = r.branch(op, k, outcome) {
                    locals.fields.insert(key, range);
                }
            }
            locals.bounds.assume(std::mem::take(&mut bounds[index]));
            if let End::When { condition, .. } = branch {
                if let Some(&(root, variant, equal, count)) =
                    self.collections.tests.get(&condition.site.offset)
                {
                    if outcome == equal {
                        locals.active.insert(root, variant);
                    } else {
                        let excluded = locals.excluded_tags.entry(root).or_default();
                        excluded.insert(variant);
                        if excluded.len() + 1 == count {
                            if let Some(only) = (0..count).find(|x| !excluded.contains(x)) {
                                locals.active.insert(root, only);
                            }
                        }
                    }
                }
            }
            if let Some((id, op, k, original)) = narrowed {
                let range = original
                    .range
                    .branch(op, k, outcome)
                    .unwrap_or(original.range);
                if let Some((other, r)) = locals.complement(id, range) {
                    if let Some(w) = locals.get_mut(&other) {
                        w.range = r;
                    }
                }
                let residue = range.singleton().map_or(original.residue, Residue::literal);
                let comparison = if outcome { op } else { op.negated() };
                let mut excluded = original.excluded;
                if comparison == Comparison::Unequal {
                    excluded.insert(k);
                }
                let narrowed = Word {
                    range,
                    residue,
                    excluded,
                    ..original
                };
                *locals.get_mut(&id).unwrap() = narrowed;
                if self.ir.array_source {
                    if let Some(
                        key @ Offset {
                            origin: Some(Origin::Field(..)),
                            ..
                        },
                    ) = narrowed.offset
                    {
                        locals.fields.insert(key, range);
                    }
                    arrays::refine_aliases(&mut locals, narrowed);
                }
            }
            let outer = self.relations.len();
            if self.ir.array_source {
                if let End::When { condition, .. } = branch {
                    if let TermKind::Compare(op, x, y) = &condition.kind {
                        let comparison = if outcome { *op } else { op.negated() };
                        if comparison == Comparison::Equal {
                            if let (TermKind::Read(a), TermKind::Read(b)) = (&x.kind, &y.kind) {
                                if let (Some(&p), Some(&q)) =
                                    (locals.get(&a.version), locals.get(&b.version))
                                {
                                    let range =
                                        Range(p.range.0.max(q.range.0), p.range.1.min(q.range.1));
                                    if range.0 > range.1 {
                                        continue;
                                    }
                                    for version in [a.version, b.version] {
                                        if let Some(w) = locals.get_mut(&version) {
                                            w.range = range;
                                            w.offset = p.offset.or(q.offset);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some(Guard::Difference(difference, op)) = guard {
                let op = if outcome { op } else { op.negated() };
                if self.ir.array_source
                    && !matches!(op, Comparison::LessEqual | Comparison::GreaterEqual)
                {
                    if let Some(key) = difference.key() {
                        locals.comparisons.insert(key, op == Comparison::Equal);
                    }
                }
                self.relations.assume(difference, op);
            }
            entered[index] = true;
            if self.block(arm, c, &mut locals, ret_range)
                && !contradictory
                && branch.literal_arm().is_none_or(|taken| taken == index)
            {
                if self.spend(locals.bounds.len()).is_none() {
                    return [None, None];
                }
                edges[index] = Some(locals);
            }
            self.relations.restore(outer);
        }
        // A fresh table per discovery pass. Union the paths through this
        // guard over all rows reaching it, never just the last invocation.
        if self.ir.array_source {
            if let Some(site) = branch.guard_site() {
                let flow = self
                    .coverage
                    .branches
                    .entry((c.name.offset, site))
                    .or_insert(BranchFlow {
                        entered: [false; 2],
                        resumes: [false; 2],
                    });
                for i in 0..2 {
                    flow.entered[i] |= entered[i];
                    flow.resumes[i] |= edges[i].is_some();
                }
            }
        }
        edges
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn construction_requires_matching_bounds_on_every_continuing_edge() {
        let guard = "if x+y>48{return 0}";
        for (body, failure) in [
            (guard, None),
            ("if 49<=y+x{return 0}", None),
            ("bind room to 48-x if room<y{return 0}", None),
            (
                "if flag {if x+y>47{return 0}} else {if x>48-y{return 0}}",
                None,
            ),
            (
                "if x+y>48{return 0} bind old to x set x to z set x to old",
                None,
            ),
            ("", Some("aggregate projection and active alternative")),
            (
                "if flag {if x+y>48{return 0}}",
                Some("aggregate projection and active alternative"),
            ),
            (
                "if x+y>49{return 0}",
                Some("aggregate projection and active alternative"),
            ),
            (
                "if x+z>48{return 0}",
                Some("aggregate projection and active alternative"),
            ),
            (
                "if x+y>48{return 0} set x to z",
                Some("aggregate projection and active alternative"),
            ),
            (
                "if x+y>48{return 0} set y to z",
                Some("aggregate projection and active alternative"),
            ),
            ("if y>47-x{return 0}", Some("arithmetic")),
        ] {
            let text = format!(
                "type N=natural where itself<=48
                bundle P{{a:N b:N}}where itself.a+itself.b<=48
                function f(values:Array<N,3>,flag:bool)->natural{{
                    start x at values[0] start y at values[1] bind z to values[2]
                    {body} bind p to P{{b:y a:x}} return p.a
                }}"
            );
            let tokens = crate::lexer::lex(&text).unwrap();
            let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
            let imports = [HashMap::new()];
            let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
            let coverage = check(&ir).unwrap();
            assert_eq!(
                coverage.forge_checked.first().map(|o| o.kind),
                failure,
                "{body}"
            );
            if failure.is_none() {
                coverage.require_complete().unwrap();
            }
            if body == guard {
                let mut fuel = 1_000_000;
                pass(&ir, &coverage.inputs, &mut fuel).unwrap();
                let mut short = 1_000_000 - fuel - 1;
                assert_eq!(
                    pass(&ir, &coverage.inputs, &mut short)
                        .err()
                        .unwrap()
                        .2
                        .code,
                    "F1502"
                );
            }
        }
    }

    #[test]
    fn bundle_relations_are_local_to_validated_values() {
        let declarations = "type Total=natural where itself==100
            bundle P{x:natural y:natural}where itself.x+itself.y==100
            function make(flag:bool)->P{if flag{return P{x:70 y:30}}return P{x:20 y:80}}
            function pair()->Array<P,2>{return [make(true),make(false)]}";
        for (body, failure) in [
            ("bind p to make(true) return p.x+p.y", None),
            ("bind xs to pair() return xs[0].x+xs[0].y", None),
            (
                "bind p to make(true) bind q to make(false) return p.x+q.y",
                Some("return"),
            ),
            ("bind xs to pair() return xs[0].x+xs[1].y", Some("return")),
            (
                "bind p to P{x:70 y:31} return 100",
                Some("aggregate projection and active alternative"),
            ),
            (
                "start p at make(true) set p.x to 99 return 100",
                Some("aggregate projection and active alternative"),
            ),
        ] {
            let text = format!("{declarations} function main()->Total{{{body}}}");
            let tokens = crate::lexer::lex(&text).unwrap();
            let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
            let imports = [HashMap::new()];
            let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
            let coverage = check(&ir).unwrap();
            assert_eq!(
                coverage.forge_checked.first().map(|o| o.kind),
                failure,
                "{body}"
            );
            if body.contains('+') {
                let expected = if failure.is_some() {
                    Range(50, 150)
                } else {
                    Range::literal(100)
                };
                assert_eq!(
                    coverage.expr_bounds[&text.rfind('+').unwrap()],
                    expected.bounds(),
                    "{body}"
                );
            }
        }
    }

    #[test]
    fn conditional_edges_require_stable_rows_and_complete_replay() {
        let text = "function pick(x:natural)->natural{bind a to [42,5000000000] if x<10{return a[0]} return a[1]}
                    function relay(y:natural)->natural{return pick(y)}
                    function main()->natural{return pick(5)+relay(20)}";
        let tokens = crate::lexer::lex(text).unwrap();
        let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        let id = text.find("pick").unwrap();
        let pick = ir
            .functions
            .iter()
            .find(|f| f.contract.name.offset == id)
            .unwrap();
        let Instruction::Branch { branch, .. } = &pick.body.statements[1] else {
            panic!()
        };
        let mut fuel = 1_000_000;
        let first = pass(&ir, &Inputs::new(), &mut fuel).unwrap();
        let partial = pass(&ir, &first.inputs, &mut fuel).unwrap();
        assert_ne!(first.inputs, partial.inputs);
        assert_eq!(
            partial.branches[&(id, branch.guard_site().unwrap())].entered,
            [true, false]
        );
        assert_eq!(partial.branch_flow(id, branch).entered, [true, true]);
        let mut complete = check(&ir).unwrap();
        let flow = complete.branch_flow(id, branch);
        assert_eq!(flow.entered, [true, true]);
        assert_eq!(flow.resumes, [false, true]);
        complete.branches.clear();
        assert_eq!(complete.branch_flow(id, branch).resumes, [true, true]);
        assert_eq!(
            pass(&ir, &complete.inputs, &mut 0).err().unwrap().2.code,
            "F1502"
        );
    }

    #[test]
    fn conditional_extrema_record_only_evaluated_selections() {
        for (op, taken) in [("<", false), (">", true)] {
            let text=format!("\nfunction main()->natural{{bind a to [3,1] if a[0]{op}a[1]{{return a[0]}} return a[1]}}");
            let tokens = crate::lexer::lex(&text).unwrap();
            let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
            let imports = [HashMap::new()];
            let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
            let coverage = check(&ir).unwrap();
            let Instruction::Branch { branch, .. } = &ir.functions[0].body.statements[1] else {
                panic!()
            };
            let flow = coverage.branch_flow(10, branch);
            assert_eq!(flow.entered, [taken, !taken]);
            assert_eq!(flow.resumes, [false, !taken]);
            for (offset, n, live) in [
                (45, 3, true),
                (50, 1, true),
                (62, 3, taken),
                (75, 1, !taken),
            ] {
                assert_eq!(
                    coverage.expr_bounds.get(&offset).copied(),
                    live.then(|| Range::literal(n).bounds())
                );
            }
        }
    }

    #[test]
    fn aggregate_returns_use_exact_requests_and_shared_discovery_fuel() {
        let text = "function make(x:natural)->Array<natural,1>{return [x]}
                    function main()->natural{bind a to make(42) bind b to make(5000000000) return a[0]+b[0]}";
        let tokens = crate::lexer::lex(text).unwrap();
        let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        let coverage = check(&ir).unwrap();
        coverage.require_complete().unwrap();
        for (site, value) in [("a[0]", 42), ("b[0]", 5000000000)] {
            let offset = text.find(site).unwrap();
            assert_eq!(
                coverage.expr_bounds[&offset],
                Range::literal(value).bounds()
            );
        }
        let mut fuel = 1_000_000;
        let stable = pass(&ir, &coverage.inputs, &mut fuel).unwrap();
        assert_eq!(stable.inputs, coverage.inputs);
        let mut exact = 1_000_000 - fuel;
        let mut short = exact - 1;
        pass(&ir, &coverage.inputs, &mut exact).unwrap();
        assert_eq!(exact, 0);
        let error = pass(&ir, &coverage.inputs, &mut short).err().unwrap();
        assert_eq!(error.2.code, "F1502");
    }

    fn array_pass(text: &str, inputs: &Inputs) -> Coverage {
        let tokens = crate::lexer::lex(text).unwrap();
        let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        pass(&ir, inputs, &mut 1_000_000).unwrap()
    }

    #[test]
    fn loop_changes_use_all_returns_of_the_resolved_callee() {
        for (callee, lo, hi) in [("first", 10, 200), ("second", 11, 201)] {
            let text = format!(
                "type N=natural where itself<=100 type Sum=natural where itself<=400
                function first(x:N)->natural{{if x==0{{return 10}} return x+100}}
                function second(x:N)->natural{{if x==0{{return 11}} return x+101}}
                function main()->Sum{{
                    bind a to [0,0] bind baseline to first(0)
                    start i at 0 start total:Sum at 0
                    while i<a.length{{set total to total+{callee}(100) set i to i+1}}
                    return total
                }}"
            );
            let mut coverage = array_pass(&text, &Inputs::new());
            let site = text.find("while").unwrap();
            let output = text.find("total to").unwrap();
            let domain = &coverage.loops[&(site, output)];
            assert_eq!(domain.change, Range(lo, hi).bounds());
            assert_eq!(domain.exit, Range(2 * lo, 2 * hi).bounds());
            if callee == "first" {
                coverage.require_binding_proofs().unwrap();
                coverage.require_complete().unwrap();
            } else {
                // Both transitions exist. Only the second violates Sum.
                assert_eq!(coverage.require_binding_proofs().unwrap_err().0, output);
                assert_eq!(coverage.forge_checked.first().unwrap().kind, "assignment");
                assert!(coverage.require_complete().is_err());
            }
        }
    }

    #[test]
    fn loop_changes_refuse_partial_and_contextual_returns() {
        for (declaration, arg, seed) in [
            (
                "function value(flag:bool)->natural{if flag{return 1} return 0-1}",
                "false",
                false,
            ),
            ("function value(x:natural)->natural{return x}", "200", false),
            ("function value(x:natural)->natural{return x}", "200", true),
        ] {
            let text = format!(
                "{declaration}
                function main()->natural{{
                    bind a to [0,0] start total at 0 start i at 0
                    while i<a.length{{set total to total+value({arg}) set i to i+1}}
                    return total
                }}"
            );
            let id = text.find("value(").unwrap();
            let mut inputs = Inputs::new();
            // The one established row is deliberately for a different call.
            if seed {
                inputs.insert(id, vec![vec![Range::literal(1)]]);
            }
            let coverage = array_pass(&text, &inputs);
            assert_eq!(
                coverage.inferred_returns.get(&id).copied(),
                seed.then(|| Range::literal(1).bounds())
            );
            if arg == "false" {
                assert!(coverage
                    .forge_checked
                    .iter()
                    .any(|o| o.function == id && o.kind == "arithmetic"));
            }
            let site = text.find("while").unwrap();
            assert!(coverage.cycle_failures[&site].contains("accumulator change"));
            assert!(!coverage.cycles.contains_key(&site));
            assert!(coverage.require_complete().is_err());
        }
    }

    #[test]
    fn traversal_replay_checks_limit_coordinate_and_version() {
        let control = "type N=natural where itself<=65535 type Sum=natural where itself<=12
            function f(n:N,m:N)->Sum{
                if n>4{return 0}
                start a at [99,99,99,99] start t at 0 start i at 0
                while i<n{bind old to a set a[i] to i set t to t+a[i] set i to i+1}
                return t
            }";
        for (from, to, kind) in [
            ("i<n", "i<n", None),
            ("i<n", "i<m", Some("array index")),
            ("t+a[i]", "t+old[i]", Some("loop induction")),
            ("t+a[i]", "t+a[0]", Some("loop induction")),
            (
                "set a[i] to i",
                "if i>0 {set a[i] to i}",
                Some("loop induction"),
            ),
            ("i+1", "i+0", Some("loop induction")),
        ] {
            let text = control.replace(from, to);
            let tokens = crate::lexer::lex(&text).unwrap();
            let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
            let imports = [HashMap::new()];
            let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
            let mut fuel = 1_000_000;
            let coverage = pass(&ir, &Inputs::new(), &mut fuel).unwrap();
            assert_eq!(coverage.forge_checked.first().map(|o| o.kind), kind, "{to}");
            if kind.is_some() {
                assert!(coverage.require_complete().is_err());
            } else {
                coverage.require_complete().unwrap();
                let cycle = &coverage.cycles[&text.find("while").unwrap()];
                assert!(!cycle.guaranteed_entry && !cycle.empty && cycle.exhaustion.is_some());
                assert_eq!(coverage.inferred_returns[&text.find("f(").unwrap()].hi, 12);
                let mut exact = 1_000_000 - fuel;
                let mut short = exact - 1;
                pass(&ir, &Inputs::new(), &mut exact)
                    .unwrap()
                    .require_complete()
                    .unwrap();
                assert_eq!(exact, 0);
                assert_eq!(
                    pass(&ir, &Inputs::new(), &mut short).err().unwrap().2.code,
                    "F1502"
                );
            }
        }
    }

    #[test]
    fn bundle_induction_requires_the_same_field_on_every_edge() {
        let source = "type N=natural where itself<=2
            bundle Row{data:Array<N,2> slot:N other:N}
            function f(n:N)->natural{
                start a at Row{data:[0,1] slot:1 other:2}
                bind b to Row{data:[0,1] slot:2 other:1}
                start i at 0
                while i<n{
                    set a.data[i] to i
                    if i==1 {set a.other to 2}
                    set i to i+1
                }
                return a.data[a.slot]
            }";
        for (from, to, expected) in [
            ("a.slot", "a.slot", None),
            ("a.slot", "a.other", Some("array index")),
            ("a.slot", "b.slot", Some("array index")),
            ("a.other to 2", "a.slot to 2", Some("array index")),
            ("a.other to 2", "a to b", Some("array index")),
            ("a.other to 2", "a.other to 3", Some("aggregate field")),
        ] {
            let text = source.replace(from, to);
            let tokens = crate::lexer::lex(&text).unwrap();
            let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
            let imports = [HashMap::new()];
            let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
            let mut fuel = 1_000_000;
            let coverage = pass(&ir, &Inputs::new(), &mut fuel).unwrap();
            assert_eq!(
                coverage.forge_checked.first().map(|o| o.kind),
                expected,
                "{to}"
            );
            if expected.is_some() {
                assert!(coverage.require_complete().is_err());
            } else {
                coverage.require_complete().unwrap();
                let mut exact = 1_000_000 - fuel;
                let mut short = exact - 1;
                pass(&ir, &Inputs::new(), &mut exact)
                    .unwrap()
                    .require_complete()
                    .unwrap();
                assert_eq!(exact, 0);
                assert_eq!(
                    pass(&ir, &Inputs::new(), &mut short).err().unwrap().2.code,
                    "F1502"
                );
            }
        }
    }

    #[test]
    fn bundle_loop_sweeps_require_the_written_root_and_all_continuations() {
        let source = "type N=natural where itself<=9
            type Bit=natural where itself<=1
            bundle Table{left:Array<N,2> right:Array<N,2>}
            function f(flag:bool)->Bit{
                start t at Table{left:[8,9] right:[7,6]}
                bind old to t
                start i at 0
                while i<2 {set t.left[i] to i set i to i+1}
                return t.left[1]
            }";
        for (from, to) in [
            ("t.left[1]", "old.left[1]"),
            ("t.left[1]", "t.right[1]"),
            ("t.left[i]", "t.right[i]"),
            ("set t.left[i] to i", "if flag {set t.left[i] to i}"),
            ("set i to i+1", "if flag {set t to old} set i to i+1"),
            ("return t.left[1]", "set t to old return t.left[1]"),
        ] {
            let text = source.replace(from, to);
            let coverage = array_pass(&text, &Inputs::new());
            let obligation = coverage.forge_checked.first().unwrap();
            assert_eq!(obligation.kind, "return", "{to}");
            assert_eq!(obligation.offset, text.rfind("return ").unwrap() + 7);
            assert!(coverage.require_complete().is_err());
        }
        array_pass(source, &Inputs::new())
            .require_complete()
            .unwrap();
    }

    #[test]
    fn bundle_loop_results_require_the_resolved_callee_and_active_payload() {
        let source = "type Bit=natural where itself<=1
            bundle Row{data:Array<natural,1> slot:natural}
            function low()->Row{return Row{data:[1] slot:0}}
            function high()->Row{return Row{data:[8] slot:9}}
            function f(flag:bool)->Bit{
                start t at Row{data:[0] slot:0}
                start i at 0
                while i<2 {if flag {set t to low()} set i to i+1}
                return t.data[0]+t.slot
            }";
        array_pass(source, &Inputs::new())
            .require_complete()
            .unwrap();
        for change in ["set t to high()", "set t to low()} else {set t to high()"] {
            let text = source.replace("set t to low()", change);
            let coverage = array_pass(&text, &Inputs::new());
            assert_eq!(
                coverage.forge_checked.first().unwrap().kind,
                "return",
                "{change}"
            );
            assert!(coverage.require_complete().is_err());
        }

        let payload = "type N=natural where itself<=9
            bundle Row{data:Array<N,1>}
            either Result{Ready{row:Row} Empty Failed}
            function f(r:Result)->N{
                start t at Row{data:[0]}
                start i at 0
                while i<2 {
                    if r==Result.Empty {return 0}
                    if r==Result.Failed {return 1}
                    set t to r.row
                    set i to i+1
                }
                return t.data[0]
            }";
        array_pass(payload, &Inputs::new())
            .require_complete()
            .unwrap();
        for wrong in ["Result.Empty", "Result.Ready"] {
            let text = payload.replace("Result.Failed", wrong);
            let coverage = array_pass(&text, &Inputs::new());
            let obligation = coverage.forge_checked.first().unwrap();
            assert_eq!(
                obligation.kind,
                "aggregate projection and active alternative"
            );
            assert_eq!(obligation.offset, text.find("r.row").unwrap());
            assert!(coverage.require_complete().is_err());
        }
    }

    #[test]
    fn cyclic_replay_spends_one_shared_budget_across_functions_and_passes() {
        let text = "function f(a:Array<bool,3>)->bool {start i at 0 while i<a.length {bind x to a[i] set i to i+1} return true}
                    function g(a:Array<bool,3>)->bool {start i at 0 start b at a while i<a.length {set b[i] to false set i to i+1} return b[1]}";
        let tokens = crate::lexer::lex(text).unwrap();
        let parsed = [crate::parser::arrays::parse(&tokens, text.len()).unwrap()];
        let imports = [HashMap::new()];
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        let mut remaining = 1_000_000;
        let inputs = Inputs::new();
        let mut coverage = pass(&ir, &inputs, &mut remaining).unwrap();
        coverage.require_complete().unwrap();
        coverage.require_binding_proofs().unwrap();
        let cost = 1_000_000 - remaining;
        let mut budget = cost * 2 - 1;
        pass(&ir, &inputs, &mut budget).unwrap();
        let error = pass(&ir, &inputs, &mut budget).err().unwrap();
        assert_eq!(error.2.code, "F1502");
        let mut exact = cost;
        pass(&ir, &inputs, &mut exact).unwrap();
        assert_eq!(exact, 0);
    }

    #[test]
    fn distinct_domain_limit_charges_only_insertions() {
        let mut budget = InputBudget::default();
        let mut rows = vec![];
        for i in 0..MAX_ROWS {
            assert!(budget.record(&mut rows, vec![Range::literal(i as i128)]));
        }
        assert!(budget.record(&mut rows, vec![Range::literal(0)]));
        assert_eq!(budget.stored, MAX_ROWS);
        assert_eq!(budget.processed, MAX_ROWS + 1);
        assert!(!budget.record(&mut rows, vec![Range::literal(MAX_ROWS as i128)]));
        assert_eq!(rows.len(), MAX_ROWS);
        assert_eq!(budget.stored, MAX_ROWS);
        assert_eq!(budget.edges, MAX_ROWS + 2);
    }

    #[test]
    fn duplicates_still_charge_coordinate_work() {
        let mut budget = InputBudget::default();
        let row = vec![Range::literal(1); 2];
        let mut rows = vec![];
        for _ in 0..crate::budget::TOKENS / 2 {
            assert!(budget.record(&mut rows, row.clone()));
        }
        assert!(!budget.record(&mut rows, row));
        assert_eq!(budget.stored, 2);
    }

    fn replay(text: &str) -> Coverage {
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        // Coverage on these fixtures does not grant authorization or replace
        // the other source checks that run before numeric replay.
        let ir = TypedProject::resolve(&parsed, &imports, [0; 32]).unwrap();
        check(&ir).unwrap()
    }

    #[test]
    fn subtraction_keeps_full_width_extrema_before_native_admission() {
        let text = "
            type Wide = natural where itself <= 18446744073709551615
            type Half = natural where itself <= 9223372036854775807
            type Minimum = integer where itself == -9223372036854775808
            type Bit = integer where itself >= 0 && itself <= 1
            function wide(x:Wide,y:Wide)->Half {
                if y > x { return 0 }
                return x - y
            }
            function below(x:Minimum,y:Bit)->integer { return x - y }";
        let coverage = replay(text);
        assert_eq!(
            coverage.expr_bounds[&text.find("- y").unwrap()],
            Range(0, i128::from(u64::MAX)).bounds()
        );
        assert!(coverage
            .forge_checked
            .iter()
            .any(|o| o.offset == text.find("- y").unwrap() && o.kind == "return"));
        assert!(coverage
            .forge_checked
            .iter()
            .any(|o| o.offset == text.rfind("- y").unwrap() && o.kind == "arithmetic"));
    }

    #[test]
    fn comparison_facts_stay_with_their_operands_and_arm() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            function sibling(a:MaxU64, b:MaxU64) -> natural {
                if a >= b { return a - b } else { return a - b }
            }
            function distinct(a:MaxU64, b:MaxU64, c:MaxU64) -> natural {
                if a >= b { return a - c } else { return 0 }
            }
            function unchecked(a:MaxU64, b:MaxU64) -> natural {
                if a + 1 <= b { return b - a } else { return 0 }
            }";
        let coverage = replay(text);
        let has = |entries: &[Obligation], offset| {
            entries
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic")
        };
        assert!(has(&coverage.proved, text.find("- b").unwrap()));
        for site in [text.rfind("- b"), text.find("- c"), text.find("- a")] {
            let site = site.unwrap();
            assert!(has(&coverage.forge_checked, site));
            assert!(!has(&coverage.proved, site));
        }
    }

    #[test]
    fn chained_bounds_do_not_escape_or_turn_disequality_into_order() {
        let text = "
            type Word = natural where itself <= 65535
            function sibling(a:Word, b:Word, c:Word) -> natural {
                if a >= b {
                    if b >= c { return a - c } else { return a - c }
                } else { return 0 }
            }
            function unordered(x:Word, y:Word, z:Word) -> natural {
                if x >= y {
                    if y != z { return x - z } else { return 0 }
                } else { return 0 }
            }
            function contradictory(p:Word, q:Word, r:Word) -> natural {
                if p >= q {
                    if q >= r {
                        if r > p { return p - r } else { return 0 }
                    } else { return 0 }
                } else { return 0 }
            }";
        let coverage = replay(text);
        let has = |entries: &[Obligation], offset| {
            entries
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic")
        };
        assert!(has(&coverage.proved, text.find("- c").unwrap()));
        for site in [text.rfind("- c"), text.find("- z"), text.find("- r")] {
            let site = site.unwrap();
            assert!(has(&coverage.forge_checked, site));
            assert!(!has(&coverage.proved, site));
        }
    }

    #[test]
    fn residue_coverage_requires_the_correct_class_and_safe_intermediates() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            type EvenSample = natural where itself <= 5 && itself != 1 && itself != 3 && itself != 5
            function independent(n:MaxU64, m:MaxU64) -> EvenSample {
                bind a to n % 3
                bind b to m % 3
                return a + b
            }
            function shifted(n:MaxU64) -> EvenSample {
                bind a to n % 3
                bind b to a + 1
                return a + b
            }
            function divide(n:MaxU64) -> EvenSample { return (n % 3) * 2 / 2 }
            function overflow(n:MaxU64) -> EvenSample { return (n + n) - (n + n) }";
        let coverage = replay(text);
        for expression in ["+ b", "/ 2", "- (n + n)"] {
            for (offset, _) in text.match_indices(expression) {
                assert!(coverage
                    .forge_checked
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "return" }));
                assert!(!coverage
                    .proved
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "return" }));
            }
        }
    }

    #[test]
    fn repeated_arithmetic_requires_the_same_operator_and_checked_inputs() {
        let text = "
            type Word = natural where itself <= 65535
            function operands(a:Word, b:Word) -> natural { return (a % 3) - (b % 3) }
            function operator(n:Word) -> natural { return (n % 3) - (n / 3) }
            function unchecked(n:Word, d:Word) -> natural { return (n % d) - (n % d) }
            function source_value(n:Word) -> natural { return n % 3 }
            function calls(n:Word) -> natural { return source_value(n) - source_value(n) }";
        let coverage = replay(text);
        let sites = ["- (b", "- (n /", "- (n % d)", "% d", "- source_value"];
        for site in sites {
            assert!(text.contains(site));
            for (offset, _) in text.match_indices(site) {
                assert!(coverage
                    .forge_checked
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "arithmetic" }));
                assert!(!coverage
                    .proved
                    .iter()
                    .any(|entry| { entry.offset == offset && entry.kind == "arithmetic" }));
            }
        }
    }

    #[test]
    fn operand_order_only_disappears_for_checked_commutative_operations() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            type Positive = natural where itself > 0 && itself <= 65535
            function quotients(a:Positive, b:Positive) -> natural {
                return (a / b) - (b / a)
            }
            function remainders(a:Positive, b:Positive) -> natural {
                return (a % b) - (b % a)
            }
            function overflow(n:MaxU64) -> natural { return (n * 2) - (2 * n) }";
        let coverage = replay(text);
        for site in ["/ b", "/ a", "% b", "% a"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
        for site in ["- (b /", "- (b %", "* 2", "* n", "- (2"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .forge_checked
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
            assert!(!coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
    }

    #[test]
    fn grouping_preserves_multiplicity_and_intermediate_checks() {
        let text = "
            type Small = natural where itself <= 3
            function different_terms(a:Small, b:Small, c:Small) -> natural {
                return ((a + b) + b) - (a + (b + c))
            }
            function unsafe_group() -> natural { return ((18446744073709551615 * 2) * 0) - (18446744073709551615 * (2 * 0)) }";
        let coverage = replay(text);
        for site in ["- (a", "* 2", "- (18446744073709551615"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .forge_checked
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
            assert!(!coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
        let offset = text.find("* (2 * 0)").unwrap();
        assert!(coverage
            .proved
            .iter()
            .any(|e| e.offset == offset && e.kind == "arithmetic"));
    }

    #[test]
    fn distribution_keeps_coefficients_and_written_overflow_checks() {
        let text = "
            type Small = natural where itself <= 3
            function different_polynomials(a:Small, b:Small, c:Small) -> natural {
                return (a * (b + c)) - ((a * b) + (a * b))
            }
            function overflow() -> natural { return (18446744073709551615 * (2 - 1)) - ((18446744073709551615 * 2) - 18446744073709551615) }";
        let coverage = replay(text);
        for site in ["- ((a", "* 2", "- ((18446744073709551615"] {
            let offset = text.find(site).unwrap();
            assert!(coverage
                .forge_checked
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
            assert!(!coverage
                .proved
                .iter()
                .any(|e| e.offset == offset && e.kind == "arithmetic"));
        }
        let offset = text.find("* (2 - 1)").unwrap();
        assert!(coverage
            .proved
            .iter()
            .any(|e| e.offset == offset && e.kind == "arithmetic"));
    }

    #[test]
    fn offsets_require_the_same_evaluated_origin_and_checked_operands() {
        let text = "
            type MaxU64 = natural where itself <= 18446744073709551615
            type BelowMax = natural where itself < 65535
            function id(n:MaxU64) -> natural { return n }
            function separate(a:MaxU64, b:MaxU64) -> natural { return a - b }
            function overflow(n:MaxU64) -> natural { return (n + 1) - (n + 1) }
            function underflow(n:BelowMax) -> natural { return n - (n + 1) }
            function calls(a:MaxU64, b:MaxU64) -> natural { return id(a) - id(b) }
            function reuse(n:MaxU64) -> natural { bind a to id(n) return a - a }";
        let coverage = replay(text);
        for expression in ["- b", "- (n + 1)", "- id(b)"] {
            let sites: Vec<_> = text
                .match_indices(expression)
                .map(|(offset, _)| offset)
                .collect();
            assert!(!sites.is_empty());
            for site in sites {
                assert!(
                    coverage
                        .forge_checked
                        .iter()
                        .any(|entry| { entry.offset == site && entry.kind == "arithmetic" }),
                    "{expression} at {site}"
                );
            }
        }
        assert!(coverage.proved.iter().any(|entry| {
            entry.offset == text.find("- a").unwrap() && entry.kind == "arithmetic"
        }));
    }

    #[test]
    fn refuses_to_reuse_a_named_postcondition_from_shadow() {
        let text = "
            type Word = natural where itself <= 65535
            type Positive = natural where itself > 0 && itself <= 65535
            function assume(n:Word) -> Positive ! {Shadow} { shadow { return n } }
            function use(n:Word) -> natural ! {Shadow} { return 7 / assume(n) }";
        let coverage = replay(text);
        assert_eq!(coverage.trusted_returns.len(), 1);
        assert!(coverage.forge_checked.iter().any(|entry| {
            entry.offset == text.find("/ assume").unwrap() && entry.kind == "arithmetic"
        }));
    }
}
