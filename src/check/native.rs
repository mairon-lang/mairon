pub mod arrays;
use super::{Body, End, Instruction, Term, TermKind, Type, VerifiedProject};
use crate::{lexer::Token, parser, Diagnostic};
use std::collections::BTreeMap;

/// Mathematical whole-number family, independent of machine representation width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum NumFamily {
    Natural,
    Integer,
}

impl NumFamily {
    pub fn name(self) -> &'static str {
        match self {
            Self::Natural => "natural",
            Self::Integer => "integer",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "natural" => Some(Self::Natural),
            "integer" => Some(Self::Integer),
            _ => None,
        }
    }
}

/// Finite inclusive mathematical bounds `[lo, hi]` with `lo <= hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Bounds {
    pub lo: i128,
    pub hi: i128,
}

impl Bounds {
    pub const fn new(lo: i128, hi: i128) -> Option<Self> {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    pub const fn singleton(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    pub const fn contains_value(self, v: i128) -> bool {
        self.lo <= v && v <= self.hi
    }
}

/// Sound 64-bit native comparison strategy for two bounded mathematical domains.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompareStrategy {
    Unsigned64,
    Signed64,
}

/// Select a sound 64-bit native comparison strategy preserving mathematical
/// equality, inequality, and order across `a` and `b`.
///
/// A single 64-bit x86-64 `CMP` preserves mathematical comparison semantics
/// if and only if both operands lie in a common 64-bit domain:
/// - `Unsigned64`: both operands fit in `[0, u64::MAX]`.
/// - `Signed64`: both operands fit in `[i64::MIN, i64::MAX]`.
///
/// Returns `None` when one operand may be negative while the other may exceed
/// `i64::MAX`, in which case a single 64-bit comparison cannot preserve
/// mathematical equality or ordering.
pub fn compare_strategy(a: Bounds, b: Bounds) -> Option<CompareStrategy> {
    if IntRep::U64.contains(a) && IntRep::U64.contains(b) {
        Some(CompareStrategy::Unsigned64)
    } else if IntRep::I64.contains(a) && IntRep::I64.contains(b) {
        Some(CompareStrategy::Signed64)
    } else {
        None
    }
}

/// Internal native integer representation inferred from established finite bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum IntRep {
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
}

impl IntRep {
    /// Select the most compact conventional native representation (8..64 bits)
    /// containing every value in `bounds`. Entirely nonnegative `integer` domains
    /// may use an unsigned internal representation.
    pub fn for_bounds(bounds: Bounds) -> Option<Self> {
        if bounds.lo > bounds.hi {
            return None;
        }
        if bounds.lo >= 0 {
            if bounds.hi <= i128::from(u8::MAX) {
                Some(Self::U8)
            } else if bounds.hi <= i128::from(u16::MAX) {
                Some(Self::U16)
            } else if bounds.hi <= i128::from(u32::MAX) {
                Some(Self::U32)
            } else if bounds.hi <= i128::from(u64::MAX) {
                Some(Self::U64)
            } else {
                None
            }
        } else if bounds.lo >= i128::from(i8::MIN) && bounds.hi <= i128::from(i8::MAX) {
            Some(Self::I8)
        } else if bounds.lo >= i128::from(i16::MIN) && bounds.hi <= i128::from(i16::MAX) {
            Some(Self::I16)
        } else if bounds.lo >= i128::from(i32::MIN) && bounds.hi <= i128::from(i32::MAX) {
            Some(Self::I32)
        } else if bounds.lo >= i128::from(i64::MIN) && bounds.hi <= i128::from(i64::MAX) {
            Some(Self::I64)
        } else {
            None
        }
    }

    pub const fn bytes(self) -> u32 {
        match self {
            Self::U8 | Self::I8 => 1,
            Self::U16 | Self::I16 => 2,
            Self::U32 | Self::I32 => 4,
            Self::U64 | Self::I64 => 8,
        }
    }

    pub const fn signed(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
    }

    pub const fn min(self) -> i128 {
        match self {
            Self::U8 | Self::U16 | Self::U32 | Self::U64 => 0,
            Self::I8 => i8::MIN as i128,
            Self::I16 => i16::MIN as i128,
            Self::I32 => i32::MIN as i128,
            Self::I64 => i64::MIN as i128,
        }
    }

    pub const fn max(self) -> i128 {
        match self {
            Self::U8 => u8::MAX as i128,
            Self::U16 => u16::MAX as i128,
            Self::U32 => u32::MAX as i128,
            Self::U64 => u64::MAX as i128,
            Self::I8 => i8::MAX as i128,
            Self::I16 => i16::MAX as i128,
            Self::I32 => i32::MAX as i128,
            Self::I64 => i64::MAX as i128,
        }
    }

    pub const fn contains(self, bounds: Bounds) -> bool {
        self.min() <= bounds.lo && bounds.hi <= self.max()
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
        }
    }
}

/// Exact checked Euclidean whole-number arithmetic in `i128`.
pub fn eval_arithmetic(op: Arithmetic, a: i128, b: i128) -> Option<i128> {
    match op {
        Arithmetic::Add => a.checked_add(b),
        Arithmetic::Subtract => a.checked_sub(b),
        Arithmetic::Multiply => a.checked_mul(b),
        Arithmetic::Divide => (b != 0).then(|| a.checked_div_euclid(b)).flatten(),
        Arithmetic::Remainder => (b != 0).then(|| a.checked_rem_euclid(b)).flatten(),
    }
}

pub fn eval_negate(a: i128) -> Option<i128> {
    a.checked_neg()
}

// Only this child of the verifier constructs a native program. Its expressions
// have public scalar types, and all name operands refer to resolved IDs.
pub struct Program {
    source_digest: [u8; 32],
    entry: usize,
    modules: Vec<Module>,
    functions: Vec<Function>,
    refinements: Vec<NumRefinement>,
}
impl Program {
    pub fn source_digest(&self) -> &[u8; 32] {
        &self.source_digest
    }
    pub fn entry(&self) -> usize {
        self.entry
    }
    pub fn functions(&self) -> &[Function] {
        &self.functions
    }

    pub fn modules(&self) -> &[Module] {
        &self.modules
    }

    pub fn refinements(&self) -> &[NumRefinement] {
        &self.refinements
    }

    pub(crate) fn has_assignments(&self) -> bool {
        self.functions.iter().any(|f| f.body.has_assignments())
    }

    pub(crate) fn has_continuations(&self) -> bool {
        self.functions
            .iter()
            .any(|f| f.body.has_continuations() || f.body.cyclic())
    }

    pub(crate) fn uses_unit(&self) -> bool {
        uses_unit(&self.functions)
    }

    pub fn entry_expression(&self) -> Option<&Expr> {
        let [function] = self.functions() else {
            return None;
        };
        if self.modules.len() != 1
            || !self.modules[0].imports.is_empty()
            || function.exported
            || !self.refinements.is_empty()
            || function.id != self.entry
            || !function.parameters.is_empty()
            || !function.body.bindings.is_empty()
        {
            return None;
        }
        match &function.body.exit {
            Exit::Return(expr) => Some(expr),
            _ => None,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Scalar {
    Num(NumFamily),
    Bool,
    Unit,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Signature {
    Num(NumFamily),
    Refined(NumFamily, usize),
    Bool,
    Unit,
}
impl Signature {
    pub fn scalar(self) -> Scalar {
        match self {
            Self::Num(f) | Self::Refined(f, _) => Scalar::Num(f),
            Self::Bool => Scalar::Bool,
            Self::Unit => Scalar::Unit,
        }
    }

    pub fn family(self) -> Option<NumFamily> {
        match self {
            Self::Num(f) | Self::Refined(f, _) => Some(f),
            Self::Bool | Self::Unit => None,
        }
    }
}

pub(crate) fn uses_unit(functions: &[Function]) -> bool {
    functions.iter().any(|f| {
        f.result == Signature::Unit || f.parameters.iter().any(|(_, ty)| *ty == Signature::Unit)
    })
}

/// Module index is its position in the captured project. Only direct imports
/// grant access to exported functions. Alias names are bound by source replay.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Module {
    pub imports: Vec<usize>,
}
impl Module {
    pub fn resolved(aliases: &std::collections::HashMap<String, usize>) -> Self {
        let mut imports: Vec<_> = aliases.values().copied().collect();
        imports.sort_unstable();
        imports.dedup();
        Self { imports }
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NumRefinement {
    pub id: usize,
    pub module: usize,
    pub family: NumFamily,
    pub conditions: Vec<(Comparison, i128)>,
}

impl NumRefinement {
    pub fn lower(module: usize, source: &parser::Refinement) -> Result<Self, Diagnostic> {
        let family = NumFamily::from_name(source.base.text).ok_or_else(|| {
            source
                .base
                .error("refinement base must be natural or integer")
        })?;
        Ok(Self {
            id: source.name.offset,
            module,
            family,
            conditions: source
                .conditions
                .iter()
                .map(|(op, bound)| Ok((Comparison::resolve(*op)?, *bound)))
                .collect::<Result<_, Diagnostic>>()?,
        })
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Function {
    pub id: usize,
    pub module: usize,
    pub exported: bool,
    pub parameters: Vec<(usize, Signature)>,
    pub result: Signature,
    pub body: Block,
}
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block {
    /// Ordered definitions of logical versions. A plain entry is an inferred
    /// immutable declaration. Other entries carry a checked transition.
    pub bindings: Vec<(usize, Expr)>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub transitions: BTreeMap<usize, BindingTransition>,
    pub exit: Exit,
}

#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum BindingTransition {
    Declare {
        writable: bool,
        annotation: Option<Signature>,
    },
    Set {
        binding: usize,
        previous: usize,
    },
}

/// An ordinary simultaneous edge assignment. No arithmetic proof data.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Carry {
    pub binding: usize,
    pub input: usize,
    pub output: usize,
}

impl Block {
    pub(crate) fn cyclic(&self) -> bool {
        match &self.exit {
            Exit::Loop { .. } => true,
            Exit::Join { branch, next, .. } => {
                next.cyclic()
                    || branch
                        .arms()
                        .is_some_and(|arms| arms.iter().any(|b| b.cyclic()))
            }
            Exit::When { yes, no, .. } | Exit::If { yes, no, .. } => yes.cyclic() || no.cyclic(),
            _ => false,
        }
    }

    fn may_resume(&self) -> bool {
        match &self.exit {
            Exit::Loop { next, .. } => next.may_resume(),
            Exit::Resume => true,
            Exit::Join {
                branch,
                next,
                joins,
            } => branch.terminating_literal_arm(joins, next).is_none() && next.may_resume(),
            Exit::When { yes, no, .. } | Exit::If { yes, no, .. } => {
                yes.may_resume() || no.may_resume()
            }
            Exit::Transfer { .. } | Exit::Unreachable | Exit::Return(_) => false,
        }
    }

    pub(crate) fn has_continuations(&self) -> bool {
        match &self.exit {
            Exit::Loop { .. } | Exit::Join { .. } | Exit::Resume => true,
            Exit::When { yes, no, .. } | Exit::If { yes, no, .. } => {
                yes.has_continuations() || no.has_continuations()
            }
            Exit::Transfer { .. } | Exit::Unreachable | Exit::Return(_) => false,
        }
    }

    pub(crate) fn has_transitions(&self) -> bool {
        !self.transitions.is_empty()
            || match &self.exit {
                Exit::When { yes, no, .. } | Exit::If { yes, no, .. } => {
                    yes.has_transitions() || no.has_transitions()
                }
                Exit::Loop { .. } | Exit::Join { .. } => true,
                Exit::Transfer { .. } | Exit::Unreachable | Exit::Return(_) | Exit::Resume => false,
            }
    }

    pub(crate) fn has_assignments(&self) -> bool {
        self.transitions
            .values()
            .any(|t| matches!(t, BindingTransition::Set { .. }))
            || match &self.exit {
                Exit::When { yes, no, .. } | Exit::If { yes, no, .. } => {
                    yes.has_assignments() || no.has_assignments()
                }
                Exit::Join {
                    branch,
                    next,
                    joins,
                } => {
                    !joins.is_empty()
                        || branch
                            .arms()
                            .is_some_and(|arms| arms.iter().any(|arm| arm.has_assignments()))
                        || next.has_assignments()
                }
                Exit::Loop { .. } => true,
                Exit::Transfer { .. } | Exit::Unreachable | Exit::Return(_) | Exit::Resume => false,
            }
    }
}
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Exit {
    Transfer {
        leaves: bool,
        versions: Vec<(usize, usize)>,
    },
    Loop {
        proof: Certificate,
        site: usize,
        carried: Vec<Carry>,
        condition: Expr,
        body: Box<Block>,
        next: Box<Block>,
    },
    Unreachable,
    Resume,
    Join {
        branch: Box<Exit>,
        joins: Vec<JoinValue>,
        next: Box<Block>,
    },
    Return(Expr),
    When {
        condition: Expr,
        yes: Box<Block>,
        no: Box<Block>,
    },
    If {
        local: usize,
        comparison: Comparison,
        bound: i128,
        yes: Box<Block>,
        no: Box<Block>,
    },
}
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sum {
    pub left: usize,
    pub right: usize,
    pub total: i128,
}

/// Proof rules carry propositions in carried-coordinate order.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, Default)]
#[serde(deny_unknown_fields)]
pub enum Certificate {
    #[default]
    Missing,
    Indexed(Vec<Bounds>),
    Inductive {
        intervals: Vec<Option<Bounds>>,
        sums: Vec<Sum>,
    },
}
#[derive(Default)]
pub(crate) struct Evidence(pub std::collections::HashMap<usize, Certificate>);
impl Exit {
    pub(crate) fn attach_domains(&mut self, domains: &Evidence) {
        match self {
            Self::Join { branch, next, .. } => {
                branch.attach_domains(domains);
                next.exit.attach_domains(domains);
            }
            Self::Loop {
                site,
                proof,
                body,
                next,
                ..
            } => {
                *proof = domains.0.get(site).cloned().unwrap_or_default();
                body.exit.attach_domains(domains);
                next.exit.attach_domains(domains);
            }
            Self::When { yes, no, .. } | Self::If { yes, no, .. } => {
                yes.exit.attach_domains(domains);
                no.exit.attach_domains(domains);
            }
            _ => (),
        }
    }

    pub(crate) fn only_backedges(&self, allow_return: bool) -> bool {
        match self {
            Self::Resume | Self::Transfer { leaves: false, .. } => true,
            Self::Return(_) => allow_return,
            Self::Join { branch, next, .. } => {
                branch.only_backedges(allow_return) && next.exit.only_backedges(allow_return)
            }
            Self::When { yes, no, .. } | Self::If { yes, no, .. } => {
                yes.exit.only_backedges(allow_return) && no.exit.only_backedges(allow_return)
            }
            _ => false,
        }
    }
    /// A literal selector has no observable evaluation. This rule only
    /// removes an empty, unreachable fallthrough at the end of a region.
    pub(crate) fn terminating_literal_arm(
        &self,
        joins: &[JoinValue],
        next: &Block,
    ) -> Option<usize> {
        if !joins.is_empty()
            || !next.bindings.is_empty()
            || !next.transitions.is_empty()
            || !matches!(next.exit, Exit::Resume)
        {
            return None;
        }
        let Self::When {
            condition: Expr::Bool(value),
            yes,
            no,
        } = self
        else {
            return None;
        };
        let selected = if *value { yes } else { no };
        (!selected.may_resume()).then_some(usize::from(!value))
    }

    pub(crate) fn arms(&self) -> Option<[&Block; 2]> {
        match self {
            Self::If { yes, no, .. } | Self::When { yes, no, .. } => Some([yes, no]),
            _ => None,
        }
    }

    pub(crate) fn narrow(&self) -> Option<(usize, Comparison, i128)> {
        match self {
            Self::If {
                local,
                comparison,
                bound,
                ..
            } => Some((*local, *comparison, *bound)),
            Self::When { condition, .. } => condition.narrow(),
            _ => None,
        }
    }
}

impl Expr {
    pub(crate) fn narrow(&self) -> Option<(usize, Comparison, i128)> {
        match self {
            Self::Compare(op, left, right) => match (&**left, &**right) {
                (Expr::Local(local), Expr::Constant(bound)) => Some((*local, *op, *bound)),
                (Expr::Constant(bound), Expr::Local(local)) => Some((*local, op.swapped(), *bound)),
                _ => None,
            },
            _ => None,
        }
    }
}

#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct JoinValue {
    pub binding: usize,
    pub version: usize,
    pub incoming: [Option<usize>; 2],
}
#[derive(Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Expr {
    Constant(i128),
    Bool(bool),
    Unit,
    Negate(Box<Expr>),
    Compare(Comparison, Box<Expr>, Box<Expr>),
    Local(usize),
    Call(usize, CallKind, Vec<Expr>),
    Binary(Arithmetic, Box<Expr>, Box<Expr>),
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum CallKind {
    Local,
    Imported,
}
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Comparison {
    Equal,
    Unequal,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

pub struct CredentialEntry {
    source_digest: [u8; 32],
    result: u16,
    steps: Vec<ProtectedStep>,
}
const MAX_PROTECTED_STEPS: usize = 1024;
/// Each step consumes the sole live protected value. Comparisons are total;
/// their protected result is never released by the hosted return rule.
#[derive(Clone, Copy)]
pub enum ProtectedStep {
    Move(Scalar),
    Compare(Scalar, Comparison),
}
impl ProtectedStep {
    pub fn evidence(self) -> u8 {
        match self {
            Self::Move(Scalar::Num(_)) => 1,
            Self::Move(Scalar::Bool) => 2,
            Self::Move(Scalar::Unit) => unreachable!("hosted moves require a protected scalar"),
            Self::Compare(ty, op) => {
                let base = match ty {
                    Scalar::Num(_) => 16,
                    Scalar::Bool => 32,
                    Scalar::Unit => unreachable!("hosted comparisons require a protected scalar"),
                };
                base + match op {
                    Comparison::Equal => 0,
                    Comparison::Unequal => 1,
                    Comparison::Less => 2,
                    Comparison::LessEqual => 3,
                    Comparison::Greater => 4,
                    Comparison::GreaterEqual => 5,
                }
            }
        }
    }
}
impl CredentialEntry {
    pub fn source_digest(&self) -> &[u8; 32] {
        &self.source_digest
    }
    pub fn result(&self) -> u16 {
        self.result
    }
    pub fn steps(&self) -> &[ProtectedStep] {
        &self.steps
    }
}

impl VerifiedProject<'_> {
    /// Recognize the one supported protected entry *after* source admission,
    /// type checking and ownership verification. Other cases follow the
    /// rejecting projection. The argument must resolve to this grant.
    pub fn credential_entry(&self) -> Option<CredentialEntry> {
        let [function] = self.typed.functions.as_slice() else {
            return None;
        };
        let contract = &function.contract;
        let [(parameter, _)] = contract.parameters.as_slice() else {
            return None;
        };
        if !matches!(parameter.ty, Type::SecretSource(_))
            || !contract.is_entry()
            || !contract.effects.is_empty()
            || !matches!(contract.result, Type::Num(NumFamily::Natural, _))
        {
            return None;
        }
        let [Instruction::Bind(
            first,
            Term {
                kind: TermKind::Acquire(input),
                ..
            },
        ), rest @ ..] = function.body.statements.as_slice()
        else {
            return None;
        };
        let TermKind::Read(local) = input.kind else {
            return None;
        };
        if local.declaration.name.offset != parameter.name.offset {
            return None;
        }
        let End::Return {
            value:
                Term {
                    kind: TermKind::Literal(result),
                    ..
                },
            trusted: None,
        } = function.body.exit
        else {
            return None;
        };
        let result = u16::try_from(result).ok()?;

        let mut current = first.name.offset;
        let mut ty = Scalar::Num(NumFamily::Natural);
        let mut steps = Vec::new();
        for stmt in rest {
            if steps.len() == MAX_PROTECTED_STEPS {
                return None;
            }
            let Instruction::Bind(declaration, value) = stmt else {
                return None;
            };
            let before = steps.len();
            ty = Self::protected_expression(value, current, ty, &mut steps)?;
            if before == steps.len() {
                steps.push(ProtectedStep::Move(ty));
            }
            current = declaration.name.offset;
        }
        Some(CredentialEntry {
            result,
            steps,
            source_digest: self.typed.source_digest,
        })
    }

    // Follow the single protected operand down to the resolved live slot.
    // Only literal siblings may disappear during hosted erasure.
    fn protected_expression(
        expr: &Term,
        current: usize,
        ty: Scalar,
        steps: &mut Vec<ProtectedStep>,
    ) -> Option<Scalar> {
        match &expr.kind {
            TermKind::Read(local) if local.declaration.name.offset == current => Some(ty),
            TermKind::Compare(comparison, left, right) => {
                let literal_kind = |expr: &Term| match expr.kind {
                    TermKind::Literal(v) if (0..=i128::from(u16::MAX)).contains(&v) => {
                        Some(Scalar::Num(NumFamily::Natural))
                    }
                    TermKind::Bool(_) => Some(Scalar::Bool),
                    _ => None,
                };
                let (operand, literal) = match (literal_kind(left), literal_kind(right)) {
                    (Some(kind), None) => (right, kind),
                    (None, Some(kind)) => (left, kind),
                    _ => return None,
                };
                let input = Self::protected_expression(operand, current, ty, steps)?;
                if input != literal || steps.len() >= MAX_PROTECTED_STEPS {
                    return None;
                }
                steps.push(ProtectedStep::Compare(input, *comparison));
                Some(Scalar::Bool)
            }
            _ => None,
        }
    }

    pub fn native(&self) -> Result<Program, Diagnostic> {
        let entry = self
            .typed
            .functions
            .iter()
            .map(|f| &f.contract)
            .find(|f| f.is_entry())
            .ok_or_else(|| {
                Diagnostic(
                    0,
                    1,
                    "native builds require function main() returning a bounded whole number or unit".into(),
                )
            })?;
        if entry
            .parameters
            .iter()
            .any(|(b, _)| matches!(b.ty, Type::SecretSource(_)))
        {
            return Err(entry.name.error("unsupported hosted credential operation: use a single read, protected moves or total comparisons with public literals, and a public literal return"));
        }
        if !entry.parameters.is_empty() || !matches!(entry.result, Type::Num(_, _) | Type::Unit) {
            return Err(entry.name.error(
                "native entry must have signature function main() -> natural, integer or unit",
            ));
        }
        let mut functions = Vec::new();
        for f in &self.typed.functions {
            let contract = &f.contract;
            if let Some((effect, _)) = contract.effects.first() {
                return Err(effect.error("native builds currently support only pure functions"));
            }
            let scalar = |ty: Type| match ty {
                Type::Num(family, None) => Ok(Signature::Num(family)),
                Type::Num(family, Some(ty)) => Ok(Signature::Refined(family, ty.name.offset)),
                Type::Bool => Ok(Signature::Bool),
                Type::Unit => Ok(Signature::Unit),
                Type::Secret(..) | Type::SecretBool => Err(contract
                    .name
                    .error("native secret handling requires backend support for zeroization")),
                _ => Err(contract
                    .name
                    .error("native builds currently support only pure public scalars")),
            };
            functions.push(Function {
                id: contract.name.offset,
                module: contract.module,
                exported: contract.exported,
                parameters: contract
                    .parameters
                    .iter()
                    .map(|(binding, _)| Ok((binding.name.offset, scalar(binding.ty)?)))
                    .collect::<Result<_, Diagnostic>>()?,
                result: scalar(contract.result)?,
                body: {
                    let mut b = self.typed.native_block(&f.body)?;
                    b.exit.attach_domains(&self.numeric.evidence);
                    b
                },
            });
        }
        Ok(Program {
            source_digest: self.typed.source_digest,
            entry: entry.name.offset,
            modules: self.typed.imports.iter().map(Module::resolved).collect(),
            functions,
            refinements: self
                .typed
                .refinements
                .iter()
                .map(|&(module, ty)| NumRefinement::lower(module, ty))
                .collect::<Result<_, _>>()?,
        })
    }
}

impl super::typed::TypedProject<'_> {
    pub(crate) fn native_block(&self, block: &Body<'_>) -> Result<Block, Diagnostic> {
        self.native_region(&block.statements, &block.exit, 0)
    }

    fn native_region(
        &self,
        statements: &[Instruction<'_>],
        exit: &End<'_>,
        depth: usize,
    ) -> Result<Block, Diagnostic> {
        let mut bindings = Vec::new();
        let mut transitions = BTreeMap::new();
        for (index, statement) in statements.iter().enumerate() {
            match statement {
                Instruction::Bind(declaration, value) => {
                    let id = declaration.name.offset;
                    bindings.push((id, self.native_expr(value)?));
                    if declaration.writable || declaration.annotation.is_some() {
                        let annotation = if declaration.annotation.is_some() {
                            Some(match declaration.ty {
                                Type::Num(f, None) => Signature::Num(f),
                                Type::Num(f, Some(r)) => Signature::Refined(f, r.name.offset),
                                Type::Bool => Signature::Bool,
                                _ => {
                                    return Err(declaration
                                        .name
                                        .error("unsupported public binding contract"))
                                }
                            })
                        } else {
                            None
                        };
                        transitions.insert(
                            id,
                            BindingTransition::Declare {
                                writable: declaration.writable,
                                annotation,
                            },
                        );
                    }
                }
                Instruction::Set(target, value) => {
                    let id = target.site.offset;
                    bindings.push((id, self.native_expr(value)?));
                    transitions.insert(
                        id,
                        BindingTransition::Set {
                            binding: target.declaration.name.offset,
                            previous: target.version,
                        },
                    );
                }
                Instruction::Loop {
                    site,
                    condition,
                    body,
                    carried,
                } => {
                    if depth >= 64 {
                        return Err(site.error("native loop nesting exceeds 64 levels"));
                    }
                    return Ok(Block {
                        bindings,
                        transitions,
                        exit: Exit::Loop {
                            proof: Default::default(),
                            site: site.offset,
                            carried: carried.clone(),
                            condition: self.native_expr(condition)?,
                            body: Box::new(self.native_region(
                                &body.statements,
                                &body.exit,
                                depth + 1,
                            )?),
                            next: Box::new(self.native_region(
                                &statements[index + 1..],
                                exit,
                                depth + 1,
                            )?),
                        },
                    });
                }
                Instruction::Close { site, .. } => {
                    return Err(site.error("native file operations are unsupported"))
                }
                Instruction::Branch {
                    site,
                    branch,
                    joins,
                } => {
                    if depth >= 64 {
                        return Err(
                            site.error("native conditional continuation nesting exceeds 64 levels")
                        );
                    }
                    return Ok(Block {
                        bindings,
                        transitions,
                        exit: Exit::Join {
                            branch: Box::new(self.native_exit(branch, depth + 1)?),
                            joins: joins
                                .iter()
                                .map(|join| JoinValue {
                                    binding: join.binding,
                                    version: join.version,
                                    incoming: join.incoming,
                                })
                                .collect(),
                            next: Box::new(self.native_region(
                                &statements[index + 1..],
                                exit,
                                depth + 1,
                            )?),
                        },
                    });
                }
            }
        }
        Ok(Block {
            bindings,
            transitions,
            exit: self.native_exit(exit, depth)?,
        })
    }

    fn native_exit(&self, exit: &End<'_>, depth: usize) -> Result<Exit, Diagnostic> {
        Ok(match exit {
            End::Unreachable(_) => Exit::Unreachable,
            End::Transfer {
                leaves, versions, ..
            } => Exit::Transfer {
                leaves: *leaves,
                versions: versions.iter().map(|(&a, &b)| (a, b)).collect(),
            },
            End::Fallthrough { .. } => Exit::Resume,
            End::Return {
                value,
                trusted: None,
            } => Exit::Return(self.native_expr(value)?),
            End::Return {
                trusted: Some(site),
                ..
            } => return Err(site.error("native shadow blocks are unsupported")),
            End::When { condition, yes, no } => Exit::When {
                condition: self.native_expr(condition)?,
                yes: Box::new(self.native_region(&yes.statements, &yes.exit, depth + 1)?),
                no: Box::new(self.native_region(&no.statements, &no.exit, depth + 1)?),
            },
            End::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => Exit::If {
                local: local.version,
                comparison: *comparison,
                bound: *bound,
                yes: Box::new(self.native_region(&yes.statements, &yes.exit, depth + 1)?),
                no: Box::new(self.native_region(&no.statements, &no.exit, depth + 1)?),
            },
            End::Open { site, .. } => {
                return Err(site.error("native file operations are unsupported"))
            }
        })
    }

    pub(crate) fn native_expr(&self, expr: &Term<'_>) -> Result<Expr, Diagnostic> {
        if expr.ty.protected() {
            return Err(expr
                .site
                .error("native secret handling requires backend support for zeroization"));
        }
        Ok(match &expr.kind {
            TermKind::Update(_)
            | TermKind::Record(_)
            | TermKind::Select(_)
            | TermKind::Array(_)
            | TermKind::Length(..) => {
                return Err(expr.site.error("native array access is unsupported"))
            }
            TermKind::Literal(value) => Expr::Constant(*value),
            TermKind::Bool(value) => Expr::Bool(*value),
            TermKind::Unit => Expr::Unit,
            TermKind::Negate(inner) => Expr::Negate(Box::new(self.native_expr(inner)?)),
            TermKind::Read(local) => Expr::Local(local.version),
            TermKind::Call {
                target,
                kind,
                arguments,
            } => Expr::Call(
                self.functions[*target].contract.name.offset,
                *kind,
                arguments
                    .iter()
                    .map(|arg| self.native_expr(arg))
                    .collect::<Result<_, _>>()?,
            ),
            TermKind::Acquire(_) | TermKind::Wrap(_) => {
                return Err(expr.site.error("unsupported native secret operation"))
            }
            TermKind::Borrow(..) => return Err(expr.site.error("native borrows are unsupported")),
            TermKind::Compare(op, a, b) => Expr::Compare(
                *op,
                Box::new(self.native_expr(a)?),
                Box::new(self.native_expr(b)?),
            ),
            TermKind::Arithmetic(op, a, b) => Expr::Binary(
                *op,
                Box::new(self.native_expr(a)?),
                Box::new(self.native_expr(b)?),
            ),
        })
    }
}

impl Comparison {
    pub(crate) fn swapped(self) -> Self {
        match self {
            Self::Less => Self::Greater,
            Self::LessEqual => Self::GreaterEqual,
            Self::Greater => Self::Less,
            Self::GreaterEqual => Self::LessEqual,
            Self::Equal | Self::Unequal => self,
        }
    }

    pub(crate) fn resolve(op: Token<'_>) -> Result<Self, Diagnostic> {
        Ok(match op.text {
            "==" => Comparison::Equal,
            "!=" => Comparison::Unequal,
            "<" => Comparison::Less,
            "<=" => Comparison::LessEqual,
            ">" => Comparison::Greater,
            ">=" => Comparison::GreaterEqual,
            _ => return Err(op.error("unsupported native comparison")),
        })
    }
    pub(super) fn smt(self) -> &'static str {
        match self {
            Self::Equal => "=",
            Self::Unequal => "distinct",
            Self::Less => "<",
            Self::LessEqual => "<=",
            Self::Greater => ">",
            Self::GreaterEqual => ">=",
        }
    }

    pub(crate) fn negated(self) -> Self {
        match self {
            Self::Equal => Self::Unequal,
            Self::Unequal => Self::Equal,
            Self::Less => Self::GreaterEqual,
            Self::LessEqual => Self::Greater,
            Self::Greater => Self::LessEqual,
            Self::GreaterEqual => Self::Less,
        }
    }
}
impl Arithmetic {
    pub(crate) fn resolve(op: Token<'_>) -> Result<Self, Diagnostic> {
        Ok(match op.text {
            "+" => Arithmetic::Add,
            "-" => Arithmetic::Subtract,
            "*" => Arithmetic::Multiply,
            "/" => Arithmetic::Divide,
            "%" => Arithmetic::Remainder,
            _ => return Err(op.error("unsupported native arithmetic")),
        })
    }
    pub(super) fn smt(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Subtract => "-",
            Self::Multiply => "*",
            Self::Divide => "div",
            Self::Remainder => "mod",
        }
    }
}
