use crate::{
    lexer::Token,
    parser::{
        Block, BorrowKind, Exit, Expression, Function, Program, Refinement, SignatureType,
        Statement,
    },
    solver, Diagnostic,
};
use std::collections::{HashMap, HashSet};

// A missing refinement represents the complete primitive u16 domain.
type Domain<'a> = Option<&'a Refinement<'a>>;
pub(crate) const UNSEEN_WORD_SOURCE: Resource<'static> = Resource {
    name: "UnseenSource<u16>",
    declaration: None,
};
pub(crate) const FILE_READ: Resource<'static> = Resource {
    name: "FileRead",
    declaration: None,
};
pub(crate) const FILE_HANDLE: Resource<'static> = Resource {
    name: "FileHandle",
    declaration: None,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Resource<'a> {
    pub(crate) name: &'a str,
    pub(crate) declaration: Option<usize>,
}

#[derive(Clone, Copy)]
pub(crate) enum Type<'a> {
    Integer(Domain<'a>),
    Bool,
    SecretBool,
    Secret,

    Resource(Resource<'a>),
    Reference(Resource<'a>, BorrowKind),
}

fn failure(domain: Domain<'_>, value: u64) -> Option<String> {
    if value > u16::MAX.into() {
        return Some(format!("{value} is outside u16 (0..=65535)"));
    }
    for (op, bound) in &domain?.conditions {
        let holds = match op.text {
            ">=" => value >= *bound,
            ">" => value > *bound,
            "<=" => value <= *bound,
            "<" => value < *bound,
            "==" => value == *bound,
            "!=" => value != *bound,
            _ => unreachable!("parser accepts only comparison operators"),
        };
        if !holds {
            return Some(format!("{value} violates itself {} {bound}", op.text));
        }
    }
    None
}

// A conjunction of comparisons against constants defines an interval minus holes.
fn inhabited(ty: &Refinement<'_>) -> bool {
    let mut lower = 0u128;
    let mut end = u128::from(u16::MAX) + 1;
    let mut excluded = HashSet::new();
    for (op, bound) in &ty.conditions {
        let n = u128::from(*bound);
        match op.text {
            ">=" => lower = lower.max(n),
            ">" => lower = lower.max(n + 1),
            "<" => end = end.min(n),
            "<=" => end = end.min(n + 1),
            "==" => {
                lower = lower.max(n);
                end = end.min(n + 1);
            }
            "!=" => {
                excluded.insert(n);
            }
            _ => unreachable!("parser validates comparisons"),
        }
    }
    lower < end
        && end - lower
            > excluded
                .into_iter()
                .filter(|n| (lower..end).contains(n))
                .count() as u128
}
mod evidence;
pub(crate) use evidence::verify_call_record;
mod flow;
pub(crate) use flow::Origins;
pub mod native;
pub(crate) mod typed;
use typed::{BindingDecl, Body, Contract, End, Instruction, Local, Term, TermKind, TypedFunction};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Effect {
    Console,
    Disk,
    Network,
    Clock,
    Random,
    Env,
    Shadow,
}

impl Effect {
    pub(crate) fn resolve(site: Token<'_>) -> Result<Self, Diagnostic> {
        Ok(match site.text {
            "Console" => Self::Console,
            "Disk" => Self::Disk,
            "Network" => Self::Network,
            "Clock" => Self::Clock,
            "Random" => Self::Random,
            "Env" => Self::Env,
            "Shadow" => Self::Shadow,
            _ => return Err(site.error("unknown capability")),
        })
    }
}

pub struct VerifiedProject<'a> {
    typed: typed::TypedProject<'a>,
    trusted: Vec<Token<'a>>,
    flows: HashMap<usize, flow::Origins>,
    numeric: crate::council::semantic::numeric::Coverage,
}

impl<'a> VerifiedProject<'a> {
    pub fn return_flows(&self) -> serde_json::Value {
        self.typed.functions.iter().map(|f| {
            let id = f.contract.name.offset;
            let origins = self.flows[&id];
            (id.to_string(), serde_json::json!({"secret":f.contract.result.protected(),
                "may_depend_on_arguments":origins.arguments,"may_depend_on_external_state":origins.external,
                "may_depend_on_trusted_refinement":origins.assumption}))
        }).collect()
    }
    pub fn numeric_evidence(&self) -> impl serde::Serialize + '_ {
        &self.numeric
    }

    pub fn call_evidence(&self) -> serde_json::Value {
        serde_json::json!({"bounds":self.typed.bounds,"sites":self.typed.sites})
    }
    pub fn trusted_sites(&self) -> &[Token<'a>] {
        &self.trusted
    }
}

pub fn check<'a>(
    project: &crate::project::AdmittedProject<'a>,
) -> Result<VerifiedProject<'a>, Diagnostic> {
    let programs = project.programs();
    let imports = project.imports();
    let mut trusted = Vec::new();
    for (program, &allowed) in project.authorizations() {
        for function in &program.functions {
            let declares_shadow = function
                .effects
                .iter()
                .find(|effect| effect.text == "Shadow");
            let start = trusted.len();
            shadow_sites(&function.body, &mut trusted);
            for site in &trusted[start..] {
                if !allowed {
                    return Err(site.property("F1001","authorization","shadow blocks are disabled by default and require a distributor-authorized project snapshot"));
                }
                if declares_shadow.is_none() {
                    return Err(site.property(
                        "F1001",
                        "authorization",
                        "shadow block requires the function to declare ! {Shadow}",
                    ));
                }
            }
            if let Some(effect) = declares_shadow.filter(|_| !allowed) {
                return Err(effect.property(
                    "F1001",
                    "authorization",
                    "Shadow requires module approval",
                ));
            }
        }
    }
    let typed = typed::TypedProject::resolve(programs, imports, project.source_digest())?;
    let budget = std::rc::Rc::new(crate::budget::Verification::default());
    let checker = Checker { typed: &typed };
    for function in &typed.functions {
        let mut state = State {
            budget: budget.clone(),
            ..State::default()
        };
        for &(declaration, _) in &function.contract.parameters {
            let value = state.fresh(declaration.name, declaration.ty);
            state.bind(declaration, value)?;
        }
        checker.block(&function.contract, &function.body, state)?;
    }
    crate::council::semantic::replay(&typed, project, &trusted)?;
    let numeric = crate::council::semantic::numeric::check(&typed)?;
    let flows = flow::summaries(&typed);
    crate::council::semantic::verify_flows(&typed, &flows)?;
    Ok(VerifiedProject {
        typed,
        trusted,
        flows,
        numeric,
    })
}

fn check_call_limits(
    programs: &[Program<'_>],
    edges: Vec<(usize, usize)>,
) -> Result<HashMap<usize, (usize, usize)>, Diagnostic> {
    let mut incoming = HashMap::new();
    let mut outgoing = HashMap::<usize, Vec<usize>>::new();
    let functions: Vec<_> = programs
        .iter()
        .flat_map(|p| &p.functions)
        .map(|f| f.name)
        .collect();
    for f in &functions {
        incoming.insert(f.offset, 0usize);
    }
    for &(caller, callee) in &edges {
        outgoing.entry(caller).or_default().push(callee);
        *incoming.get_mut(&callee).expect("resolved callee") += 1;
    }
    let mut ready: Vec<_> = functions
        .iter()
        .filter(|f| incoming[&f.offset] == 0)
        .map(|f| f.offset)
        .collect();
    let mut depth = HashMap::new();
    let mut order = Vec::with_capacity(functions.len());
    while let Some(caller) = ready.pop() {
        order.push(caller);
        let next = depth.get(&caller).copied().unwrap_or(1usize) + 1;
        for &callee in outgoing.get(&caller).into_iter().flatten() {
            let longest = depth.entry(callee).or_insert(next);
            *longest = (*longest).max(next);
            let remaining = incoming.get_mut(&callee).expect("resolved callee");
            *remaining -= 1;
            if *remaining == 0 {
                ready.push(callee);
            }
        }
    }
    for f in &functions {
        if incoming[&f.offset] != 0 {
            return Err(f.property(
                "F1501",
                "termination",
                "recursive call graph requires a termination proof",
            ));
        }
        if depth.get(&f.offset).copied().unwrap_or(1) > 64 {
            return Err(f.property(
                "F1502",
                "resource-limit",
                "static call depth exceeds the 64-frame limit",
            ));
        }
    }
    // Every call site contributes separately, including sites in both arms
    // of a conditional. Reverse topological order gives a conservative
    // invocation bound independent of optimizations and runtime inputs.
    let mut calls = HashMap::<usize, usize>::new();
    for caller in order.into_iter().rev() {
        let mut total = 1usize;
        for callee in outgoing.get(&caller).into_iter().flatten() {
            total += calls[callee];
            if total > 1_000_000 {
                return Err(Diagnostic(
                    caller,
                    1,
                    crate::Message {
                        text: "static execution budget exceeds one million function invocations"
                            .into(),
                        code: "F1502",
                        category: "resource-limit",
                        details: None,
                    },
                ));
            }
        }
        calls.insert(caller, total);
    }
    let bounds: HashMap<_, _> = functions
        .iter()
        .map(|f| {
            (
                f.offset,
                (depth.get(&f.offset).copied().unwrap_or(1), calls[&f.offset]),
            )
        })
        .collect();
    if !valid_call_bounds(&bounds, &edges) {
        return Err(Diagnostic(
            0,
            1,
            "invalid static call-bound evidence".into(),
        ));
    }
    Ok(bounds)
}

// Check local inequalities against the resolver's original call sites. Strictly
// increasing frame ranks rule out cycles. Each caller pays for itself and
// every callee invocation, including repeated calls to the same declaration.
fn valid_call_bounds(bounds: &HashMap<usize, (usize, usize)>, edges: &[(usize, usize)]) -> bool {
    let mut remaining = HashMap::with_capacity(bounds.len());
    for (&id, &(rank, cost)) in bounds {
        if !(1..=64).contains(&rank) || !(1..=1_000_000).contains(&cost) {
            return false;
        }
        remaining.insert(id, cost - 1);
    }
    for &(caller, callee) in edges {
        let (Some(&(rank, _)), Some(&(next, cost))) = (bounds.get(&caller), bounds.get(&callee))
        else {
            return false;
        };
        let available = remaining.get_mut(&caller).expect("validated caller");
        if rank >= next || cost > *available {
            return false;
        }
        *available -= cost;
    }
    true
}

#[cfg(test)]
mod call_bound_tests {
    use super::*;

    #[test]
    fn checks_rank_and_cost_for_each_resolved_call_site() {
        let bounds = HashMap::from([(0, (1, 3)), (1, (2, 1))]);
        assert!(valid_call_bounds(&bounds, &[(0, 1), (0, 1)]));
        assert!(!valid_call_bounds(&bounds, &[(0, 1); 3]));
        assert!(!valid_call_bounds(&bounds, &[(0, 0)]));
        assert!(!valid_call_bounds(&bounds, &[(0, 2)]));
        for invalid in [(0, 1), (65, 1), (1, 0), (1, 1_000_001)] {
            assert!(!valid_call_bounds(&HashMap::from([(0, invalid)]), &[]));
        }
    }
}
fn shadow_sites<'a>(block: &Block<'a>, sites: &mut Vec<Token<'a>>) {
    match &block.exit {
        Exit::Shadow(site, _) => sites.push(*site),
        Exit::If { yes, no, .. } | Exit::When { yes, no, .. } => {
            shadow_sites(yes, sites);
            shadow_sites(no, sites);
        }
        Exit::Open {
            success, failure, ..
        } => {
            shadow_sites(success, sites);
            shadow_sites(failure, sites);
        }
        Exit::Return(_) => {}
    }
}
fn collect<'a>(
    program: &'a Program<'a>,
    imports: &'a HashMap<String, usize>,
) -> Result<Module<'a>, Diagnostic> {
    let mut types = HashMap::from([
        ("u16", Type::Integer(None)),
        ("bool", Type::Bool),
        (FILE_HANDLE.name, Type::Resource(FILE_HANDLE)),
        (FILE_READ.name, Type::Resource(FILE_READ)),
    ]);
    for resource in &program.resources {
        if matches!(resource.text, "Unseen" | "UnseenSource") {
            return Err(resource.error("reserved secret type name"));
        }
        if types
            .insert(
                resource.text,
                Type::Resource(Resource {
                    name: resource.text,
                    declaration: Some(resource.offset),
                }),
            )
            .is_some()
        {
            return Err(resource.error("duplicate type"));
        }
    }
    for ty in &program.types {
        if matches!(ty.name.text, "Unseen" | "UnseenSource") {
            return Err(ty.name.error("reserved secret type name"));
        }
        if ty.base.text != "u16" {
            return Err(ty.base.error("only u16 refinement bases are supported"));
        }
        if !inhabited(ty) {
            return Err(ty.name.property(
                "F1101",
                "refinement",
                "empty refinement: no u16 satisfies these conditions",
            ));
        }
        if types
            .insert(ty.name.text, Type::Integer(Some(ty)))
            .is_some()
        {
            return Err(ty.name.error("duplicate type"));
        }
    }
    let mut functions = HashMap::new();
    for f in &program.functions {
        if f.name.text == "UnseenSource" {
            return Err(f.name.error("UnseenSource is a host-issued capability"));
        }
        if f.name.text == "Unseen" {
            return Err(f.name.error("Unseen is a built-in constructor"));
        }
        if functions.insert(f.name.text, f).is_some() {
            return Err(f.name.error("duplicate function"));
        }
    }
    Ok(Module {
        types,
        functions,
        imports,
    })
}

#[derive(Clone)]
enum Value<'a> {
    Integer(String),
    Bool(String),
    SecretBool,
    Secret,
    Resource(Resource<'a>),
    Reference(Resource<'a>, BorrowKind),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ownership {
    Copy,
    Affine,
    Linear,
}

impl Type<'_> {
    fn protected(self) -> bool {
        matches!(self, Self::Secret | Self::SecretBool)
    }

    fn ownership(self) -> Ownership {
        match self {
            Self::Integer(_) | Self::Bool | Self::Reference(_, BorrowKind::Shared) => {
                Ownership::Copy
            }
            Self::Reference(_, BorrowKind::Exclusive) | Self::Secret | Self::SecretBool => {
                Ownership::Affine
            }
            Self::Resource(_) => Ownership::Linear,
        }
    }
    fn contract_error(
        &self,
        site: Token<'_>,
        expected: Type<'_>,
        message: String,
        spelling: SignatureType<'_>,
    ) -> Diagnostic {
        let (code, category) = match (self, expected) {
            (Self::Integer(_), Type::Integer(_)) => ("F1104", "refinement"),
            (Self::Secret | Self::SecretBool, _) | (_, Type::Secret | Type::SecretBool) => {
                ("F1302", "confidentiality")
            }
            _ => ("F1203", "ownership"),
        };
        let actual = match self {
            Self::Integer(_) => "u16".into(),
            Self::Secret => "Unseen<u16>".into(),
            Self::Bool => "bool".into(),
            Self::SecretBool => "Unseen<bool>".into(),
            Self::Resource(r) => r.name.into(),
            Self::Reference(r, k) => format!("{}{}", k.prefix(), r.name),
        };
        site.property(code, category, message).evidence(
            serde_json::json!({"expected_type":spelling.to_string(),"actual_type":actual}),
        )
    }
    fn base_mismatch(self, ty: Type<'_>) -> Option<String> {
        match (self, ty) {
            (Type::Secret, Type::Secret)
            | (Type::Bool, Type::Bool)
            | (Type::SecretBool, Type::SecretBool) => None,
            (Type::SecretBool, Type::Secret) | (Type::Secret, Type::SecretBool) => {
                Some("protected scalar types differ".into())
            }
            (Type::Secret | Type::SecretBool, _) => {
                Some("secret value cannot become a public value".into())
            }
            (_, Type::Secret | Type::SecretBool) => Some(
                "expected a secret value, use Unseen(value) with the matching public scalar type"
                    .into(),
            ),
            (Type::Reference(a, m), Type::Reference(b, k)) if a == b && m == k => None,
            (_, Type::Reference(b, BorrowKind::Shared)) => {
                Some(format!("expected a shared reference to '{}'", b.name))
            }
            (_, Type::Reference(b, BorrowKind::Exclusive)) => {
                Some(format!("expected an exclusive reference to '{}'", b.name))
            }
            (Type::Reference(a, _), _) => Some(format!(
                "a reference to '{}' cannot transfer ownership or produce an integer",
                a.name
            )),
            (Type::Resource(a), Type::Resource(b)) if a == b => None,
            (Type::Resource(a), Type::Resource(b)) => Some(format!(
                "resource type '{}' differs from '{}'",
                a.name, b.name
            )),
            (Type::Resource(a), Type::Integer(_)) => Some(format!(
                "resource '{}' cannot be used as an integer",
                a.name
            )),
            (Type::Integer(_), Type::Resource(b)) => {
                Some(format!("an integer cannot produce resource '{}'", b.name))
            }
            (Type::Integer(_), Type::Integer(_)) => None,
            (Type::Bool, _) | (_, Type::Bool) => Some(
                "bool requires a Boolean value; implicit scalar conversions are unsupported".into(),
            ),
        }
    }
}
impl<'a> Value<'a> {
    fn base_type(&self) -> Type<'a> {
        match self {
            Self::Integer(_) => Type::Integer(None),
            Self::Resource(r) => Type::Resource(*r),
            Self::Reference(r, k) => Type::Reference(*r, *k),
            Self::Secret => Type::Secret,
            Self::Bool(_) => Type::Bool,
            Self::SecretBool => Type::SecretBool,
        }
    }
    fn integer(&self, t: Token<'_>) -> Result<&str, Diagnostic> {
        match self {
            Self::Integer(term) => Ok(term),
            Self::Secret => Err(t.property(
                "F1301",
                "confidentiality",
                "secret values cannot be used in arithmetic",
            )),
            _ => Err(t.error("arithmetic requires an integer")),
        }
    }
}

#[derive(Clone)]
struct Binding<'a> {
    declaration: BindingDecl<'a>,
    value: Value<'a>,
    moved: bool,
}

#[derive(Clone, Default)]
struct State<'a> {
    budget: std::rc::Rc<crate::budget::Verification>,
    locals: HashMap<usize, Binding<'a>>,
    // Owner binding offsets borrowed by calls whose arguments are still being evaluated.
    loans: Vec<(usize, BorrowKind)>,
    // Generated solver names use unique source offsets. Source identifiers never enter SMT.
    facts: String,
}

impl<'a> State<'a> {
    fn fresh(&mut self, site: Token<'_>, ty: Type<'a>) -> Value<'a> {
        match ty {
            Type::Resource(name) => Value::Resource(name),
            Type::Secret => Value::Secret,
            Type::SecretBool => Value::SecretBool,
            Type::Bool => {
                let var = format!("v{}", site.offset);
                self.facts
                    .push_str(&format!("(declare-const {var} Bool)\n"));
                Value::Bool(var)
            }
            Type::Reference(name, kind) => Value::Reference(name, kind),
            Type::Integer(domain) => {
                let var = format!("v{}", site.offset);
                self.facts.push_str(&format!(
                    "(declare-const {var} Int)\n(assert {})\n",
                    solver::domain(domain, &var)
                ));
                Value::Integer(var)
            }
        }
    }

    fn bind(&mut self, declaration: BindingDecl<'a>, value: Value<'a>) -> Result<(), Diagnostic> {
        let name = declaration.name;
        if value.base_type().base_mismatch(declaration.ty).is_some() {
            return Err(name.error("evaluated value disagrees with resolved binding type"));
        }
        if self
            .locals
            .insert(
                name.offset,
                Binding {
                    declaration,
                    value,
                    moved: false,
                },
            )
            .is_some()
        {
            return Err(name.error("duplicate local or parameter"));
        }
        Ok(())
    }

    fn take(&mut self, local: Local<'_>) -> Result<Value<'a>, Diagnostic> {
        let site = local.site;
        let id = local.declaration.name.offset;
        let binding = self
            .locals
            .get_mut(&id)
            .ok_or_else(|| site.error("unknown parameter or local"))?;
        if binding.moved {
            let kind = if binding.declaration.ty.protected() {
                "secret"
            } else {
                "resource"
            };
            return Err(site.property(
                "F1201",
                "ownership",
                format!("{kind} '{}' already moved", site.text),
            ));
        }
        let moves = binding.declaration.ty.ownership() != Ownership::Copy;
        if moves && self.loans.iter().any(|(owner, _)| *owner == id) {
            return Err(site.property(
                "F1202",
                "borrow",
                format!("cannot move '{}' while it is borrowed", site.text),
            ));
        }
        binding.moved = moves;
        Ok(binding.value.clone())
    }

    fn borrow(&mut self, local: Local<'_>, kind: BorrowKind) -> Result<Value<'a>, Diagnostic> {
        let site = local.site;
        let id = local.declaration.name.offset;
        let binding = self
            .locals
            .get(&id)
            .ok_or_else(|| site.error("unknown parameter or local"))?;
        if binding.moved {
            return Err(site.property(
                "F1201",
                "ownership",
                format!("resource '{}' already moved", site.text),
            ));
        }
        let resource = match binding.declaration.ty {
            Type::Resource(name) | Type::Reference(name, BorrowKind::Exclusive) => name,
            Type::Reference(name, BorrowKind::Shared) if kind == BorrowKind::Shared => name,
            Type::Reference(_, BorrowKind::Shared) => {
                return Err(site.error("a shared reference cannot grant exclusive access"))
            }
            Type::Integer(_) | Type::Bool => {
                return Err(site.error("borrowing currently requires a linear resource"))
            }
            Type::Secret | Type::SecretBool => {
                return Err(site.error("secret values cannot be borrowed in this prototype"))
            }
        };
        if kind == BorrowKind::Exclusive && !binding.declaration.writable {
            return Err(
                site.error("lend requires a mutable local declared with start or a lend parameter")
            );
        }
        if self.loans.iter().any(|(owner, active)| {
            *owner == id && (*active == BorrowKind::Exclusive || kind == BorrowKind::Exclusive)
        }) {
            return Err(site.property(
                "F1202",
                "borrow",
                format!("conflicting borrow of '{}'", site.text),
            ));
        }
        self.loans.push((id, kind));
        Ok(Value::Reference(resource, kind))
    }

    fn violation(
        &self,
        value: &Value<'_>,
        ty: Type<'_>,
        t: Token<'_>,
    ) -> Result<Option<String>, Diagnostic> {
        if let Some(reason) = value.base_type().base_mismatch(ty) {
            return Ok(Some(reason));
        }
        match (value, ty) {
            (Value::Integer(term), Type::Integer(domain)) => {
                if t.kind == "number" && self.facts.is_empty() {
                    // With no path assumptions, the singleton literal domain is exact.
                    return Ok(failure(domain, t.integer()?));
                }
                let query = crate::budget::smt(format_args!(
                    "{}(define-fun x () Int {term})\n(assert (not {}))",
                    self.facts,
                    solver::domain(domain, "x")
                ))
                .map_err(|e| t.property("F1502", "resource-limit", e))?;
                let Some(model) = solver::model(&self.budget, &query, &["x"])
                    .map_err(|e| t.property("F1103", "solver", e))?
                else {
                    return Ok(None);
                };
                let n = model[0];
                let reason = failure(domain, n)
                    .ok_or_else(|| t.error("Z3 returned an inconsistent counterexample"))?;
                Ok(Some(if t.kind == "number" {
                    reason
                } else {
                    format!("counterexample {} = {n}; {reason}", t.text)
                }))
            }
            _ => Ok(None),
        }
    }
}

impl<'a> Expression<'a> {
    pub(crate) fn site(&self) -> Token<'a> {
        match self {
            Self::Atom(t)
            | Self::Borrow(t, _)
            | Self::Binary(t, ..)
            | Self::Acquire(t, _)
            | Self::Call(_, t, _) => *t,
        }
    }
}

struct Module<'a> {
    types: HashMap<&'a str, Type<'a>>,
    functions: HashMap<&'a str, &'a Function<'a>>,
    imports: &'a HashMap<String, usize>,
}

impl<'a> Module<'a> {
    fn signature_type(&self, ty: SignatureType<'_>) -> Result<Type<'a>, Diagnostic> {
        if ty.name.text == "UnseenSource" {
            if ty.borrow.is_some() {
                return Err(ty.name.error("UnseenSource must be owned"));
            }
            if !ty.inner.is_some_and(|t| t.text == "u16") {
                return Err(ty.name.error("UnseenSource currently supports only u16"));
            }
            return Ok(Type::Resource(UNSEEN_WORD_SOURCE));
        }
        if let Some(inner) = ty.inner {
            if ty.borrow.is_some() {
                return Err(ty.name.error("secret references are unsupported"));
            }
            if inner.text == "bool" {
                return Ok(Type::SecretBool);
            }
            if inner.text != "u16" {
                return Err(inner.error("secret types currently support only u16 and bool"));
            }
            return Ok(Type::Secret);
        }
        let base = self.resolve(ty.name)?;
        let Some(kind) = ty.borrow else {
            return Ok(base);
        };
        match base {
            Type::Resource(name) => Ok(Type::Reference(name, kind)),
            _ => Err(ty
                .name
                .error("reference parameters currently require a linear resource type")),
        }
    }
    fn resolve(&self, t: Token<'_>) -> Result<Type<'a>, Diagnostic> {
        self.types
            .get(t.text)
            .copied()
            .ok_or_else(|| t.error(format!("unknown or unsupported type '{}'", t.text)))
    }
}
struct Checker<'a, 'r> {
    typed: &'r typed::TypedProject<'a>,
}
impl<'a> Checker<'a, '_> {
    fn block(
        &self,
        function: &Contract<'a>,
        block: &Body<'a>,
        mut state: State<'a>,
    ) -> Result<(), Diagnostic> {
        for statement in &block.statements {
            match statement {
                Instruction::Bind(declaration, value) => {
                    let evaluated = self.eval(function, value, &mut state)?;
                    state.bind(*declaration, evaluated)?;
                }
                Instruction::Close { site, handle } => {
                    require_disk(function, *site, "Disk.close")?;
                    if !matches!(state.take(*handle)?, Value::Resource(resource) if resource == FILE_HANDLE)
                    {
                        return Err(handle.site.error("Disk.close requires an owned FileHandle"));
                    }
                }
            }
        }
        let (guard, yes, no) = match &block.exit {
            End::Open {
                site,
                permit,
                result,
                success,
                failure,
            } => {
                require_disk(function, *site, "Disk.open")?;
                if !matches!(state.take(*permit)?, Value::Reference(resource, BorrowKind::Shared) if resource == FILE_READ)
                {
                    return Err(permit.site.property(
                        "F1402",
                        "authority",
                        "Disk.open requires a shared FileRead authority for the target file",
                    ));
                }
                let mut opened = state.clone();
                opened.bind(*result, Value::Resource(FILE_HANDLE))?;
                self.block(function, success, opened)?;
                return self.block(function, failure, state);
            }
            End::When { condition, yes, no } => {
                let Value::Bool(guard) = self.eval(function, condition, &mut state)? else {
                    return Err(condition.site.error("guard requires a public bool"));
                };
                (guard, yes, no)
            }
            End::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => {
                let Some(Binding {
                    value: Value::Integer(term),
                    ..
                }) = state.locals.get(&local.declaration.name.offset)
                else {
                    return Err(local.site.error("guard requires an integer"));
                };
                (format!("({} {term} {bound})", comparison.smt()), yes, no)
            }
            End::Return { value, trusted } => {
                let site = value.site;
                let value = self.eval(function, value, &mut state)?;
                if let Some(binding) = state
                    .locals
                    .values()
                    .filter(|b| b.declaration.ty.ownership() == Ownership::Linear && !b.moved)
                    .min_by_key(|b| b.declaration.name.offset)
                {
                    let name = binding.declaration.name;
                    return Err(name.error(format!(
                        "resource '{}' leaves scope without a move",
                        name.text
                    )));
                }
                let mut target = function.result;
                if trusted.is_some() && matches!(target, Type::Integer(_)) {
                    target = Type::Integer(None);
                }
                if let Some(reason) = state.violation(&value, target, site)? {
                    let result = function.result_spelling;
                    return Err(value.base_type().contract_error(
                        site,
                        target,
                        format!(
                            "cannot return '{result}': {reason}
help: return a value satisfying the declared result type '{result}'"
                        ),
                        result,
                    ));
                }
                return Ok(());
            }
        };
        let mut then_state = state.clone();
        then_state.facts.push_str(&format!(
            "(assert {guard})
"
        ));
        self.block(function, yes, then_state)?;
        state.facts.push_str(&format!(
            "(assert (not {guard}))
"
        ));
        self.block(function, no, state)
    }

    fn eval(
        &self,
        function: &Contract<'a>,
        expr: &Term<'a>,
        state: &mut State<'a>,
    ) -> Result<Value<'a>, Diagnostic> {
        let site = expr.site;
        match &expr.kind {
            TermKind::Bool(value) => Ok(Value::Bool(value.to_string())),
            TermKind::Word(value) => Ok(Value::Integer(value.to_string())),
            TermKind::Read(local) => state.take(*local),
            TermKind::Acquire(arg) => {
                let source = self.eval(function, arg, state)?;
                if !matches!(source, Value::Resource(r) if r == UNSEEN_WORD_SOURCE) {
                    return Err(site.error("UnseenSource.read requires an owned UnseenSource<u16>"));
                }
                Ok(Value::Secret)
            }
            TermKind::Borrow(..) => {
                Err(site.error("pass an explicit borrow directly as a function argument"))
            }
            TermKind::Wrap(arg) => {
                let value = self.eval(function, arg, state)?;
                if matches!(value, Value::Bool(_)) {
                    return Ok(Value::SecretBool);
                }
                if let Some(reason) = state.violation(&value, Type::Integer(None), arg.site)? {
                    return Err(arg
                        .site
                        .error(format!("cannot wrap as Unseen<u16>: {reason}")));
                }
                Ok(Value::Secret)
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                let callee = &self.typed.functions[*target].contract;
                for &(declaration, effect) in &callee.effects {
                    if !function.allows(effect) {
                        return Err(site.property(
                            "F1401",
                            "effect",
                            format!(
                                "calling '{}' requires capability '{}' in '{}'
help: use a callee whose effects fit the caller's contract",
                                callee.name.text, declaration.text, function.name.text
                            ),
                        ));
                    }
                }
                let outer_loans = state.loans.len();
                for (arg, &(parameter, spelling)) in arguments.iter().zip(&callee.parameters) {
                    let value = match arg.kind {
                        TermKind::Borrow(owner, kind) => state.borrow(owner, kind)?,
                        _ => self.eval(function, arg, state)?,
                    };
                    if let Some(reason) = state.violation(&value, parameter.ty, arg.site)? {
                        return Err(value.base_type().contract_error(
                            arg.site,
                            parameter.ty,
                            format!(
                                "argument '{}' requires '{spelling}': {reason}",
                                parameter.name.text
                            ),
                            spelling,
                        ));
                    }
                }
                state.loans.truncate(outer_loans);
                Ok(state.fresh(site, callee.result))
            }
            TermKind::Compare(comparison, left, right) => {
                let lhs = self.eval(function, left, state)?;
                let rhs = self.eval(function, right, state)?;
                if expr.ty.protected() {
                    return Ok(Value::SecretBool);
                }
                let (a, b) = match (&lhs, &rhs) {
                    (Value::Bool(a), Value::Bool(b)) | (Value::Integer(a), Value::Integer(b)) => {
                        (a, b)
                    }
                    _ => return Err(site.error("incompatible comparison operands")),
                };
                let cmp = comparison.smt();
                let var = format!("v{}", site.offset);
                state.facts.push_str(&format!(
                    "(declare-const {var} Bool)
(assert (= {var} ({cmp} {a} {b})))
"
                ));
                Ok(Value::Bool(var))
            }
            TermKind::Arithmetic(operation, left, right) => {
                use native::Arithmetic::*;
                let lhs = self.eval(function, left, state)?;
                let rhs = self.eval(function, right, state)?;
                let a = lhs.integer(left.site)?;
                let b = rhs.integer(right.site)?;
                let operator = operation.smt();
                let term = format!("({operator} {a} {b})");
                let mut required = solver::domain(None, &term);
                if matches!(operation, Divide | Remainder) {
                    required = format!("(and (distinct {b} 0) {required})");
                }
                let query = crate::budget::smt(format_args!(
                    "{}(define-fun a () Int {a})
(define-fun b () Int {b})
(assert (not {required}))",
                    state.facts
                ))
                .map_err(|e| site.property("F1502", "resource-limit", e))?;
                if let Some(values) = solver::model(&state.budget, &query, &["a", "b"])
                    .map_err(|e| site.property("F1103", "solver", e))?
                {
                    let (a, b) = (values[0], values[1]);
                    if a > 65535 || b > 65535 {
                        return Err(site.error("inconsistent operand in Z3 model"));
                    }
                    let reason = match operation {
                        Divide | Remainder if b == 0 => Some("divisor is zero".into()),
                        Subtract if a < b => Some(format!("{a} - {b} is below zero")),
                        Add => failure(None, a + b),
                        Multiply => failure(None, a * b),
                        _ => None,
                    }
                    .ok_or_else(|| {
                        site.error("Z3 returned an inconsistent arithmetic counterexample")
                    })?;
                    return Err(site.property("F1102", "arithmetic", format!("{a} {} {b}; {reason}", site.text))
                        .evidence(serde_json::json!({"counterexample":{"left":a,"operator":site.text,"right":b}})));
                }
                let var = format!("v{}", site.offset);
                state.facts.push_str(&format!(
                    "(declare-const {var} Int)
(assert (= {var} {term}))
"
                ));
                Ok(Value::Integer(var))
            }
        }
    }
}

fn require_disk(f: &Contract<'_>, site: Token<'_>, operation: &str) -> Result<(), Diagnostic> {
    if f.allows(Effect::Disk) {
        Ok(())
    } else {
        Err(site.property(
            "F1401",
            "effect",
            format!("{operation} requires capability 'Disk'"),
        ))
    }
}

fn check_literal(expr: &Expression<'_>) -> Result<(), Diagnostic> {
    if let Expression::Atom(t) = expr {
        if t.kind == "number" {
            if let Some(reason) = failure(None, t.integer()?) {
                return Err(t.error(reason));
            }
        }
    }
    Ok(())
}
