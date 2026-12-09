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
const UNSEEN_WORD_SOURCE: Resource<'static> = Resource {
    name: "UnseenSource<u16>",
    declaration: None,
};
const FILE_READ: Resource<'static> = Resource {
    name: "FileRead",
    declaration: None,
};
const FILE_HANDLE: Resource<'static> = Resource {
    name: "FileHandle",
    declaration: None,
};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Resource<'a> {
    name: &'a str,
    declaration: Option<usize>,
}

#[derive(Clone, Copy)]
enum Type<'a> {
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
pub mod native;
mod typed;

struct TypedFunction<'a> {
    module: usize,
    syntax: &'a Function<'a>,
    result: Type<'a>,
    parameters: Vec<Type<'a>>,
    entry: bool,
}

pub struct VerifiedProject<'a> {
    typed: typed::TypedProject<'a>,
    trusted: Vec<Token<'a>>,
    flows: HashMap<usize, flow::Origins>,
}

impl<'a> VerifiedProject<'a> {
    pub fn return_flows(&self) -> serde_json::Value {
        self.typed.functions.iter().map(|f| {
            let id = f.syntax.name.offset;
            let origins = self.flows[&id];
            (id.to_string(), serde_json::json!({"secret":matches!(f.result, Type::Secret | Type::SecretBool),
                "may_depend_on_arguments":origins.arguments,"may_depend_on_external_state":origins.external,
                "may_depend_on_trusted_refinement":origins.assumption}))
        }).collect()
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
    let typed = typed::TypedProject::resolve(programs, imports)?;
    let budget = std::rc::Rc::new(crate::budget::Verification::default());
    let checker = Checker { typed: &typed };
    for function in &typed.functions {
        let f = function.syntax;
        let mut state = State {
            budget: budget.clone(),
            ..State::default()
        };
        for ((name, ty), parameter) in f.parameters.iter().zip(&function.parameters) {
            let value = state.fresh(*name, *parameter);
            state.bind(*name, value, ty.borrow == Some(BorrowKind::Exclusive))?;
        }
        checker.block(function, &f.body, state)?;
    }
    let flows = flow::summaries(&typed);
    Ok(VerifiedProject {
        typed,
        trusted,
        flows,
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
        let mut effects = HashSet::new();
        for effect in &f.effects {
            match effect.text {
                "Disk" | "Network" | "Console" | "Clock" | "Random" | "Env" | "Shadow" => (),
                _ => return Err(effect.error("unknown capability")),
            }
            if !effects.insert(effect.text) {
                return Err(effect.error("duplicate capability"));
            }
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

impl Type<'_> {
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
    name: Token<'a>,
    value: Value<'a>,
    moved: bool,
    mutable: bool,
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

    fn bind(&mut self, name: Token<'a>, value: Value<'a>, mutable: bool) -> Result<(), Diagnostic> {
        if self
            .locals
            .insert(
                name.offset,
                Binding {
                    name,
                    value,
                    moved: false,
                    mutable,
                },
            )
            .is_some()
        {
            return Err(name.error("duplicate local or parameter"));
        }
        Ok(())
    }

    fn take(&mut self, t: Token<'_>, id: usize) -> Result<Value<'a>, Diagnostic> {
        let binding = self
            .locals
            .get_mut(&id)
            .ok_or_else(|| t.error("unknown parameter or local"))?;
        if binding.moved {
            if matches!(binding.value, Value::Secret | Value::SecretBool) {
                return Err(t.property(
                    "F1201",
                    "ownership",
                    format!("secret '{}' already moved", t.text),
                ));
            }
            return Err(t.property(
                "F1201",
                "ownership",
                format!("resource '{}' already moved", t.text),
            ));
        }
        let moves = matches!(
            binding.value,
            Value::Resource(_)
                | Value::Reference(_, BorrowKind::Exclusive)
                | Value::Secret
                | Value::SecretBool
        );
        if moves && self.loans.iter().any(|(id, _)| *id == binding.name.offset) {
            return Err(t.property(
                "F1202",
                "borrow",
                format!("cannot move '{}' while it is borrowed", t.text),
            ));
        }
        binding.moved = moves;
        Ok(binding.value.clone())
    }

    fn borrow(
        &mut self,
        t: Token<'_>,
        kind: BorrowKind,
        id: usize,
    ) -> Result<Value<'a>, Diagnostic> {
        let binding = self
            .locals
            .get(&id)
            .ok_or_else(|| t.error("unknown parameter or local"))?;
        if matches!(binding.value, Value::Secret | Value::SecretBool) {
            return Err(t.error("secret values cannot be borrowed in this prototype"));
        }
        if binding.moved {
            return Err(t.property(
                "F1201",
                "ownership",
                format!("resource '{}' already moved", t.text),
            ));
        }
        let name = match binding.value {
            Value::Resource(name) | Value::Reference(name, BorrowKind::Exclusive) => name,
            Value::Reference(name, BorrowKind::Shared) if kind == BorrowKind::Shared => name,
            Value::Reference(_, BorrowKind::Shared) => {
                return Err(t.error("a shared reference cannot grant exclusive access"))
            }
            Value::Integer(_) | Value::Bool(_) => {
                return Err(t.error("borrowing currently requires a linear resource"))
            }
            Value::Secret | Value::SecretBool => unreachable!("secret borrow rejected above"),
        };
        if kind == BorrowKind::Exclusive && !binding.mutable {
            return Err(
                t.error("lend requires a mutable local declared with start or a lend parameter")
            );
        }
        if self.loans.iter().any(|(id, active)| {
            *id == binding.name.offset
                && (*active == BorrowKind::Exclusive || kind == BorrowKind::Exclusive)
        }) {
            return Err(t.property(
                "F1202",
                "borrow",
                format!("conflicting borrow of '{}'", t.text),
            ));
        }
        self.loans.push((binding.name.offset, kind));
        Ok(Value::Reference(name, kind))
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
    fn site(&self) -> Token<'a> {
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
        function: &TypedFunction<'a>,
        block: &Block<'a>,
        mut state: State<'a>,
    ) -> Result<(), Diagnostic> {
        let f = function.syntax;
        for statement in &block.statements {
            match statement {
                Statement::Bind {
                    name,
                    value,
                    mutable,
                } => {
                    let evaluated = self.eval(f, value, &mut state)?;
                    check_literal(value)?;
                    state.bind(*name, evaluated, *mutable)?;
                }
                Statement::Close(disk, handle) => {
                    require_disk(f, *disk, "Disk.close")?;
                    if !matches!(state.take(*handle, self.typed.symbols[&handle.offset])?, Value::Resource(resource) if resource == FILE_HANDLE)
                    {
                        return Err(handle.error("Disk.close requires an owned FileHandle"));
                    }
                }
            }
        }
        match &block.exit {
            Exit::Open {
                name,
                disk,
                permit,
                success,
                failure,
            } => {
                require_disk(f, *disk, "Disk.open")?;
                if !matches!(state.take(*permit, self.typed.symbols[&permit.offset])?, Value::Reference(resource, BorrowKind::Shared) if resource == FILE_READ)
                {
                    return Err(permit.property(
                        "F1402",
                        "authority",
                        "Disk.open requires a shared FileRead authority for the target file",
                    ));
                }
                let mut opened = state.clone();
                opened.bind(*name, Value::Resource(FILE_HANDLE), false)?;
                self.block(function, success, opened)?;
                self.block(function, failure, state)
            }
            Exit::When { condition, yes, no } => {
                let Value::Bool(guard) = self.eval(f, condition, &mut state)? else {
                    return Err(condition.site().error("guard requires a public bool"));
                };
                let mut then_state = state.clone();
                then_state.facts.push_str(&format!("(assert {guard})\n"));
                self.block(function, yes, then_state)?;
                state.facts.push_str(&format!("(assert (not {guard}))\n"));
                self.block(function, no, state)
            }
            Exit::If {
                name,
                op,
                bound,
                yes,
                no,
            } => {
                let b = state
                    .locals
                    .get(&self.typed.symbols[&name.offset])
                    .ok_or_else(|| name.error("unknown guard variable"))?;
                if matches!(b.value, Value::Secret) {
                    return Err(name.property(
                        "F1301",
                        "confidentiality",
                        "secret values cannot control a branch",
                    ));
                }
                let Value::Integer(term) = &b.value else {
                    return Err(name.error("guard requires an integer"));
                };

                let cmp = self.typed.comparisons[&op.offset].smt();
                let guard = format!("({cmp} {term} {bound})");
                let mut then_state = state.clone();
                then_state.facts.push_str(&format!("(assert {guard})\n"));
                self.block(function, yes, then_state)?;
                state.facts.push_str(&format!("(assert (not {guard}))\n"));
                self.block(function, no, state)
            }
            Exit::Return(expr) | Exit::Shadow(_, expr) => {
                let t = expr.site();
                let value = self.eval(f, expr, &mut state)?;
                if let Some(b) = state
                    .locals
                    .values()
                    .filter(|b| matches!(b.value, Value::Resource(_)) && !b.moved)
                    .min_by_key(|b| b.name.offset)
                {
                    return Err(b.name.error(format!(
                        "resource '{}' leaves scope without a move",
                        b.name.text
                    )));
                }
                let mut target = function.result;
                if matches!(block.exit, Exit::Shadow(..)) && matches!(target, Type::Integer(_)) {
                    target = Type::Integer(None);
                }
                if let Some(reason) = state.violation(&value, target, t)? {
                    return Err(value.base_type().contract_error(t, target, format!("cannot return '{}': {reason}\nhelp: return a value satisfying the declared result type '{}'",f.result,f.result), f.result));
                }
                Ok(())
            }
        }
    }
    fn eval(
        &self,
        f: &Function<'a>,
        expr: &Expression<'a>,
        state: &mut State<'a>,
    ) -> Result<Value<'a>, Diagnostic> {
        match expr {
            Expression::Atom(t) if t.boolean() => Ok(Value::Bool(t.text.to_owned())),
            Expression::Atom(t) if t.kind == "number" => {
                Ok(Value::Integer(t.integer()?.to_string()))
            }
            Expression::Atom(t) => state.take(*t, self.typed.symbols[&t.offset]),
            Expression::Acquire(t, arg) => {
                let source = self.eval(f, arg, state)?;
                if !matches!(source, Value::Resource(r) if r==UNSEEN_WORD_SOURCE) {
                    return Err(t.error("UnseenSource.read requires an owned UnseenSource<u16>"));
                }
                Ok(Value::Secret)
            }
            Expression::Borrow(t, _) => {
                Err(t.error("pass an explicit borrow directly as a function argument"))
            }
            Expression::Call(None, t, args) if t.text == "Unseen" => {
                let [arg] = args.as_slice() else {
                    return Err(t.error("Unseen expects one u16 argument"));
                };
                let value = self.eval(f, arg, state)?;
                if matches!(value, Value::Bool(_)) {
                    return Ok(Value::SecretBool);
                }
                if let Some(reason) = state.violation(&value, Type::Integer(None), arg.site())? {
                    return Err(arg
                        .site()
                        .error(format!("cannot wrap as Unseen<u16>: {reason}")));
                }
                Ok(Value::Secret)
            }
            Expression::Call(_, t, args) => {
                let signature = &self.typed.functions[self.typed.calls[&t.offset]];
                let callee = signature.syntax;
                if args.len() != callee.parameters.len() {
                    return Err(t.error(format!(
                        "expected {} arguments, got {}",
                        callee.parameters.len(),
                        args.len()
                    )));
                }
                for effect in &callee.effects {
                    if !f.effects.iter().any(|e| e.text == effect.text) {
                        return Err(t.property("F1401","effect",format!(
                            "calling '{}' requires capability '{}' in '{}'\nhelp: use a callee whose effects fit the caller's contract",
                            callee.name.text, effect.text, f.name.text
                        )));
                    }
                }
                let outer_loans = state.loans.len();
                for ((arg, (name, ty)), parameter) in args
                    .iter()
                    .zip(&callee.parameters)
                    .zip(&signature.parameters)
                {
                    let v = match arg {
                        Expression::Borrow(owner, kind) => {
                            state.borrow(*owner, *kind, self.typed.symbols[&owner.offset])?
                        }
                        _ => self.eval(f, arg, state)?,
                    };
                    if let Some(reason) = state.violation(&v, *parameter, arg.site())? {
                        return Err(v.base_type().contract_error(
                            arg.site(),
                            *parameter,
                            format!("argument '{}' requires '{}': {reason}", name.text, ty),
                            *ty,
                        ));
                    }
                }
                state.loans.truncate(outer_loans);
                Ok(state.fresh(*t, self.typed.types[&t.offset]))
            }
            Expression::Binary(op, left, right) if op.comparison() => {
                let lhs = self.eval(f, left, state)?;
                let rhs = self.eval(f, right, state)?;
                if matches!(self.typed.types[&op.offset], Type::SecretBool) {
                    return Ok(Value::SecretBool);
                }
                let (a, b) = match (&lhs, &rhs) {
                    (Value::Bool(a), Value::Bool(b)) | (Value::Integer(a), Value::Integer(b)) => {
                        (a, b)
                    }
                    _ => return Err(op.error("incompatible comparison operands")),
                };
                let cmp = self.typed.comparisons[&op.offset].smt();
                // Bind each result once to keep nested/reused Boolean expressions bounded.
                let var = format!("v{}", op.offset);
                state.facts.push_str(&format!(
                    "(declare-const {var} Bool)\n(assert (= {var} ({cmp} {a} {b})))\n"
                ));
                Ok(Value::Bool(var))
            }
            Expression::Binary(op, left, right) => {
                check_literal(left)?;
                check_literal(right)?;
                let lhs = self.eval(f, left, state)?;
                let rhs = self.eval(f, right, state)?;
                let a = lhs.integer(left.site())?;
                let b = rhs.integer(right.site())?;
                let operator = self.typed.arithmetic[&op.offset].smt();
                let term = format!("({operator} {a} {b})");
                let mut required = solver::domain(None, &term);
                if matches!(op.text, "/" | "%") {
                    required = format!("(and (distinct {b} 0) {required})");
                }
                let query=crate::budget::smt(format_args!("{}(define-fun a () Int {a})\n(define-fun b () Int {b})\n(assert (not {required}))",state.facts)).map_err(|e|op.property("F1502","resource-limit",e))?;
                if let Some(values) = solver::model(&state.budget, &query, &["a", "b"])
                    .map_err(|e| op.property("F1103", "solver", e))?
                {
                    let (a, b) = (values[0], values[1]);
                    if a > 65535 || b > 65535 {
                        return Err(op.error("inconsistent operand in Z3 model"));
                    }
                    let reason = match op.text {
                        "/" | "%" if b == 0 => Some("divisor is zero".into()),
                        "-" if a < b => Some(format!("{a} - {b} is below zero")),
                        "+" => failure(None, a + b),
                        "*" => failure(None, a * b),
                        _ => None,
                    }
                    .ok_or_else(|| {
                        op.error("Z3 returned an inconsistent arithmetic counterexample")
                    })?;
                    return Err(op.property(
                        "F1102",
                        "arithmetic",
                        format!("{a} {} {b}; {reason}", op.text),
                    ).evidence(serde_json::json!({"counterexample":{"left":a,"operator":op.text,"right":b}})));
                }
                let var = format!("v{}", op.offset);
                state.facts.push_str(&format!(
                    "(declare-const {var} Int)\n(assert (= {var} {term}))\n"
                ));
                Ok(Value::Integer(var))
            }
        }
    }
}

fn require_disk(f: &Function<'_>, site: Token<'_>, operation: &str) -> Result<(), Diagnostic> {
    if f.effects.iter().any(|effect| effect.text == "Disk") {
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
