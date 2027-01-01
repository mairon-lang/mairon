use crate::{
    lexer::Token,
    parser::{
        Block, BorrowKind, Exit, Expression, Function, Program, Refinement, SignatureType,
        Statement,
    },
    solver, Diagnostic,
};
use std::collections::{HashMap, HashSet};

// A missing refinement represents the complete primitive natural or integer family.
type Domain<'a> = Option<&'a Refinement<'a>>;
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
    Record(&'a crate::parser::Composite<'a>),
    Array(typed::arrays::Shape<'a>),
    Unit,
    Num(native::NumFamily, Domain<'a>),
    Bool,
    SecretBool,
    Secret(native::NumFamily, Domain<'a>),
    SecretSource(&'a Refinement<'a>),

    Resource(Resource<'a>),
    Reference(Resource<'a>, BorrowKind),
}

fn failure(family: native::NumFamily, domain: Domain<'_>, value: i128) -> Option<String> {
    if family == native::NumFamily::Natural && value < 0 {
        return Some(format!("{value} is negative and outside natural"));
    }
    if native::IntRep::for_bounds(native::Bounds::singleton(value)).is_none() {
        return Some(format!(
            "{value} exceeds supported 64-bit native integer representation"
        ));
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

// A conjunction of comparisons against constants defines an interval (possibly
// half-bounded or unbounded) minus finitely many excluded holes.
fn inhabited(family: native::NumFamily, ty: &Refinement<'_>) -> bool {
    let mut lower: Option<i128> = match family {
        native::NumFamily::Natural => Some(0),
        native::NumFamily::Integer => None,
    };
    let mut upper: Option<i128> = None;
    let mut excluded = HashSet::new();
    for (op, bound) in &ty.conditions {
        let n = *bound;
        match op.text {
            ">=" => lower = Some(lower.map_or(n, |l| l.max(n))),
            ">" => {
                let Some(n1) = n.checked_add(1) else {
                    return false;
                };
                lower = Some(lower.map_or(n1, |l| l.max(n1)));
            }
            "<=" => upper = Some(upper.map_or(n, |u| u.min(n))),
            "<" => {
                let Some(n1) = n.checked_sub(1) else {
                    return false;
                };
                upper = Some(upper.map_or(n1, |u| u.min(n1)));
            }
            "==" => {
                lower = Some(lower.map_or(n, |l| l.max(n)));
                upper = Some(upper.map_or(n, |u| u.min(n)));
            }
            "!=" => {
                excluded.insert(n);
            }
            _ => unreachable!("parser validates comparisons"),
        }
    }
    match (lower, upper) {
        (Some(lo), Some(hi)) => {
            if lo > hi {
                return false;
            }
            let count = excluded
                .into_iter()
                .filter(|n| (lo..=hi).contains(n))
                .count() as u128;
            // Endpoints fit i128 individually, but their distance may not.
            let span = hi.abs_diff(lo);
            span >= count
        }
        _ => true, // Unbounded above or below with finitely many exclusions is inhabited.
    }
}
mod evidence;
pub(crate) use evidence::verify_call_record;
pub(crate) mod flow;
pub(crate) use flow::Origins;
pub(crate) mod composite;
pub(crate) mod discovery;
pub mod native;
mod records;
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
    repeated: bool,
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
        let mut record = serde_json::json!({"bounds":self.typed.bounds,"sites":self.typed.sites});
        if self.repeated {
            record["cost_scope"] = "static-call-sites".into();
        }
        record
    }
    pub fn trusted_sites(&self) -> &[Token<'a>] {
        &self.trusted
    }
}

pub fn check<'a>(
    project: &crate::project::AdmittedProject<'a>,
) -> Result<VerifiedProject<'a>, Diagnostic> {
    if project.programs().iter().any(|p| p.arrays.is_some()) {
        return Err(Diagnostic(
            0,
            1,
            "array projects cannot issue native programs".into(),
        ));
    }
    verify(project)
}

// No VerifiedProject escapes to a native or hosted producer.
pub(crate) fn check_arrays(
    project: &crate::project::AdmittedProject<'_>,
) -> Result<(), Diagnostic> {
    verify(project).map(drop)
}

pub(crate) fn check_arrays_native(
    project: &crate::project::AdmittedProject<'_>,
) -> Result<native::arrays::ArrayNativeProgram, Diagnostic> {
    let verified = verify(project)?;
    native::arrays::lower(&verified.typed, &verified.numeric)
}

fn verify<'a>(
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
    let mut numeric = crate::council::semantic::numeric::check(&typed)?;
    let budget = std::rc::Rc::new(crate::budget::Verification::default());
    let checker = Checker {
        fork_bytes: std::cell::Cell::new(32 * crate::budget::SOURCE_BYTES),
        inputs: &numeric.inputs,
        summaries: &numeric.summaries,
        typed: &typed,
        inferred_returns: numeric.inferred_returns(),
        projections: (typed.array_source && numeric.require_complete().is_ok()).then_some(&numeric),
        loops: &numeric.loops,
        cycles: &numeric.cycles,
        cycle_failures: &numeric.cycle_failures,
    };
    let mut order: Vec<_> = typed.functions.iter().collect();
    order.sort_unstable_by_key(|f| std::cmp::Reverse(typed.bounds[&f.contract.name.offset].0));
    for function in order {
        let mut state = State {
            budget: budget.clone(),
            ..State::default()
        };
        let rows = numeric.inputs.get(&function.contract.name.offset);
        for (&id, d) in &typed.records.declarations {
            if !d.variants.is_empty() {
                state.facts.declare(&format!("tag{id}"), "(Array Int Int)");
            }
            for (_, k, _) in typed::records::members(d) {
                let sort = Facts::sort(typed.records.fields[&k.offset]);
                state.facts.declare(
                    &format!("field{}", k.offset),
                    &format!("(Array Int {sort})"),
                );
            }
        }
        let mut variables = vec![];
        for &(declaration, _) in &function.contract.parameters {
            if matches!(declaration.ty, Type::Num(_, None))
                && rows.is_some()
                && !function.contract.is_entry()
            {
                let i = variables.len();
                let bounds = rows
                    .into_iter()
                    .flatten()
                    .map(|row| row[i])
                    .reduce(|a, b| a.join(b))
                    .filter(|r| r.fits_native())
                    .ok_or_else(|| {
                        declaration.name.property(
                            "F1105",
                            "bounds",
                            "combined input domain exceeds supported representation",
                        )
                    })?;
                let value = state.fresh(declaration.name, declaration.ty, Some(bounds.bounds()));
                variables.push(format!("v{}", declaration.name.offset));
                state.bind(declaration, value)?;
                continue;
            }
            if let Type::Num(_, domain) | Type::Secret(_, domain) = declaration.ty {
                if domain.and_then(crate::council::interval::domain).is_none() {
                    return Err(declaration.name.property(
                        "F1105",
                        "bounds",
                        format!(
                            "parameter '{}' requires finite mathematical bounds within supported 64-bit representation. No complete finite calling domain established",
                            declaration.name.text
                        ),
                    ));
                }
            }
            let value = state.fresh(declaration.name, declaration.ty, None);
            state.bind(declaration, value)?;
        }
        if let Some(rows) = rows {
            state.facts.assume(domain_formula(
                function.contract.name,
                rows,
                &variables,
                None,
            )?);
        }
        if checker
            .block(&function.contract, &function.body, state)?
            .is_some()
        {
            return Err(function
                .contract
                .name
                .error("reachable function fallthrough requires an explicit return"));
        }
    }
    if programs.iter().any(|p| p.arrays.is_some()) {
        numeric.require_complete()?;
    }
    numeric.require_binding_proofs()?;
    crate::council::semantic::replay(&typed, project, &trusted)?;
    let flows = flow::summaries(&typed);
    crate::council::semantic::verify_flows(&typed, &flows)?;
    Ok(VerifiedProject {
        repeated: evidence::contains_repetition(programs),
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
    // static expansion budget. Repeated sites can execute many times.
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

fn shadow_sites<'a>(block: &Block<'a>, sites: &mut Vec<Token<'a>>) {
    for statement in &block.statements {
        match statement {
            Statement::Branch { branch, .. } => shadow_exit_sites(branch, sites),
            Statement::While { body, .. } => shadow_sites(body, sites),
            _ => {}
        }
    }
    shadow_exit_sites(&block.exit, sites);
}

fn shadow_exit_sites<'a>(exit: &Exit<'a>, sites: &mut Vec<Token<'a>>) {
    match exit {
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
        Exit::Return(_)
        | Exit::ReturnUnit(_)
        | Exit::Unreachable(_)
        | Exit::Fallthrough(_)
        | Exit::Break { .. }
        | Exit::Continue { .. } => {}
    }
}
fn collect<'a>(
    program: &'a Program<'a>,
    imports: &'a HashMap<String, usize>,
) -> Result<Module<'a>, Diagnostic> {
    let mut types = HashMap::from([
        ("natural", Type::Num(native::NumFamily::Natural, None)),
        ("integer", Type::Num(native::NumFamily::Integer, None)),
        ("bool", Type::Bool),
        ("unit", Type::Unit),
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
        let Some(family) = native::NumFamily::from_name(ty.base.text) else {
            return Err(ty
                .base
                .error("refinement base must be 'natural' or 'integer'"));
        };
        if !inhabited(family, ty) {
            return Err(ty.name.property(
                "F1101",
                "refinement",
                format!(
                    "empty refinement: no {} satisfies these conditions",
                    family.name()
                ),
            ));
        }
        if types
            .insert(ty.name.text, Type::Num(family, Some(ty)))
            .is_some()
        {
            return Err(ty.name.error("duplicate type"));
        }
    }
    for d in &program.composites {
        if matches!(d.name.text, "Array" | "Unseen" | "UnseenSource")
            || types.insert(d.name.text, Type::Record(d)).is_some()
        {
            return Err(d.name.error("duplicate or reserved composite type"));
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
        arrays: program.arrays.as_ref(),
        types,
        functions,
        imports,
    })
}

#[derive(Clone)]
enum Value<'a> {
    Record(&'a crate::parser::Composite<'a>, usize),
    Array(typed::arrays::Shape<'a>, usize),
    Unit,
    Num(native::NumFamily, String),
    Bool(String),
    SecretBool,
    Secret(native::NumFamily, Domain<'a>),
    SecretSource(&'a Refinement<'a>),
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
        matches!(self, Self::Secret(..) | Self::SecretBool)
    }

    fn num_family(self) -> Option<native::NumFamily> {
        match self {
            Self::Num(f, _) | Self::Secret(f, _) => Some(f),
            _ => None,
        }
    }

    fn ownership(self) -> Ownership {
        match self {
            Self::Record(_)
            | Self::Array(_)
            | Self::Num(..)
            | Self::Bool
            | Self::Unit
            | Self::Reference(_, BorrowKind::Shared) => Ownership::Copy,
            Self::Reference(_, BorrowKind::Exclusive) | Self::Secret(..) | Self::SecretBool => {
                Ownership::Affine
            }
            Self::Resource(_) | Self::SecretSource(_) => Ownership::Linear,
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
            (Self::Num(a, _), Type::Num(b, _)) if *a == b => ("F1104", "refinement"),
            (Self::Num(..), Type::Num(..)) => ("F1104", "type"),
            (Self::Secret(..) | Self::SecretBool, _) | (_, Type::Secret(..) | Type::SecretBool) => {
                ("F1302", "confidentiality")
            }
            (Self::Unit, _) | (_, Type::Unit) => ("F1104", "type"),
            _ => ("F1203", "ownership"),
        };
        let actual = match self {
            Self::Record(d) => d.name.text.to_owned(),
            Self::Array(a) => format!("array of length {}", a.count),
            Self::Num(f, _) => f.name().into(),
            Self::Secret(f, _) => format!("Unseen<{}>", f.name()),
            Self::SecretSource(r) => format!("UnseenSource<{}>", r.name.text),
            Self::Bool => "bool".into(),
            Self::Unit => "unit".into(),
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
            (Type::Record(a), Type::Record(b)) if std::ptr::eq(a, b) => None,
            (Type::Record(_), _) | (_, Type::Record(_)) => {
                Some("nominal composite type mismatch".into())
            }
            (Type::Array(a), Type::Array(b)) if a.matches(b) => None,
            (Type::Array(_), _) | (_, Type::Array(_)) => {
                Some("array argument requires identical length and element identity".into())
            }
            (Type::Secret(a, _), Type::Secret(b, _)) if a == b => None,
            (Type::Secret(a, _), Type::Secret(b, _)) => Some(format!(
                "protected '{}' cannot be used as protected '{}'",
                a.name(),
                b.name()
            )),
            (Type::Bool, Type::Bool) | (Type::SecretBool, Type::SecretBool) => None,
            (Type::Unit, Type::Unit) => None,
            (Type::Unit, _) | (_, Type::Unit) => Some("unit requires the unit value".into()),
            (Type::SecretBool, Type::Secret(..)) | (Type::Secret(..), Type::SecretBool) => {
                Some("protected scalar types differ".into())
            }
            (Type::Secret(..) | Type::SecretBool, _) => {
                Some("secret value cannot become a public value".into())
            }
            (_, Type::Secret(..) | Type::SecretBool) => Some(
                "expected a secret value, use Unseen(value) with the matching public scalar type"
                    .into(),
            ),
            (Type::SecretSource(a), Type::SecretSource(b)) if std::ptr::eq(a, b) => None,
            (Type::SecretSource(a), Type::SecretSource(b)) => Some(format!(
                "resource type 'UnseenSource<{}>' differs from 'UnseenSource<{}>'",
                a.name.text, b.name.text
            )),
            (Type::SecretSource(_), Type::Num(..)) => {
                Some("resource 'UnseenSource' cannot be used as a number".into())
            }
            (Type::Num(..), Type::SecretSource(_)) => {
                Some("a number cannot produce resource 'UnseenSource'".into())
            }
            (Type::SecretSource(_), _) | (_, Type::SecretSource(_)) => {
                Some("UnseenSource resource type mismatch".into())
            }
            (Type::Reference(a, m), Type::Reference(b, k)) if a == b && m == k => None,
            (_, Type::Reference(b, BorrowKind::Shared)) => {
                Some(format!("expected a shared reference to '{}'", b.name))
            }
            (_, Type::Reference(b, BorrowKind::Exclusive)) => {
                Some(format!("expected an exclusive reference to '{}'", b.name))
            }
            (Type::Reference(a, _), _) => Some(format!(
                "a reference to '{}' cannot transfer ownership or produce a number",
                a.name
            )),
            (Type::Resource(a), Type::Resource(b)) if a == b => None,
            (Type::Resource(a), Type::Resource(b)) => Some(format!(
                "resource type '{}' differs from '{}'",
                a.name, b.name
            )),
            (Type::Resource(a), Type::Num(..)) => {
                Some(format!("resource '{}' cannot be used as a number", a.name))
            }
            (Type::Num(..), Type::Resource(b)) => {
                Some(format!("a number cannot produce resource '{}'", b.name))
            }
            (Type::Num(a, _), Type::Num(b, _)) if a == b => None,
            (Type::Num(a, _), Type::Num(b, _)) => Some(format!(
                "cannot mix '{}' and '{}' without explicit conversion",
                a.name(),
                b.name()
            )),
            (Type::Bool, _) | (_, Type::Bool) => Some(
                "bool requires a Boolean value; implicit scalar conversions are unsupported".into(),
            ),
        }
    }
}
impl<'a> Value<'a> {
    fn base_type(&self) -> Type<'a> {
        match self {
            Self::Record(d, _) => Type::Record(d),
            Self::Array(shape, _) => Type::Array(*shape),
            Self::Num(f, _) => Type::Num(*f, None),
            Self::Resource(r) => Type::Resource(*r),
            Self::Reference(r, k) => Type::Reference(*r, *k),
            Self::Secret(f, d) => Type::Secret(*f, *d),
            Self::SecretSource(r) => Type::SecretSource(r),
            Self::Bool(_) => Type::Bool,
            Self::Unit => Type::Unit,
            Self::SecretBool => Type::SecretBool,
        }
    }
    fn number(&self, t: Token<'_>) -> Result<(native::NumFamily, &str), Diagnostic> {
        match self {
            Self::Num(f, term) => Ok((*f, term)),
            Self::Secret(..) => Err(t.property(
                "F1301",
                "confidentiality",
                "secret values cannot be used in arithmetic",
            )),
            _ => Err(t.error("arithmetic requires a whole number")),
        }
    }
}

#[derive(Clone)]
struct Binding<'a> {
    declaration: BindingDecl<'a>,
    value: Value<'a>,
    version: usize,
    moved: bool,
}

#[derive(Clone, Copy)]
struct Sweep {
    before: usize,
    region: crate::council::semantic::numeric::Region,
    header: bool,
}

#[derive(Clone, Default)]
struct Facts {
    regions: HashMap<(usize, Option<usize>), Sweep>,
    // Diagnostic provenance only. These sets never enter the solver query.
    calls: CallDependencies,
    // A satisfying model may describe an overapproximation of a loop state.
    inductive: bool,
    declarations: Vec<String>,
    assertions: Vec<String>,
}

#[derive(Clone, Default)]
struct CallDependencies {
    loop_path: bool,
    loop_terms: HashSet<String>,
    loop_arrays: HashSet<usize>,
    // Generated scalar symbols, including derived expressions and join versions.
    terms: HashSet<String>,
    arrays: HashSet<usize>,
    path: bool,
    // Did an inner exit restrict the paths that can reach this continuation?
    partial: bool,
}

enum Obligation<'a> {
    Arithmetic,
    Negation,
    Refinement(&'a str),
    Index {
        array: Token<'a>,
        owner: usize,
        length: u128,
    },
}

impl CallDependencies {
    fn tags(&self, id: usize) -> String {
        if self.arrays.contains(&id) {
            format!("dep{id}")
        } else {
            "((as const (Array Int Bool)) false)".to_owned()
        }
    }
    fn depends(&self, operands: &[&str]) -> bool {
        operands.iter().any(|term| self.terms.contains(*term))
    }

    fn derive(&mut self, result: &str, operands: &[&str]) {
        if self.depends_on_loop(operands) {
            self.loop_terms.insert(result.to_owned());
        }
        if self.depends(operands) {
            self.terms.insert(result.to_owned());
        }
    }

    fn depends_on_loop(&self, operands: &[&str]) -> bool {
        operands.iter().any(|t| self.loop_terms.contains(*t))
    }

    fn guard(&mut self, term: &str) {
        self.loop_path |= self.depends_on_loop(&[term]);
        self.path |= self.depends(&[term]);
    }

    fn check_model(
        &self,
        site: Token<'_>,
        operands: &[&str],
        obligation: Obligation<'_>,
    ) -> Result<(), Diagnostic> {
        if !self.path && !self.depends(operands) {
            return Ok(());
        }
        let cyclic = self.loop_path || self.depends_on_loop(operands);
        let mut details = serde_json::json!({
            "abstraction":if cyclic {"loop-invariant"} else {"call-contract"},
            "path_dependent":self.path
        });
        // Only the rendered message goes through source-name reconstruction.
        // Keep internal symbols and unconfirmed model values out of the evidence.
        let (kind, requirement) = match obligation {
            Obligation::Arithmetic => ("arithmetic", "arithmetic safety".to_owned()),
            Obligation::Negation => ("negation", "safe negation".to_owned()),
            Obligation::Refinement(name) => ("refinement", format!("refinement '{name}'")),
            Obligation::Index {
                array,
                owner,
                length,
            } => {
                details["owner"] = owner.into();
                details["access"] = array.offset.into();
                details["length"] = length.to_string().into();
                (
                    "index",
                    format!("safe access to '{}' of length {length}", array.text),
                )
            }
        };
        details["obligation"] = kind.into();
        let basis = if cyclic {
            "the loop invariant"
        } else {
            "call contracts"
        };
        let reason = format!("cannot establish {requirement} from {basis} (reachability unknown)");
        Err(site.property("F1105", "bounds", reason).evidence(details))
    }
}

impl Facts {
    fn collection_path(id: usize, field: Option<usize>) -> String {
        match field {
            Some(key) => format!("(select field{key} arr{id})"),
            None => format!("arr{id}"),
        }
    }

    fn observe_region(&mut self, id: usize, field: Option<usize>, i: &str, v: &str) {
        let Some(&Sweep {
            before,
            region,
            header,
        }) = self.regions.get(&(id, field))
        else {
            return;
        };
        let before = Self::collection_path(before, field);
        let (lo, hi) = (
            solver::smt_int(region.positions.0),
            solver::smt_int(region.positions.1),
        );
        let (a, b) = (
            solver::smt_int(region.values.0),
            solver::smt_int(region.values.1),
        );
        let op = if region.forward { "<" } else { ">" };
        let tag = if header { "body" } else { "exit" };
        let visited = format!(
            "({op} {i} (+ {tag}{}_{} {}))",
            region.site,
            region.driver,
            solver::smt_int(region.offset)
        );
        self.assume(format!("(ite (and {visited} (<= {lo} {i}) (<= {i} {hi})) (and (<= {a} {v}) (<= {v} {b})) (= {v} (select {before} {i})))"));
    }

    fn sort(mut leaf: Type<'_>) -> String {
        let mut rank = 0;
        while let Type::Array(inner) = leaf {
            rank += 1;
            leaf = inner.element.ty();
        }
        let sort = if matches!(leaf, Type::Bool) {
            "Bool"
        } else {
            "Int"
        };
        format!("{}{sort}{}", "(Array Int ".repeat(rank), ")".repeat(rank))
    }
    fn array(&mut self, shape: typed::arrays::Shape<'_>, id: usize) {
        self.declare(&format!("arr{id}"), &Self::sort(Type::Array(shape)));
    }

    fn tags(&mut self, id: usize, expression: String) {
        self.calls.arrays.insert(id);
        self.declare(&format!("dep{id}"), "(Array Int Bool)");
        self.assume(format!("(= dep{id} {expression})"));
    }
    fn is_empty(&self) -> bool {
        self.declarations.is_empty() && self.assertions.is_empty()
    }

    fn declare(&mut self, name: &str, sort: &str) {
        self.declarations
            .push(format!("(declare-const {name} {sort})"));
    }

    fn assume(&mut self, expression: String) {
        self.assertions.push(expression);
    }

    fn join(&mut self, other: Self, site: Token<'_>) -> Result<(), Diagnostic> {
        fn common(left: &[String], right: &[String]) -> usize {
            left.iter().zip(right).take_while(|(a, b)| a == b).count()
        }
        self.inductive |= other.inductive;
        self.calls.loop_terms.extend(other.calls.loop_terms);
        self.calls.loop_arrays.extend(other.calls.loop_arrays);
        let declarations = common(&self.declarations, &other.declarations);
        self.declarations
            .extend(other.declarations.into_iter().skip(declarations));
        let assertions = common(&self.assertions, &other.assertions);
        let mut arms = [self.assertions.split_off(assertions), other.assertions];
        arms[1].drain(..assertions);
        let expression = crate::budget::smt(format_args!(
            "(or (and true {}) (and true {}))",
            arms[0].join(" "),
            arms[1].join(" "),
        ))
        .map_err(|error| site.property("F1502", "resource-limit", error))?;
        self.assume(expression);
        Ok(())
    }
}

impl std::fmt::Display for Facts {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for declaration in &self.declarations {
            writeln!(out, "{declaration}")?;
        }
        for assertion in &self.assertions {
            writeln!(out, "(assert {assertion})")?;
        }
        Ok(())
    }
}

#[derive(Clone, Default)]
struct State<'a> {
    header: Option<usize>,
    budget: std::rc::Rc<crate::budget::Verification>,
    locals: HashMap<usize, Binding<'a>>,
    // Owner binding offsets borrowed by calls whose arguments are still being evaluated.
    loans: Vec<(usize, BorrowKind)>,
    // Generated solver names use unique source offsets. Source identifiers never enter SMT.
    facts: Facts,
}

impl<'a> State<'a> {
    fn fresh(
        &mut self,
        site: Token<'_>,
        ty: Type<'a>,
        inferred: Option<native::Bounds>,
    ) -> Value<'a> {
        match ty {
            Type::Record(d) => {
                self.facts.declare(&format!("arr{}", site.offset), "Int");
                Value::Record(d, site.offset)
            }
            Type::Array(shape) => {
                self.facts.array(shape, site.offset);
                Value::Array(shape, site.offset)
            }
            Type::Unit => Value::Unit,
            Type::Resource(name) => Value::Resource(name),
            Type::SecretSource(r) => Value::SecretSource(r),
            Type::Secret(family, domain) => Value::Secret(family, domain),
            Type::SecretBool => Value::SecretBool,
            Type::Bool => {
                let var = format!("v{}", site.offset);
                self.facts.declare(&var, "Bool");
                Value::Bool(var)
            }
            Type::Reference(name, kind) => Value::Reference(name, kind),
            Type::Num(family, domain) => {
                let var = format!("v{}", site.offset);
                self.facts.declare(&var, "Int");
                self.facts.assume(solver::domain(family, domain, &var));
                if let Some(b) = inferred {
                    self.facts.assume(format!(
                        "(and (<= {} {var}) (<= {var} {}))",
                        solver::smt_int(b.lo),
                        solver::smt_int(b.hi)
                    ));
                } else if domain.is_none() {
                    // Callee already verified its return fits supported 64-bit representation.
                    match family {
                        native::NumFamily::Natural => {
                            self.facts.assume(format!("(<= {var} {})", u64::MAX));
                        }
                        native::NumFamily::Integer => {
                            self.facts.assume(format!(
                                "(and (<= {} {var}) (<= {var} {}))",
                                solver::smt_int(i128::from(i64::MIN)),
                                u64::MAX
                            ));
                        }
                    }
                }
                Value::Num(family, var)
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
                    version: name.offset,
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
        if binding.version != local.version {
            return Err(site.error("local read does not match the current binding version"));
        }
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

    fn assignment_allowed(&self, local: Local<'_>) -> Result<(), Diagnostic> {
        let site = local.site;
        let id = local.declaration.name.offset;
        if !self.locals.get(&id).is_some_and(|binding| {
            binding.declaration.writable && !binding.moved && binding.version == local.version
        }) {
            return Err(site.property(
                "F1202",
                "ownership",
                format!("binding '{}' is unavailable for assignment", site.text),
            ));
        }
        if self.loans.iter().any(|(owner, _)| *owner == id) {
            return Err(site.property(
                "F1202",
                "borrow",
                format!("cannot assign to '{}' while it is borrowed", site.text),
            ));
        }
        Ok(())
    }

    fn replace(&mut self, local: Local<'_>, value: Value<'a>) -> Result<(), Diagnostic> {
        self.assignment_allowed(local)?;
        let binding = self.locals.get_mut(&local.declaration.name.offset).unwrap();
        binding.value = value;
        binding.version = local.site.offset;
        Ok(())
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
            Type::Num(..) | Type::Bool | Type::Unit | Type::Array(_) | Type::Record(_) => {
                return Err(site.error("borrowing currently requires a linear resource"))
            }
            Type::Secret(..) | Type::SecretBool => {
                return Err(site.error("secret values cannot be borrowed in this prototype"))
            }
            Type::SecretSource(_) => return Err(site.error("UnseenSource must be owned")),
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
            (Value::Num(actual_family, term), Type::Num(expected_family, domain))
                if *actual_family == expected_family =>
            {
                let Some(domain) = domain else {
                    return Ok(None);
                };
                if t.kind == "number" && self.facts.is_empty() {
                    // With no path assumptions, the singleton literal domain is exact.
                    return Ok(failure(expected_family, Some(domain), t.integer()?));
                }
                let domain_formula = solver::domain(expected_family, Some(domain), "x");
                let query = crate::budget::smt(format_args!(
                    "{}(define-fun x () Int {term})\n(assert (not {domain_formula}))",
                    self.facts,
                ))
                .map_err(|e| t.property("F1502", "resource-limit", e))?;
                let Some(model) = solver::model(&self.budget, &query, &["x"])
                    .map_err(|e| t.property("F1103", "solver", e))?
                else {
                    return Ok(None);
                };
                let n = model[0];
                let reason = failure(expected_family, Some(domain), n)
                    .ok_or_else(|| t.error("Z3 returned an inconsistent counterexample"))?;
                self.facts.calls.check_model(
                    t,
                    &[term],
                    Obligation::Refinement(domain.name.text),
                )?;
                Ok(Some(if self.facts.inductive {
                    format!("cannot establish the contract under the loop invariant ({reason}, reachability unknown)")
                } else if t.kind == "number" {
                    reason
                } else {
                    format!("counterexample {} = {n}; {reason}", t.text)
                }))
            }
            (
                Value::Secret(actual_family, actual_domain),
                Type::Secret(expected_family, Some(expected_ref)),
            ) if *actual_family == expected_family => {
                let Some(actual_ref) = *actual_domain else {
                    return Ok(Some(format!(
                        "secret value lacks a proven refinement satisfying '{}'",
                        expected_ref.name.text
                    )));
                };
                if std::ptr::eq(actual_ref, expected_ref) {
                    return Ok(None);
                }
                let (Some(actual_dom), Some(expected_dom)) = (
                    crate::council::interval::domain(actual_ref),
                    crate::council::interval::domain(expected_ref),
                ) else {
                    return Ok(Some(format!(
                        "secret domain cannot be verified against '{}'",
                        expected_ref.name.text
                    )));
                };
                if expected_dom.contains_domain(&actual_dom) {
                    Ok(None)
                } else {
                    Ok(Some(format!(
                        "secret domain '{}' does not satisfy '{}'",
                        actual_ref.name.text, expected_ref.name.text
                    )))
                }
            }
            _ => Ok(None),
        }
    }
}

impl<'a> Expression<'a> {
    pub(crate) fn site(&self) -> Token<'a> {
        match self {
            Self::Construct(base, _) => base.site(),
            Self::Field(_, t) => *t,
            Self::Atom(t)
            | Self::Negate(t, _)
            | Self::Borrow(t, _)
            | Self::Binary(t, ..)
            | Self::Acquire(t, _)
            | Self::Call(_, t, _) => *t,
        }
    }
}

struct Module<'a> {
    arrays: Option<&'a crate::parser::arrays::Syntax<'a>>,
    types: HashMap<&'a str, Type<'a>>,
    functions: HashMap<&'a str, &'a Function<'a>>,
    imports: &'a HashMap<String, usize>,
}

impl<'a> Module<'a> {
    fn signature_type(&self, ty: SignatureType<'_>) -> Result<Type<'a>, Diagnostic> {
        if let Some(array) = self.array_type(ty)? {
            return Ok(array);
        }
        if ty.name.text == "UnseenSource" {
            if ty.borrow.is_some() {
                return Err(ty.name.error("UnseenSource must be owned"));
            }
            let inner = ty.inner.ok_or_else(|| {
                ty.name
                    .error("UnseenSource requires a bounded type parameter")
            })?;
            let resolved = self.resolve(inner)?;
            let Type::Num(native::NumFamily::Natural, Some(refinement)) = resolved else {
                return Err(inner.error("UnseenSource requires a bounded natural refinement type"));
            };
            let Some(domain) = crate::council::interval::domain(refinement) else {
                return Err(inner.error("UnseenSource requires finite mathematical bounds"));
            };
            if !domain.is_complete_u16() {
                return Err(inner.error(
                    "UnseenSource requires a complete 0..=65535 natural refinement without excluded values",
                ));
            }
            return Ok(Type::SecretSource(refinement));
        }
        if let Some(inner) = ty.inner {
            if ty.borrow.is_some() {
                return Err(ty.name.error("secret references are unsupported"));
            }
            if inner.text == "bool" {
                return Ok(Type::SecretBool);
            }
            return match self.resolve(inner)? {
                Type::Num(family, domain) => Ok(Type::Secret(family, domain)),
                _ => Err(inner.error("secret types support only whole numbers and bool")),
            };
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
fn domain_formula(
    site: Token,
    rows: &[Vec<crate::council::interval::Range>],
    names: &[String],
    result: Option<(&crate::council::semantic::numeric::Returns, &str)>,
) -> Result<String, Diagnostic> {
    // Admission needs at least one covering row. After admission, every
    // matching row gives a valid bound, even if the rows overlap.
    let mut formula = String::from(if result.is_some() { "(and" } else { "(or" });
    for row in rows {
        if names.len() != row.len() || row.is_empty() {
            return Err(site.error("incomplete input domain"));
        }
        if result.is_some() {
            formula.push_str(" (=>");
        }
        formula.push_str(" (and");
        for (r, n) in row.iter().zip(names) {
            formula.push_str(&format!(
                " (<= {} {n} {})",
                solver::smt_int(r.0),
                solver::smt_int(r.1)
            ));
            if formula.len() > 256 * 1024 {
                return Err(site.property(
                    "F1502",
                    "resource-limit",
                    "input formula budget exhausted",
                ));
            }
        }
        formula.push(')');
        if let Some((summaries, symbol)) = result {
            let r = summaries
                .get(row)
                .ok_or_else(|| site.error("incomplete return relation"))?;
            formula.push_str(&format!(
                " (<= {} {symbol} {}))",
                solver::smt_int(r.0),
                solver::smt_int(r.1)
            ));
        }
    }
    formula.push(')');
    Ok(formula)
}

struct Checker<'a, 'r> {
    cycle_failures: &'r HashMap<usize, &'static str>,
    cycles: &'r HashMap<usize, crate::council::semantic::numeric::Cycle>,
    fork_bytes: std::cell::Cell<usize>,
    summaries: &'r HashMap<usize, crate::council::semantic::numeric::Returns>,
    inputs: &'r crate::council::semantic::numeric::Inputs,
    typed: &'r typed::TypedProject<'a>,
    inferred_returns: &'r HashMap<usize, native::Bounds>,
    projections: Option<&'r crate::council::semantic::numeric::Coverage>,
    loops: &'r HashMap<(usize, usize), crate::council::interval::LoopDomain>,
}
impl<'a> Checker<'a, '_> {
    // Use the independently replayed hull across all input rows only after
    // checking the path. This supplies the same bounds used to discover
    // downstream call arguments without assuming a tag or an index is valid.
    fn constrain_projection(&self, state: &mut State<'_>, expr: &Term<'_>, symbol: &str) {
        if let Type::Num(_, None) = expr.ty {
            if let Some(b) = self
                .projections
                .and_then(|m| m.expr_bounds.get(&expr.site.offset))
            {
                state.facts.assume(format!(
                    "(and (<= {} {symbol}) (<= {symbol} {}))",
                    solver::smt_int(b.lo),
                    solver::smt_int(b.hi)
                ));
            }
        }
    }

    fn establish_cycle(
        state: &State<'_>,
        site: Token<'_>,
        obligation: &str,
        claims: &[String],
    ) -> Result<(), Diagnostic> {
        if claims.is_empty() {
            return Ok(());
        }
        let query = crate::budget::smt(format_args!(
            "{}(declare-const coordinate Int)\n(assert (not (and {})))",
            state.facts,
            claims.join(" ")
        ))
        .map_err(|e| site.property("F1502", "resource-limit", e))?;
        if solver::model(&state.budget, &query, &["coordinate"])
            .map_err(|e| site.property("F1103", "solver", e))?
            .is_some()
        {
            return Err(site
                .property(
                    "F1105",
                    "bounds",
                    format!("cannot establish {obligation} under the loop invariant"),
                )
                .evidence(
                    serde_json::json!({"abstraction":"loop-invariant","obligation":obligation}),
                ));
        }
        Ok(())
    }

    // Validate each proposed displacement against the SMT state actually
    // arriving on this edge. A free coordinate checks the whole store frame
    // without quantifiers or one assertion per array element.
    fn check_edge(
        &self,
        state: &State<'_>,
        site: Token<'_>,
        leaves: bool,
    ) -> Result<(), Diagnostic> {
        let Some(header) = state.header else {
            return Ok(());
        };
        let cycle = &self.cycles[&header];
        let mut claims = Vec::new();
        for edge in &cycle.edges {
            let slot = state
                .locals
                .get(&edge.binding)
                .ok_or_else(|| site.error("missing carried value"))?;
            match &slot.value {
                Value::Num(_, v) => {
                    let d = self
                        .loops
                        .get(&(header, edge.output))
                        .ok_or_else(|| site.error("missing numerical invariant"))?;
                    let (expr, bounds) = if leaves {
                        (v.clone(), d.exit)
                    } else if d.indexed {
                        (format!("(- {v} body{header}_{})", edge.output), d.change)
                    } else {
                        (v.clone(), d.header)
                    };
                    let (a, b) = (solver::smt_int(bounds.lo), solver::smt_int(bounds.hi));
                    claims.push(format!("(and (<= {a} {expr}) (<= {expr} {b}))"));
                }
                Value::Array(_, id) | Value::Record(_, id) => {
                    // Constructors and path updates discharge the contract before
                    // publication. Copies and calls transport it by nominal identity.
                    if let Value::Record(d, _) = &slot.value {
                        if !matches!(slot.declaration.ty, Type::Record(expected)
                            if std::ptr::eq(*d, expected) && d.variants.is_empty())
                        {
                            return Err(site.error("unsupported loop state"));
                        }
                    }
                    let roots = cycle
                        .arrays
                        .get(&edge.binding)
                        .ok_or_else(|| site.error("missing aggregate loop invariant"))?;
                    for (key, r) in roots.regions() {
                        let index = format!(
                            "(+ body{header}_{} {})",
                            r.driver,
                            solver::smt_int(r.offset)
                        );
                        let (a, b) = (solver::smt_int(r.values.0), solver::smt_int(r.values.1));
                        let v = format!("(select {} coordinate)", Facts::collection_path(*id, key));
                        let head = Facts::collection_path(roots.head, key);
                        claims.push(format!("(ite (= coordinate {index}) (and (<= {a} {v}) (<= {v} {b})) (= {v} (select {head} coordinate)))"));
                    }
                    for key in &roots.preserved {
                        claims.push(format!(
                            "(= (select field{key} arr{id}) (select field{key} arr{}))",
                            roots.head
                        ));
                    }
                }
                Value::Bool(_) => (),
                _ => return Err(site.error("unsupported loop state")),
            }
        }
        Self::establish_cycle(
            state,
            site,
            if leaves { "break" } else { "consecution" },
            &claims,
        )
    }

    fn block(
        &self,
        function: &Contract<'a>,
        block: &Body<'a>,
        mut state: State<'a>,
    ) -> Result<Option<State<'a>>, Diagnostic> {
        for statement in &block.statements {
            match statement {
                Instruction::Bind(declaration, value) => {
                    let evaluated = self.eval(function, value, &mut state)?;
                    if declaration.annotation.is_some() {
                        self.binding_contract(
                            &state,
                            declaration.name,
                            declaration.ty,
                            value.site,
                            &evaluated,
                        )?;
                    }
                    state.bind(*declaration, evaluated)?;
                }
                Instruction::Set(target, value) => {
                    state.assignment_allowed(*target)?;
                    let evaluated =
                        self.eval(function, value, &mut state)
                            .map_err(|mut diagnostic| {
                                diagnostic.2.text = format!(
                                    "cannot assign to '{}' because {}",
                                    target.site.text, diagnostic.2.text
                                );
                                diagnostic
                            })?;
                    self.binding_contract(
                        &state,
                        target.site,
                        target.declaration.ty,
                        value.site,
                        &evaluated,
                    )?;
                    let mut evaluated = evaluated;
                    if let Value::Array(_, id) | Value::Record(_, id) = &mut evaluated {
                        if state.facts.calls.path && *id != target.site.offset {
                            let next = target.site.offset;
                            state.facts.declare(
                                &format!("arr{next}"),
                                &Facts::sort(target.declaration.ty),
                            );
                            if state.facts.calls.loop_path {
                                state.facts.calls.loop_arrays.insert(next);
                            }
                            state.facts.assume(format!("(= arr{next} arr{id})"));
                            state
                                .facts
                                .tags(next, "((as const (Array Int Bool)) true)".to_owned());
                            *id = next;
                        }
                    }
                    state.replace(*target, evaluated)?;
                }
                Instruction::Loop {
                    site,
                    condition,
                    body,
                    carried,
                } => {
                    // Header, body and successor facts are intentionally distinct.
                    // A header symbol never reuses a snapshot's solver name.
                    let cycle = self.cycles.get(&site.offset);
                    if self.typed.array_source {
                        self.charge_frame(&state, *site)?;
                        let Some(summary) = cycle else {
                            let reason = self
                                .cycle_failures
                                .get(&site.offset)
                                .copied()
                                .unwrap_or("loop invariant");
                            return Err(site.property("F1105","bounds",format!("cannot establish {reason}"))
                                .evidence(serde_json::json!({"abstraction":"loop-invariant","obligation":"consecution","component":reason})));
                        };
                        if summary.empty {
                            let Value::Bool(guard) = self.eval(function, condition, &mut state)?
                            else {
                                return Err(site.error("invalid loop guard"));
                            };
                            Self::establish_cycle(
                                &state,
                                *site,
                                "empty traversal",
                                &[format!("(not {guard})")],
                            )?;
                            for edge in carried {
                                state
                                    .locals
                                    .get_mut(&edge.binding)
                                    .ok_or_else(|| site.error("missing loop input"))?
                                    .version = edge.output;
                            }
                            continue;
                        }
                        let mut entry = Vec::new();
                        for edge in carried {
                            if let Some(d) = self.loops.get(&(site.offset, edge.output)) {
                                let slot = state
                                    .locals
                                    .get(&edge.binding)
                                    .ok_or_else(|| site.error("missing loop input"))?;
                                let (_, v) = slot.value.number(*site)?;
                                let (lo, hi) =
                                    (solver::smt_int(d.header.lo), solver::smt_int(d.header.hi));
                                entry.push(format!("(and (<= {lo} {v}) (<= {v} {hi}))"));
                            }
                        }
                        Self::establish_cycle(&state, *site, "initiation", &entry)?;
                    } else {
                        state.facts.inductive = true;
                    }
                    let mut iteration = state.clone();
                    if let Some(summary) = cycle {
                        iteration.header = Some(site.offset);
                        iteration.facts.calls.loop_path |= !summary.guaranteed_entry;
                        iteration.facts.calls.path |= !summary.guaranteed_entry;
                        state.facts.calls.loop_path |= summary.early;
                        state.facts.calls.path |= summary.early;
                        state.facts.calls.partial |= summary.early;
                    }
                    let k = format!("visit{}", site.offset);
                    for frame in [&mut state, &mut iteration] {
                        frame.facts.declare(&k, "Int");
                        frame.facts.assume(format!("(>= {k} 0)"));
                    }
                    for edge in carried {
                        let slot = state
                            .locals
                            .get(&edge.binding)
                            .ok_or_else(|| site.error("missing loop state"))?;
                        if let Value::Array(_, before) | Value::Record(_, before) = slot.value {
                            let ty = slot.declaration.ty;
                            let roots = cycle
                                .and_then(|s| s.arrays.get(&edge.binding))
                                .ok_or_else(|| site.error("missing collection loop invariant"))?;
                            let (head, exit) = (roots.head, roots.exit);
                            for (frame, id) in [(&mut iteration, head), (&mut state, exit)] {
                                frame.facts.declare(&format!("arr{id}"), &Facts::sort(ty));
                                for key in &roots.preserved {
                                    frame.facts.assume(format!("(= (select field{key} arr{id}) (select field{key} arr{before}))"));
                                }
                                frame.facts.calls.loop_arrays.insert(id);
                                frame
                                    .facts
                                    .tags(id, "((as const (Array Int Bool)) true)".into());
                                frame.locals.get_mut(&edge.binding).unwrap().value = match ty {
                                    Type::Array(a) => Value::Array(a, id),
                                    Type::Record(d) => Value::Record(d, id),
                                    _ => return Err(site.error("invalid aggregate header")),
                                };
                            }
                            for (key, r) in roots.regions() {
                                iteration.facts.regions.insert(
                                    (head, key),
                                    Sweep {
                                        before,
                                        region: r,
                                        header: true,
                                    },
                                );
                                state.facts.regions.insert(
                                    (exit, key),
                                    Sweep {
                                        before,
                                        region: r,
                                        header: false,
                                    },
                                );
                            }
                            state.locals.get_mut(&edge.binding).unwrap().version = edge.output;
                            continue;
                        }
                        if matches!(slot.declaration.ty, Type::Bool) {
                            for (frame, tag) in [(&mut iteration, "body"), (&mut state, "exit")] {
                                let symbol = format!("{tag}{}_{}", site.offset, edge.output);
                                frame.facts.declare(&symbol, "Bool");
                                if cycle.is_some() {
                                    frame.facts.calls.loop_terms.insert(symbol.clone());
                                    frame.facts.calls.terms.insert(symbol.clone());
                                }
                                frame.locals.get_mut(&edge.binding).unwrap().value =
                                    Value::Bool(symbol);
                            }
                            state.locals.get_mut(&edge.binding).unwrap().version = edge.output;
                            continue;
                        }
                        let domains=self.loops.get(&(site.offset,edge.output)).ok_or_else(||site.property("F1105","bounds","while requires independent inductive verification of finite bounds and binding contracts"))?;
                        for (frame, bounds, tag) in [
                            (&mut iteration, domains.iteration, "body"),
                            (&mut state, domains.exit, "exit"),
                        ] {
                            let name = format!("{tag}{}_{}", site.offset, edge.output);
                            let binding = frame
                                .locals
                                .get_mut(&edge.binding)
                                .ok_or_else(|| site.error("missing loop binding"))?;
                            let family = binding
                                .declaration
                                .ty
                                .num_family()
                                .ok_or_else(|| site.error("missing numerical family"))?;
                            frame.facts.declare(&name, "Int");
                            if cycle.is_some() {
                                frame.facts.calls.loop_terms.insert(name.clone());
                                frame.facts.calls.terms.insert(name.clone());
                            }
                            frame.facts.assume(format!(
                                "(and (<= {} {name}) (<= {name} {}))",
                                solver::smt_int(bounds.lo),
                                solver::smt_int(bounds.hi)
                            ));
                            // A break can update just part of the carried tuple.
                            // Only a normal crossing has a common exit count.
                            if domains.indexed
                                && !(tag == "exit" && cycle.is_some_and(|s| s.breaks))
                            {
                                let (_, initial) = binding.value.number(*site)?;
                                let lo = solver::smt_int(domains.change.lo);
                                let hi = solver::smt_int(domains.change.hi);
                                frame.facts.assume(format!("(and (<= (+ {initial} (* {k} {lo})) {name}) (<= {name} (+ {initial} (* {k} {hi}))))"));
                            }
                            binding.value = Value::Num(family, name);
                        }
                        state.locals.get_mut(&edge.binding).unwrap().version = edge.output;
                    }
                    for edge in carried {
                        if let Some((other, total)) = self
                            .loops
                            .get(&(site.offset, edge.output))
                            .and_then(|d| d.partner)
                        {
                            let partner = carried
                                .iter()
                                .find(|e| e.input == other)
                                .ok_or_else(|| site.error("missing related input"))?;
                            for (frame, tag) in [(&mut iteration, "body"), (&mut state, "exit")] {
                                frame.facts.assume(format!(
                                    "(= (+ {tag}{}_{} {tag}{}_{}) {})",
                                    site.offset,
                                    edge.output,
                                    site.offset,
                                    partner.output,
                                    solver::smt_int(total)
                                ));
                            }
                        }
                    }
                    if let Some((output, binding)) = cycle.and_then(|c| c.exhaustion) {
                        let (_, limit) = state
                            .locals
                            .get(&binding)
                            .ok_or_else(|| site.error("missing stable loop limit"))?
                            .value
                            .number(*site)?;
                        state
                            .facts
                            .assume(format!("(= exit{}_{} {limit})", site.offset, output));
                    }
                    let Value::Bool(guard) = self.eval(function, condition, &mut iteration)? else {
                        return Err(site.error("invalid loop guard"));
                    };
                    iteration.facts.assume(guard);
                    let back = self.block(function, body, iteration)?;
                    if let Some(back) = back {
                        self.check_edge(&back, *site, false)?;
                    } else if cycle.is_none() {
                        return Err(site.error("missing loop backedge"));
                    }
                }
                Instruction::Close { site, handle } => {
                    require_disk(function, *site, "Disk.close")?;
                    if !matches!(state.take(*handle)?, Value::Resource(resource) if resource == FILE_HANDLE)
                    {
                        return Err(handle.site.error("Disk.close requires an owned FileHandle"));
                    }
                }
                Instruction::Branch {
                    site,
                    branch,
                    joins,
                } => {
                    let mut edges = self.branch(function, branch, state.clone())?;
                    for (edge_index, edge) in edges.iter_mut().enumerate() {
                        let Some(edge) = edge else { continue };
                        if let Some(binding) = edge
                            .locals
                            .values()
                            .filter(|binding| {
                                !state.locals.contains_key(&binding.declaration.name.offset)
                                    && !binding.moved
                                    && binding.declaration.ty.ownership() == Ownership::Linear
                            })
                            .min_by_key(|binding| binding.declaration.name.offset)
                        {
                            let name = binding.declaration.name;
                            return Err(name.error(format!(
                                "resource '{}' leaves scope without a move",
                                name.text
                            )));
                        }
                        edge.locals.retain(|id, _| state.locals.contains_key(id));
                        for join in joins {
                            let binding = edge
                                .locals
                                .get_mut(&join.binding)
                                .ok_or_else(|| site.error("joined binding is outside its scope"))?;
                            if Some(binding.version) != join.incoming[edge_index] {
                                return Err(
                                    site.error("joined binding disagrees with the incoming value")
                                );
                            }
                            if let Value::Array(_, id) | Value::Record(_, id) = &mut binding.value {
                                let out = join.version;
                                let tags = edge.facts.calls.tags(*id);
                                edge.facts.assume(format!("(= arr{out} arr{id})"));
                                edge.facts.assume(format!("(= dep{out} {tags})"));
                                if edge.facts.calls.arrays.contains(id) {
                                    edge.facts.calls.arrays.insert(out);
                                }
                                if edge.facts.calls.loop_arrays.contains(id) {
                                    edge.facts.calls.loop_arrays.insert(out);
                                }
                                *id = out;
                                binding.version = out;
                                continue;
                            }
                            let term = match &mut binding.value {
                                Value::Bool(term) | Value::Num(_, term) => term,
                                _ => {
                                    return Err(site
                                        .error("only public scalars can join different versions"))
                                }
                            };
                            let joined = format!("j{}", join.version);
                            if edge.facts.calls.path {
                                if edge.facts.calls.loop_path {
                                    edge.facts.calls.loop_terms.insert(joined.clone());
                                }
                                edge.facts.calls.terms.insert(joined.clone());
                            } else {
                                edge.facts.calls.derive(&joined, &[term]);
                            }
                            edge.facts.assume(format!("(= {joined} {term})"));
                            *term = joined;
                            binding.version = join.version;
                        }
                    }
                    let [yes, no] = edges;
                    state = match (yes, no) {
                        (None, None) => return Ok(None),
                        (Some(mut edge), None) | (None, Some(mut edge)) => {
                            edge.facts.calls.partial = true;
                            edge
                        }
                        (Some(mut first), Some(second)) => {
                            if first.loans != second.loans
                                || first.locals.iter().any(|(id, binding)| {
                                    let incoming = &second.locals[id];
                                    binding.moved != incoming.moved
                                        || binding.version != incoming.version
                                })
                            {
                                return Err(site.error(
                                    "incompatible ownership or binding state at conditional join",
                                ));
                            }
                            let calls = &mut first.facts.calls;
                            calls.terms.extend(second.facts.calls.terms.iter().cloned());
                            calls
                                .arrays
                                .extend(second.facts.calls.arrays.iter().copied());
                            // Both arms rejoin. A guard no longer restricts reachability
                            // unless a nested exit filtered one of the incoming paths.
                            calls.partial |= second.facts.calls.partial;
                            calls.loop_path = state.facts.calls.loop_path
                                || (calls.partial
                                    && (calls.loop_path || second.facts.calls.loop_path));
                            calls.path = state.facts.calls.path
                                || (calls.partial && (calls.path || second.facts.calls.path));
                            calls.partial |= state.facts.calls.partial;
                            first.facts.join(second.facts, *site)?;
                            first
                        }
                    };
                    for join in joins {
                        let sort = match state.locals[&join.binding].value {
                            Value::Array(..) | Value::Record(..) => {
                                state.facts.declare(
                                    &format!("arr{}", join.version),
                                    &Facts::sort(state.locals[&join.binding].declaration.ty),
                                );
                                state
                                    .facts
                                    .declare(&format!("dep{}", join.version), "(Array Int Bool)");
                                continue;
                            }
                            Value::Bool(_) => "Bool",
                            _ => "Int",
                        };
                        state.facts.declare(&format!("j{}", join.version), sort);
                    }
                }
            }
        }
        match &block.exit {
            End::Unreachable(site) => {
                if state
                    .locals
                    .values()
                    .any(|b| !b.moved && b.declaration.ty.ownership() == Ownership::Linear)
                {
                    return Err(site.error(
                        "cannot carry a live linear resource through indefinite repetition",
                    ));
                }
                Ok(None)
            }
            End::Transfer { site, leaves, .. } => {
                self.check_edge(&state, *site, *leaves)?;
                if !state.loans.is_empty()
                    || state
                        .locals
                        .values()
                        .any(|b| !b.moved && b.declaration.ty.ownership() == Ownership::Linear)
                {
                    return Err(site.error("loop transfer with an active loan or linear binding"));
                }
                Ok(None)
            }
            End::Fallthrough { .. } => Ok(Some(state)),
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
                if trusted.is_some() {
                    if let Type::Num(family, _) = target {
                        target = Type::Num(family, None);
                    }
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
                Ok(None)
            }
            branch => {
                let edges = self.branch(function, branch, state)?;
                if edges.iter().any(Option::is_some) {
                    return Err(function
                        .name
                        .error("terminal conditional has a continuing arm"));
                }
                Ok(None)
            }
        }
    }

    fn charge_frame(&self, state: &State<'_>, site: Token<'_>) -> Result<(), Diagnostic> {
        if self.typed.array_source {
            // Count retained equations, including previously joined arms.
            let remaining = state
                .facts
                .declarations
                .iter()
                .chain(&state.facts.assertions)
                .try_fold(self.fork_bytes.get(), |left, e| left.checked_sub(e.len()))
                .ok_or_else(|| {
                    site.property(
                        "F1502",
                        "resource-limit",
                        "array branch equation budget exhausted",
                    )
                })?;
            self.fork_bytes.set(remaining);
        }
        Ok(())
    }

    fn branch(
        &self,
        function: &Contract<'a>,
        branch: &End<'a>,
        mut state: State<'a>,
    ) -> Result<[Option<State<'a>>; 2], Diagnostic> {
        self.charge_frame(&state, function.name)?;
        state.facts.calls.partial = false;
        let (guard, yes, no) = match branch {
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
                return Ok([
                    self.block(function, success, opened)?,
                    self.block(function, failure, state)?,
                ]);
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
                let Value::Num(_, term) = state.take(*local)? else {
                    return Err(local.site.error("guard requires a whole number"));
                };
                state.facts.calls.guard(&term);
                (
                    format!("({} {term} {})", comparison.smt(), solver::smt_int(*bound)),
                    yes,
                    no,
                )
            }
            _ => return Err(function.name.error("expected a conditional branch")),
        };
        state.facts.calls.guard(&guard);
        let mut then_state = state.clone();
        then_state.facts.assume(guard.clone());
        state.facts.assume(format!("(not {guard})"));
        let mut edges = [
            self.block(function, yes, then_state)?,
            self.block(function, no, state)?,
        ];
        if let Some(taken) = branch.literal_arm() {
            edges[1 - taken] = None;
        }
        Ok(edges)
    }

    fn binding_contract(
        &self,
        state: &State<'a>,
        binding: Token<'_>,
        ty: Type<'a>,
        site: Token<'_>,
        value: &Value<'a>,
    ) -> Result<(), Diagnostic> {
        if let Some(reason) = state.violation(value, ty, site)? {
            return Err(binding.property(
                "F1104",
                "refinement",
                if state.facts.inductive {
                    format!(
                        "cannot verify binding '{}' under the loop invariant ({reason})",
                        binding.text
                    )
                } else {
                    format!(
                        "binding '{}' violates its declared contract: {reason}",
                        binding.text
                    )
                },
            ));
        }
        Ok(())
    }

    fn eval(
        &self,
        function: &Contract<'a>,
        expr: &Term<'a>,
        state: &mut State<'a>,
    ) -> Result<Value<'a>, Diagnostic> {
        let site = expr.site;
        match &expr.kind {
            TermKind::Record(op) => self.record(function, expr, op, state),
            TermKind::Array(items) => {
                let Type::Array(shape) = expr.ty else {
                    return Err(site.error("invalid collection type"));
                };
                let array = state.fresh(site, expr.ty, None);
                let mut tags = Vec::new();
                for (i, (start, item)) in items.iter().enumerate() {
                    let value = self.eval(function, item, state)?;
                    if let Some(reason) = state.violation(&value, shape.element.ty(), item.site)? {
                        return Err(start.property(
                            "F1104",
                            "refinement",
                            format!("array element {i} violates its declared contract: {reason}"),
                        ));
                    }
                    let (term, tag, cyclic) = match value {
                        Value::Num(_, term) | Value::Bool(term) => (
                            term.clone(),
                            state.facts.calls.depends(&[&term]),
                            state.facts.calls.depends_on_loop(&[&term]),
                        ),
                        Value::Array(_, id) | Value::Record(_, id) => (
                            format!("arr{id}"),
                            state.facts.calls.arrays.contains(&id),
                            state.facts.calls.loop_arrays.contains(&id),
                        ),
                        _ => return Err(start.error("expected public array element")),
                    };
                    tags.push(tag);
                    if cyclic {
                        state.facts.calls.loop_arrays.insert(site.offset);
                    }
                    state
                        .facts
                        .assume(format!("(= (select arr{} {i}) {term})", site.offset));
                }
                if tags.contains(&true) {
                    let id = site.offset;
                    state.facts.declare(&format!("dep{id}"), "(Array Int Bool)");
                    state.facts.calls.arrays.insert(id);
                    for (i, tag) in tags.into_iter().enumerate() {
                        state
                            .facts
                            .assume(format!("(= (select dep{id} {i}) {tag})"));
                    }
                }
                Ok(array)
            }
            TermKind::Length(owner, _) => {
                let Value::Array(shape, _) = state.take(*owner)? else {
                    return Err(site.error("expected array"));
                };
                Ok(Value::Num(
                    native::NumFamily::Natural,
                    shape.count.to_string(),
                ))
            }
            TermKind::Select(_) | TermKind::Update(_) => {
                let (read, write) = match &expr.kind {
                    TermKind::Select(r) => (r.as_ref(), None),
                    TermKind::Update(w) => (&w.position, Some(w)),
                    _ => return Err(site.error("invalid collection operation")),
                };
                let Value::Array(shape, id) = state.take(read.owner)? else {
                    return Err(site.error("expected array"));
                };
                let mut indices = Vec::new();
                let mut selected = Type::Array(shape);
                for coordinate in read.indices() {
                    let Type::Array(shape) = selected else {
                        return Err(site.error("invalid array path"));
                    };
                    selected = shape.element.ty();
                    let index = self.eval(function, coordinate, state)?;
                    let at = coordinate.site;
                    let (_, i) = index.number(at)?;
                    state.check_index(site, read.owner.version, at, i, shape.count)?;
                    indices.push(i.to_owned());
                }
                if let Some(length) = read.length {
                    let Type::Array(a) = selected else {
                        return Err(length.error("invalid length owner"));
                    };
                    return Ok(Value::Num(native::NumFamily::Natural, a.count.to_string()));
                }
                let i = &indices[0];
                let at = read.index.site;
                let mut path = format!("arr{id}");
                let mut parents = Vec::new();
                for index in &indices {
                    let child = format!("(select {path} {index})");
                    parents.push((path, index));
                    path = child;
                }
                let coordinates: Vec<_> = indices.iter().map(String::as_str).collect();
                if let Some(w) = write {
                    let value = self.eval(function, &w.value, state)?;
                    if let Some(reason) = state.violation(&value, selected, w.value.site)? {
                        return Err(w.start.property(
                            "F1104",
                            "refinement",
                            format!("replacement violates element contract: {reason}"),
                        ));
                    }
                    let (v, dependent, cyclic) = match value {
                        Value::Bool(v) | Value::Num(_, v) => (
                            v.clone(),
                            state.facts.calls.depends(&[&v]),
                            state.facts.calls.depends_on_loop(&[&v]),
                        ),
                        Value::Array(_, root) | Value::Record(_, root) => (
                            format!("arr{root}"),
                            state.facts.calls.arrays.contains(&root),
                            state.facts.calls.loop_arrays.contains(&root),
                        ),
                        _ => return Err(w.start.error("expected public replacement")),
                    };
                    let next = site.offset;
                    let result = state.fresh(site, expr.ty, None);
                    let updated = parents.into_iter().rev().fold(v, |value, (parent, index)| {
                        format!("(store {parent} {index} {value})")
                    });
                    state.facts.assume(format!("(= arr{next} {updated})"));
                    let calls = &state.facts.calls;
                    let tag = calls.path
                        || dependent
                        || calls.depends(&coordinates)
                        || (indices.len() > 1 && calls.arrays.contains(&id));
                    if tag || calls.arrays.contains(&id) {
                        let tags = calls.tags(id);
                        if calls.loop_path
                            || cyclic
                            || calls.depends_on_loop(&coordinates)
                            || calls.loop_arrays.contains(&id)
                        {
                            state.facts.calls.loop_arrays.insert(next);
                        }
                        state.facts.tags(next, format!("(store {tags} {i} {tag})"));
                    }
                    return Ok(result);
                }
                let result = state.fresh(site, expr.ty, None);
                let calls = &state.facts.calls;
                let tagged = if calls.arrays.contains(&id) {
                    let query = crate::budget::smt(format_args!(
                        "{}(define-fun position () Int {i})\n(assert (select dep{id} position))",
                        state.facts
                    ))
                    .map_err(|e| at.property("F1502", "resource-limit", e))?;
                    solver::model(&state.budget, &query, &["position"])
                        .map_err(|e| at.property("F1103", "solver", e))?
                        .is_some()
                } else {
                    false
                };
                let dependent = tagged || calls.depends(&coordinates);
                let cyclic = calls.depends_on_loop(&coordinates)
                    || (tagged && calls.loop_arrays.contains(&id));
                if let Value::Array(_, root) | Value::Record(_, root) = result {
                    state.facts.assume(format!("(= arr{root} {path})"));
                    if dependent {
                        state
                            .facts
                            .tags(root, "((as const (Array Int Bool)) true)".into());
                    }
                    if cyclic {
                        state.facts.calls.loop_arrays.insert(root);
                    }
                    return Ok(result);
                }
                let (Value::Bool(v) | Value::Num(_, v)) = &result else {
                    return Err(site.error("invalid element"));
                };
                if dependent {
                    self.constrain_projection(state, expr, v);
                    if cyclic {
                        state.facts.calls.loop_terms.insert(v.clone());
                    }
                    state.facts.calls.terms.insert(v.clone());
                }
                state.facts.assume(format!("(= {v} {path})"));
                state.facts.observe_region(id, None, i, v);
                Ok(result)
            }
            TermKind::Bool(value) => Ok(Value::Bool(value.to_string())),
            TermKind::Unit => Ok(Value::Unit),
            TermKind::Literal(value) => {
                let family = expr.ty.num_family().unwrap_or(native::NumFamily::Natural);
                Ok(Value::Num(family, solver::smt_int(*value)))
            }
            TermKind::Negate(inner) => {
                let val = self.eval(function, inner, state)?;
                let (family, term) = val.number(inner.site)?;
                if family != native::NumFamily::Integer {
                    return Err(site.error("unary negation requires an integer operand"));
                }
                let neg_term = format!("(- {term})");
                let rep_bounds = format!(
                    "(and (<= {} {neg_term}) (<= {neg_term} {}))",
                    solver::smt_int(i128::from(i64::MIN)),
                    i64::MAX
                );
                let query = crate::budget::smt(format_args!(
                    "{}(define-fun a () Int {term})\n(assert (not {rep_bounds}))",
                    state.facts
                ))
                .map_err(|e| site.property("F1502", "resource-limit", e))?;
                if let Some(values) = solver::model(&state.budget, &query, &["a"])
                    .map_err(|e| site.property("F1103", "solver", e))?
                {
                    let a = values[0];
                    state
                        .facts
                        .calls
                        .check_model(site, &[term], Obligation::Negation)?;
                    if state.facts.inductive {
                        return Err(site.property(
                            "F1105",
                            "bounds",
                            "cannot establish safe negation under the loop invariant",
                        ));
                    }
                    return Err(site.property(
                        "F1102",
                        "arithmetic",
                        format!("-({a}) exceeds supported 64-bit integer representation"),
                    ));
                }
                let var = format!("v{}", site.offset);
                state.facts.declare(&var, "Int");
                state.facts.calls.derive(&var, &[term]);
                state.facts.assume(format!("(= {var} {neg_term})"));
                Ok(Value::Num(native::NumFamily::Integer, var))
            }
            TermKind::Read(local) => state.take(*local),
            TermKind::Acquire(arg) => {
                let source = self.eval(function, arg, state)?;
                let Value::SecretSource(refinement) = source else {
                    return Err(site.error("UnseenSource.read requires an owned UnseenSource"));
                };
                Ok(Value::Secret(native::NumFamily::Natural, Some(refinement)))
            }
            TermKind::Borrow(..) => {
                Err(site.error("pass an explicit borrow directly as a function argument"))
            }
            TermKind::Wrap(arg) => {
                let value = self.eval(function, arg, state)?;
                if matches!(value, Value::Bool(_)) {
                    return Ok(Value::SecretBool);
                }
                let family = match &value {
                    Value::Num(f, _) => *f,
                    _ => {
                        return Err(arg
                            .site
                            .error("cannot wrap: Unseen requires a whole number or bool"))
                    }
                };
                if let Some(reason) = state.violation(&value, Type::Num(family, None), arg.site)? {
                    return Err(arg.site.error(format!(
                        "cannot wrap as Unseen<{}>: {reason}",
                        family.name()
                    )));
                }
                let domain = match arg.ty {
                    Type::Num(_, d) => d,
                    _ => None,
                };
                Ok(Value::Secret(family, domain))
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
                let mut actuals = Vec::new();
                for (arg, &(parameter, spelling)) in arguments.iter().zip(&callee.parameters) {
                    let value = match arg.kind {
                        TermKind::Borrow(owner, kind) => state.borrow(owner, kind)?,
                        _ => self.eval(function, arg, state)?,
                    };
                    if let (Type::Num(_, None), Value::Num(_, term)) = (parameter.ty, &value) {
                        actuals.push(term.clone());
                    }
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
                if !actuals.is_empty() {
                    let rows = self.inputs.get(&callee.name.offset).ok_or_else(|| {
                        site.property("F1105", "bounds", "cannot establish finite calling domain")
                    })?;
                    let mut definitions = String::new();
                    let mut names = vec![];
                    for (i, term) in actuals.iter().enumerate() {
                        let name = format!("input{i}");
                        definitions.push_str(&format!("(define-fun {name} () Int {term})\n"));
                        names.push(name);
                    }
                    let required = domain_formula(site, rows, &names, None)?;
                    let query = crate::budget::smt(format_args!(
                        "{}{definitions}(assert (not {required}))",
                        state.facts
                    ))
                    .map_err(|e| site.property("F1502", "resource-limit", e))?;
                    if solver::model(&state.budget, &query, &["input0"])
                        .map_err(|e| site.property("F1103", "solver", e))?
                        .is_some()
                    {
                        return Err(site.property(
                            "F1105",
                            "bounds",
                            format!(
                                "cannot prove argument containment in the inferred domain of '{}'",
                                callee.name.text
                            ),
                        ));
                    }
                }
                let inferred = self.inferred_returns.get(&callee.name.offset).copied();
                let result = state.fresh(site, callee.result, inferred);
                if let Value::Array(_, root) | Value::Record(_, root) = result {
                    state
                        .facts
                        .tags(root, "((as const (Array Int Bool)) true)".into());
                }
                if let Value::Num(_, symbol) | Value::Bool(symbol) = &result {
                    state.facts.calls.terms.insert(symbol.clone());
                }
                // Containment was proved above without using the result.
                // Keep each input product paired with its own postcondition.
                if let (Value::Num(_, symbol), Some(summaries)) =
                    (&result, self.summaries.get(&callee.name.offset))
                {
                    let rows = &self.inputs[&callee.name.offset];
                    let formula = domain_formula(site, rows, &actuals, Some((summaries, symbol)))?;
                    state.facts.assume(formula);
                }
                Ok(result)
            }
            TermKind::Compare(comparison, left, right) => {
                let lhs = self.eval(function, left, state)?;
                let rhs = self.eval(function, right, state)?;
                if expr.ty.protected() {
                    return Ok(Value::SecretBool);
                }
                let (a, b) = match (&lhs, &rhs) {
                    (Value::Bool(a), Value::Bool(b)) => (a, b),
                    (Value::Num(fa, a), Value::Num(fb, b)) if fa == fb => (a, b),
                    _ => return Err(site.error("incompatible comparison operands")),
                };
                let cmp = comparison.smt();
                let var = format!("v{}", site.offset);
                state.facts.declare(&var, "Bool");
                state.facts.calls.derive(&var, &[a, b]);
                state.facts.assume(format!("(= {var} ({cmp} {a} {b}))"));
                Ok(Value::Bool(var))
            }
            TermKind::Arithmetic(operation, left, right) => {
                use native::Arithmetic::*;
                let lhs = self.eval(function, left, state)?;
                let rhs = self.eval(function, right, state)?;
                let (fa, a) = lhs.number(left.site)?;
                let (fb, b) = rhs.number(right.site)?;
                if fa != fb {
                    return Err(site.error("cannot mix natural and integer in arithmetic"));
                }
                let operator = operation.smt();
                let term = format!("({operator} {a} {b})");
                let mut required = match fa {
                    native::NumFamily::Natural => {
                        format!("(and (<= 0 {term}) (<= {term} {}))", u64::MAX)
                    }
                    native::NumFamily::Integer => format!(
                        "(or (and (<= {} {term}) (<= {term} {})) (and (<= 0 {term}) (<= {term} {})))",
                        solver::smt_int(i128::from(i64::MIN)),
                        i64::MAX,
                        u64::MAX
                    ),
                };
                // For bounded natural products, prove the factor intervals
                // directly. Monotonicity then gives a checked upper endpoint
                // without relying on nonlinear solver search.
                if let (
                    Multiply,
                    native::NumFamily::Natural,
                    Type::Num(_, Some(x)),
                    Type::Num(_, Some(y)),
                ) = (operation, fa, left.ty, right.ty)
                {
                    if let (Some(x), Some(y)) = (
                        crate::council::interval::domain(x),
                        crate::council::interval::domain(y),
                    ) {
                        let (hi, k) = (x.range.1, y.range.1);
                        if hi.checked_mul(k).is_some_and(|p| p <= i128::from(u64::MAX)) {
                            required =
                                format!("(and (<= 0 {a}) (<= {a} {hi}) (<= 0 {b}) (<= {b} {k}))");
                        }
                    }
                }
                if matches!(operation, Divide | Remainder) {
                    required = format!("(and (distinct {b} 0) {required})");
                    if fa == native::NumFamily::Integer {
                        required = format!(
                            "(and (not (and (= {a} {}) (= {b} (- 1)))) {required})",
                            solver::smt_int(i128::from(i64::MIN))
                        );
                    }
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
                    state
                        .facts
                        .calls
                        .check_model(site, &[a, b], Obligation::Arithmetic)?;
                    let (a, b) = (values[0], values[1]);
                    let reason = match operation {
                        Divide | Remainder if b == 0 => Some("divisor is zero".into()),
                        Divide | Remainder
                            if fa == native::NumFamily::Integer
                                && a == i128::from(i64::MIN)
                                && b == -1 =>
                        {
                            Some("division overflows signed 64-bit representation".into())
                        }
                        Subtract if fa == native::NumFamily::Natural && a < b => {
                            Some(format!("{a} - {b} is below zero"))
                        }
                        _ => match native::eval_arithmetic(*operation, a, b) {
                            Some(res) => failure(fa, None, res),
                            None => {
                                Some("arithmetic result exceeds supported representation".into())
                            }
                        },
                    }
                    .ok_or_else(|| {
                        site.error("Z3 returned an inconsistent arithmetic counterexample")
                    })?;
                    if state.facts.inductive {
                        return Err(site.property("F1105", "bounds",
                            format!("cannot establish arithmetic safety under the loop invariant ({reason}, reachability unknown)")));
                    }
                    return Err(site
                        .property(
                            "F1102",
                            "arithmetic",
                            format!("{a} {} {b}; {reason}", site.text),
                        )
                        .evidence(
                            serde_json::json!({"counterexample":{"left":a,"operator":site.text,"right":b}}),
                        ));
                }
                let var = format!("v{}", site.offset);
                state.facts.declare(&var, "Int");
                state.facts.calls.derive(&var, &[a, b]);
                state.facts.assume(format!("(= {var} {term})"));
                Ok(Value::Num(fa, var))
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

fn check_literal(
    family: native::NumFamily,
    site: Token<'_>,
    value: i128,
) -> Result<(), Diagnostic> {
    if let Some(reason) = failure(family, None, value) {
        return Err(site.error(reason));
    }
    Ok(())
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
