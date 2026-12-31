//! Replay of a closed, pure semantic program. Deserialization yields ordinary
//! syntax. Council checks their contracts and call bounds independently and
//! derives a closed result or proves non-return before admission to Shaper.
mod ranges;
use crate::check::native::{
    eval_arithmetic, eval_negate, BindingTransition, Block, Bounds, CallKind, Comparison, Exit,
    Expr, Function, IntRep, Module, NumFamily, NumRefinement, Program, Scalar, Signature,
};
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, String>;
type Table<'a> = HashMap<usize, &'a Function>;
fn callee(table: &Table, id: usize) -> Option<super::induction::Callee> {
    let f = table.get(&id)?;
    if !f.body.bindings.is_empty() {
        return None;
    }
    let Exit::Return(value) = &f.body.exit else {
        return None;
    };
    Some((
        f.parameters.iter().map(|(p, _)| *p).collect(),
        value.clone(),
    ))
}

const MAX_PROOF: usize = 1_000_000;
const MAX_STEPS: usize = 1_000_000;
const MAX_CALLS: usize = 1_000_000;
const MAX_FRAMES: usize = 64;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum ContractSite {
    Parameter(usize),
    Binding(usize),
    Return,
}

/// Mandatory entry ABI derived before attempting any closed computation.
/// A numeric function without reachable returns has no result cell.
#[derive(Clone, Copy, Debug)]
pub(crate) enum EntryContract {
    Unit,
    Number(NumFamily, Option<(IntRep, Bounds)>),
}

impl EntryContract {
    fn verified(signature: Signature, bounds: Option<Bounds>) -> Result<Self> {
        match signature {
            Signature::Unit if bounds.is_none() => Ok(Self::Unit),
            Signature::Num(family) | Signature::Refined(family, _) => {
                let domain = match bounds {
                    Some(b) => Some((
                        IntRep::for_bounds(b).ok_or("invalid entry return width")?,
                        b,
                    )),
                    None => None,
                };
                Ok(Self::Number(family, domain))
            }
            _ => Err("invalid entry return contract".into()),
        }
    }

    pub(crate) fn output_signed(self) -> Option<bool> {
        match self {
            Self::Unit => None,
            Self::Number(_, Some((rep, _))) => Some(rep.signed()),
            Self::Number(family, None) => Some(family == NumFamily::Integer),
        }
    }
}

/// Optional additional property of the closed entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EntryResult {
    Unclaimed,
    Number(i128, IntRep),
    Diverges,
    Unit,
}

impl EntryResult {
    pub(crate) fn number(self) -> Result<(i128, IntRep)> {
        match self {
            Self::Number(value, rep) => Ok((value, rep)),
            Self::Unclaimed | Self::Diverges | Self::Unit => {
                Err("expected an entry returning a whole number".into())
            }
        }
    }
}

#[derive(Default)]
pub(crate) struct VerifiedOperations {
    pub(crate) results: HashMap<Expr, Bounds>,
    // Hulls of independently checked divisor domains, always minus zero.
    pub(super) divisors: HashMap<Expr, Bounds>,
    // Indexed by function and first joined version. Only contradictions
    // established in every calling context can exclude a predecessor.
    pub(super) excluded_edges: HashMap<(usize, usize), Option<usize>>,
}

/// Independently validated public semantic program decoded from untrusted bytes.
/// Restricted construction: only `replay_program` may issue this value after
/// canonical decoding, type/visibility/call-bound checks, universal domain
/// range checks and mandatory entry contracts succeed.
pub(crate) struct VerifiedPublicProgram {
    pub(crate) operations: std::sync::Arc<VerifiedOperations>,
    entry: usize,
    functions: Vec<Function>,
    bounds: HashMap<usize, (usize, usize)>,
    param_bounds: HashMap<(usize, usize), Bounds>,
    return_bounds: HashMap<usize, Bounds>,
    binding_types: HashMap<usize, Signature>,
    joined_bounds: HashMap<usize, Bounds>,
    loop_exits: HashMap<(usize, usize), super::interval::LoopDomain>,
    contract: EntryContract,
    result: EntryResult,
    pub(crate) products: super::interface::Products,
    semantic_digest: [u8; 32],
}

impl VerifiedPublicProgram {
    pub(crate) fn entry(&self) -> usize {
        self.entry
    }
    pub(crate) fn functions(&self) -> &[Function] {
        &self.functions
    }
    pub(crate) fn bounds(&self) -> &HashMap<usize, (usize, usize)> {
        &self.bounds
    }
    pub(crate) fn param_bounds(&self) -> &HashMap<(usize, usize), Bounds> {
        &self.param_bounds
    }
    pub(crate) fn return_bounds(&self) -> &HashMap<usize, Bounds> {
        &self.return_bounds
    }
    #[cfg(test)]
    pub(crate) fn binding_types(&self) -> &HashMap<usize, Signature> {
        &self.binding_types
    }
    pub(crate) fn loop_exits(&self) -> &HashMap<(usize, usize), super::interval::LoopDomain> {
        &self.loop_exits
    }
    #[cfg(test)]
    pub(crate) fn joined_bounds(&self) -> &HashMap<usize, Bounds> {
        &self.joined_bounds
    }
    pub(crate) fn contract(&self) -> EntryContract {
        self.contract
    }
    pub(crate) fn result(&self) -> EntryResult {
        self.result
    }
    pub(crate) fn semantic_digest(&self) -> &[u8; 32] {
        &self.semantic_digest
    }
}

/// Council's admission of the exact immutable public program used by Shaper.
pub(crate) struct AdmittedProgram<'a> {
    pub(crate) operations: std::sync::Arc<VerifiedOperations>,
    program: &'a Program,
    subject: Vec<u8>,
    param_bounds: HashMap<(usize, usize), Bounds>,
    return_bounds: HashMap<usize, Bounds>,
    binding_types: HashMap<usize, Signature>,
    joined_bounds: HashMap<usize, Bounds>,
    loop_exits: HashMap<(usize, usize), super::interval::LoopDomain>,
    contract: EntryContract,
    result: EntryResult,
    pub(crate) products: super::interface::Products,
    semantic_digest: [u8; 32],
}

impl<'a> AdmittedProgram<'a> {
    pub(crate) fn program(&self) -> &'a Program {
        self.program
    }
    pub(crate) fn subject(&self) -> &[u8] {
        &self.subject
    }
    pub(crate) fn param_bounds(&self) -> &HashMap<(usize, usize), Bounds> {
        &self.param_bounds
    }
    pub(crate) fn return_bounds(&self) -> &HashMap<usize, Bounds> {
        &self.return_bounds
    }
    pub(crate) fn binding_types(&self) -> &HashMap<usize, Signature> {
        &self.binding_types
    }
    pub(crate) fn loop_exits(&self) -> &HashMap<(usize, usize), super::interval::LoopDomain> {
        &self.loop_exits
    }
    pub(crate) fn joined_bounds(&self) -> &HashMap<usize, Bounds> {
        &self.joined_bounds
    }
    pub(crate) fn contract(&self) -> EntryContract {
        self.contract
    }
    pub(crate) fn result(&self) -> EntryResult {
        self.result
    }
    pub(crate) fn semantic_digest(&self) -> &[u8; 32] {
        &self.semantic_digest
    }
}

pub(crate) fn admit(program: &Program) -> Result<AdmittedProgram<'_>> {
    admit_with_structure(program, None)
}
pub(crate) fn inferred(functions: &[Function]) -> bool {
    functions.iter().any(|f| {
        f.parameters
            .iter()
            .any(|(_, ty)| matches!(ty, Signature::Num(_)))
    })
}

pub(crate) fn admit_with_structure<'a>(
    program: &'a Program,
    structure: Option<&str>,
) -> Result<AdmittedProgram<'a>> {
    let bytes = encode(
        program.entry(),
        program.modules(),
        program.functions(),
        program.refinements(),
    )?;
    let bytes = if let Some(s) = structure {
        if s.len().saturating_add(6 + bytes.len()) > MAX_PROOF {
            return Err("public program evidence exceeds size budget".into());
        }
        [
            if s.contains("\"generic\":{") || inferred(program.functions()) {
                b"C8".as_slice()
            } else {
                b"C7".as_slice()
            },
            &(s.len() as u32).to_le_bytes(),
            s.as_bytes(),
            &bytes,
        ]
        .concat()
    } else {
        bytes
    };
    let verified = replay_program(&bytes)?;
    Ok(AdmittedProgram {
        operations: verified.operations,
        program,
        subject: bytes,
        products: verified.products,
        param_bounds: verified.param_bounds,
        return_bounds: verified.return_bounds,
        binding_types: verified.binding_types,
        joined_bounds: verified.joined_bounds,
        loop_exits: verified.loop_exits,
        contract: verified.contract,
        result: verified.result,
        semantic_digest: verified.semantic_digest,
    })
}

pub(super) fn encode(
    entry: usize,
    modules: &[Module],
    functions: &[Function],
    refinements: &[NumRefinement],
) -> Result<Vec<u8>> {
    encode_evidence(&(entry, modules, functions, refinements))
}

pub(crate) fn encode_evidence(value: &impl serde::Serialize) -> Result<Vec<u8>> {
    struct Evidence(Vec<u8>);
    impl std::io::Write for Evidence {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            if buf.len() > MAX_PROOF - self.0.len() {
                return Err(std::io::Error::other(
                    "public program evidence exceeds size budget",
                ));
            }
            self.0.extend_from_slice(buf);
            Ok(buf.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut out = Evidence(Vec::new());
    serde_json::to_writer(&mut out, value).map_err(|e| e.to_string())?;
    Ok(out.0)
}

type Subject = (usize, Vec<Module>, Vec<Function>, Vec<NumRefinement>);
fn decode(bytes: &[u8]) -> Result<Subject> {
    if bytes.len() > MAX_PROOF {
        return Err("public program evidence exceeds size budget".into());
    }
    // Canonical strings are fixed enum tags and field names, without escapes
    // or delimiters. Limit nesting before the recursive serde visitor runs.
    let mut nesting = 0usize;
    let mut in_string = false;
    for byte in bytes {
        if *byte == b'"' {
            in_string = !in_string;
            continue;
        }
        if in_string {
            if !byte.is_ascii_alphanumeric() && *byte != b'_' {
                return Err("invalid evidence name".into());
            }
            continue;
        }
        match byte {
            b'[' | b'{' => {
                nesting += 1;
                if nesting > 96 {
                    return Err("public evidence nesting exceeds budget".into());
                }
            }
            b']' | b'}' => nesting = nesting.checked_sub(1).ok_or("invalid evidence nesting")?,
            b'\\' => return Err("noncanonical evidence string".into()),
            _ => (),
        }
    }
    let (entry, modules, functions, contracts): Subject =
        serde_json::from_slice(bytes).map_err(|e| format!("invalid public evidence: {e}"))?;
    if encode(entry, &modules, &functions, &contracts)? != bytes {
        return Err("noncanonical public evidence".into());
    }
    Ok((entry, modules, functions, contracts))
}

/// Proof hints are not source declarations. Source replay independently
/// reconstructs every binding and edge before comparing canonical subjects.
pub(super) fn loop_evidence(bytes: &[u8]) -> Result<crate::check::native::Evidence> {
    let (_, _, functions, _) = decode(bytes)?;
    let mut result = crate::check::native::Evidence::default();
    let mut pending: Vec<_> = functions.iter().map(|f| &f.body.exit).collect();
    while let Some(exit) = pending.pop() {
        match exit {
            Exit::Join { branch, next, .. } => {
                pending.push(branch);
                pending.push(&next.exit);
            }
            Exit::Loop {
                site,
                proof,
                body,
                next,
                ..
            } => {
                result.0.insert(*site, proof.clone());
                pending.push(&body.exit);
                pending.push(&next.exit);
            }
            Exit::When { yes, no, .. } | Exit::If { yes, no, .. } => {
                pending.push(&yes.exit);
                pending.push(&no.exit);
            }
            _ => (),
        }
    }
    Ok(result)
}

#[cfg(test)]
pub fn replay(bytes: &[u8]) -> Result<i128> {
    Ok(replay_program(bytes)?.result.number()?.0)
}

pub(super) fn split_structure(bytes: &[u8]) -> Result<(Option<&str>, &[u8])> {
    if bytes.len() > MAX_PROOF {
        return Err("structural evidence exceeds budget".into());
    }
    if !bytes.starts_with(b"C7") && !bytes.starts_with(b"C8") {
        return Ok((None, bytes));
    }
    let len = u32::from_le_bytes(
        bytes
            .get(2..6)
            .ok_or("missing structure length")?
            .try_into()
            .unwrap(),
    ) as usize;
    let s = std::str::from_utf8(bytes.get(6..6 + len).ok_or("missing structural evidence")?)
        .map_err(|_| "invalid structural evidence")?;
    Ok((Some(s), &bytes[6 + len..]))
}
pub(crate) fn replay_program(bytes: &[u8]) -> Result<VerifiedPublicProgram> {
    use sha2::{Digest, Sha256};
    let (structure, core) = split_structure(bytes)?;
    let products = if let Some(s) = structure {
        if !core.starts_with(b"[") {
            return Err("invalid structural core".into());
        }
        super::interface::check(s, core)?
    } else {
        Default::default()
    };
    let (entry, modules, functions, contracts) = decode(core)?;
    check_modules(&modules)?;
    let table: Table = functions.iter().map(|f| (f.id, f)).collect();
    if table.len() != functions.len() {
        return Err("duplicate public function".into());
    }
    let main = table.get(&entry).ok_or("missing public entry")?;
    if main.module != 0 || !main.parameters.is_empty() || main.result == Signature::Bool {
        return Err("invalid closed public entry".into());
    }
    let mut declarations: HashSet<_> = table.keys().copied().collect();
    let mut edges = HashMap::new();
    let mut binding_sites = Vec::new();
    let mut repeated_calls = Vec::new();
    let mut binding_types = HashMap::new();
    for f in &functions {
        let mut locals = HashMap::new();
        let module = modules.get(f.module).ok_or("unknown function module")?;
        let mut calls = Vec::new();
        for &(id, ty) in &f.parameters {
            if !declarations.insert(id) {
                return Err("duplicate public parameter identity".into());
            }
            locals.insert(
                id,
                LocalVersion {
                    ty,
                    writable_binding: None,
                },
            );
        }
        let resumes = Structure {
            targets: Vec::new(),
            function: f,
            table: &table,
            calls: &mut calls,
            declarations: &mut declarations,
            binding_types: &mut binding_types,
            binding_sites: &mut binding_sites,
            repeated_calls: &mut repeated_calls,
        }
        .block(&f.body, &mut locals)?;
        if resumes {
            return Err("public function can reach its closing brace without returning".into());
        }
        let mut targets = Vec::new();
        for (id, kind) in calls {
            let callee = table[&id];
            let visible = match kind {
                CallKind::Local => callee.module == f.module,
                CallKind::Imported => {
                    callee.exported && module.imports.binary_search(&callee.module).is_ok()
                }
            };
            if !visible {
                return Err("public call lacks module visibility".into());
            }
            if !products.reads.contains_key(&id) {
                targets.push(id);
            }
        }
        edges.insert(f.id, targets);
    }
    // Local calls may be omitted from closed arithmetic replay only after
    // proving their whole call tree terminates and has no observable effects.
    let mut repeated = HashSet::new();
    while let Some(id) = repeated_calls.pop() {
        if repeated.insert(id) {
            if !products.reads.contains_key(&id) && table[&id].body.cyclic() {
                return Err("iteration-local calls require acyclic callees".into());
            }
            repeated_calls.extend(edges[&id].iter().copied());
        }
    }
    // Memoize the bounds of each function, while charging each call site.
    let mut bounds = HashMap::new();
    for f in &functions {
        call_bounds(f.id, &edges, &mut bounds, &mut HashSet::new())?;
    }
    let mut definitions = HashMap::new();
    for ty in &contracts {
        if ty.conditions.is_empty() || ty.module >= modules.len() {
            return Err("invalid refinement declaration".into());
        }
        let domain =
            super::interval::make_domain(ty.family, ty.conditions.iter().copied().map(Some))
                .ok_or("uninhabited or unbounded recorded refinement")?;
        if !declarations.insert(ty.id) {
            return Err("duplicate refinement declaration identity".into());
        }
        definitions.insert(
            ty.id,
            (ty.module, ty.family, ty.conditions.as_slice(), domain),
        );
    }
    let mut obligations = HashMap::new();
    for f in &functions {
        let sites = f
            .parameters
            .iter()
            .map(|(id, ty)| (ContractSite::Parameter(*id), *ty))
            .chain(std::iter::once((ContractSite::Return, f.result)));
        for (site, ty) in sites {
            if let Signature::Refined(family, id) = ty {
                let (module, def_family, conditions, domain) =
                    definitions.get(&id).ok_or("unknown signature refinement")?;
                if *module != f.module || *def_family != family {
                    return Err("signature refinement belongs to another module or family".into());
                }
                obligations.insert((f.id, site), Obligation { conditions, domain });
            }
        }
    }
    for (function, version, annotation, ty) in binding_sites {
        if let Signature::Refined(family, id) = ty {
            let (module, def_family, conditions, domain) =
                definitions.get(&id).ok_or("unknown binding refinement")?;
            if (annotation && *module != table[&function].module) || *def_family != family {
                return Err("binding refinement belongs to another module or family".into());
            }
            obligations.insert(
                (function, ContractSite::Binding(version)),
                Obligation { conditions, domain },
            );
        }
    }
    let verified_domains = ranges::verify(
        &functions,
        &table,
        &obligations,
        &bounds,
        &binding_types,
        &products,
    )?;
    let contract = EntryContract::verified(
        main.result,
        verified_domains.return_bounds.get(&entry).copied(),
    )?;
    let mut steps = MAX_STEPS;
    let value = run_block(
        &main.body,
        entry,
        &mut HashMap::new(),
        &mut Execution {
            functions: &table,
            products: &products,
            fields: Default::default(),
        },
        &obligations,
        &mut steps,
        0,
    );
    let result = match (value, contract) {
        (Err(Stop::Invalid(error)), _) => return Err(error),
        (Err(Stop::Unavailable), _) => EntryResult::Unclaimed,
        (Err(Stop::Diverges), _) => EntryResult::Diverges,
        (Ok(Outcome::Return(Value::Unit)), EntryContract::Unit) => EntryResult::Unit,
        (
            Ok(Outcome::Return(Value::Num(result))),
            EntryContract::Number(_, Some((rep, bounds))),
        ) => {
            if !bounds.contains_value(result) {
                return Err("closed entry result outside verified return bounds".into());
            }
            EntryResult::Number(result, rep)
        }
        _ => return Err("closed entry result disagrees with its declared type".into()),
    };
    let mut hash = Sha256::new();
    let extended = inferred(&functions) || structure.is_some_and(|s| s.contains("\"generic\":{"));
    if structure.is_some() && extended != bytes.starts_with(b"C8") {
        return Err("structural evidence version mismatch".into());
    }
    hash.update(if extended {
        b"mairon-semantic-program-v13".as_slice()
    } else if structure.is_some() {
        b"mairon-semantic-program-v12".as_slice()
    } else if functions.iter().any(|f| f.body.cyclic()) {
        b"mairon-semantic-program-v8"
    } else if crate::check::native::uses_unit(&functions) {
        b"mairon-semantic-program-v4"
    } else if functions.iter().any(|f| f.body.has_continuations()) {
        b"mairon-semantic-program-v3"
    } else {
        b"mairon-semantic-program-v2"
    });
    hash.update(bytes);
    let semantic_digest: [u8; 32] = hash.finalize().into();
    Ok(VerifiedPublicProgram {
        operations: verified_domains.operations.into(),
        products,
        entry,
        functions,
        bounds,
        param_bounds: verified_domains.param_bounds,
        return_bounds: verified_domains.return_bounds,
        binding_types,
        joined_bounds: verified_domains.joined_bounds,
        loop_exits: verified_domains.loop_exits,
        contract,
        result,
        semantic_digest,
    })
}

fn check_modules(modules: &[Module]) -> Result<()> {
    if modules.is_empty() || modules.len() > crate::budget::MODULES {
        return Err("invalid public module count".into());
    }
    for module in modules {
        if module.imports.iter().any(|&id| id >= modules.len())
            || module.imports.windows(2).any(|w| w[0] >= w[1])
        {
            return Err("invalid public module imports".into());
        }
    }
    let mut reachable = HashSet::new();
    let mut pending = vec![0];
    while let Some(id) = pending.pop() {
        if reachable.insert(id) {
            pending.extend(&modules[id].imports);
        }
    }
    if reachable.len() != modules.len() {
        return Err("unreachable public module".into());
    }
    Ok(())
}

fn call_bounds(
    id: usize,
    edges: &HashMap<usize, Vec<usize>>,
    done: &mut HashMap<usize, (usize, usize)>,
    active: &mut HashSet<usize>,
) -> Result<(usize, usize)> {
    if let Some(&v) = done.get(&id) {
        return Ok(v);
    }
    if active.len() >= MAX_FRAMES || !active.insert(id) {
        return Err("invalid public call graph".into());
    }
    let (mut depth, mut count) = (1, 1);
    for &callee in &edges[&id] {
        let (callee_depth, callee_count) = call_bounds(callee, edges, done, active)?;
        depth = depth.max(1 + callee_depth);
        count += callee_count;
        if count > MAX_CALLS {
            return Err("public call count exceeds budget".into());
        }
    }
    if depth > MAX_FRAMES {
        return Err("public call depth exceeds budget".into());
    }
    done.insert(id, (depth, count));
    active.remove(&id);
    Ok((depth, count))
}

#[derive(Clone, Copy)]
struct LocalVersion {
    ty: Signature,
    writable_binding: Option<usize>,
}

type Scope = HashMap<usize, LocalVersion>;

fn expr_hint(e: &Expr, locals: &Scope, table: &Table) -> Option<NumFamily> {
    match e {
        Expr::Constant(n) if *n < 0 => Some(NumFamily::Integer),
        Expr::Constant(_) | Expr::Bool(_) | Expr::Unit | Expr::Compare(..) => None,
        Expr::Negate(_) => Some(NumFamily::Integer),
        Expr::Local(id) => locals.get(id).and_then(|v| v.ty.family()),
        Expr::Call(id, _, _) => table.get(id).and_then(|f| f.result.family()),
        Expr::Binary(_, a, b) => {
            expr_hint(a, locals, table).or_else(|| expr_hint(b, locals, table))
        }
    }
}

fn check_expr(
    e: &Expr,
    locals: &Scope,
    table: &Table,
    calls: &mut Vec<(usize, CallKind)>,
    expected: Option<NumFamily>,
) -> Result<Scalar> {
    Ok(match e {
        Expr::Constant(n) => {
            if IntRep::for_bounds(Bounds::singleton(*n)).is_none() {
                return Err("public literal exceeds supported 64-bit representation".into());
            }
            if *n < 0 {
                Scalar::Num(NumFamily::Integer)
            } else {
                Scalar::Num(expected.unwrap_or(NumFamily::Natural))
            }
        }
        Expr::Bool(_) => Scalar::Bool,
        Expr::Unit => return Err("unit evidence requires an explicit bare return".into()),
        Expr::Negate(inner) => {
            if check_expr(inner, locals, table, calls, Some(NumFamily::Integer))?
                != Scalar::Num(NumFamily::Integer)
            {
                return Err("negation requires public integer operand".into());
            }
            Scalar::Num(NumFamily::Integer)
        }
        Expr::Local(id) => locals
            .get(id)
            .ok_or("unknown or superseded public local version")?
            .ty
            .scalar(),
        Expr::Call(id, kind, args) => {
            let f = table.get(id).ok_or("unknown public function")?;
            if args.len() != f.parameters.len() {
                return Err("invalid public argument count".into());
            }
            for (arg, (_, ty)) in args.iter().zip(&f.parameters) {
                if check_expr(arg, locals, table, calls, ty.family())? != ty.scalar() {
                    return Err("invalid public argument type".into());
                }
            }
            calls.push((*id, *kind));
            f.result.scalar()
        }
        Expr::Binary(_, a, b) => {
            let hint = expected
                .or_else(|| expr_hint(a, locals, table))
                .or_else(|| expr_hint(b, locals, table));
            let ta = check_expr(a, locals, table, calls, hint)?;
            let tb = check_expr(b, locals, table, calls, hint)?;
            match (ta, tb) {
                (Scalar::Num(fa), Scalar::Num(fb)) if fa == fb => Scalar::Num(fa),
                _ => return Err("expected matching public numeric operands".into()),
            }
        }
        Expr::Compare(op, a, b) => {
            let hint = expr_hint(a, locals, table).or_else(|| expr_hint(b, locals, table));
            let ty = check_expr(a, locals, table, calls, hint)?;
            if ty == Scalar::Unit
                || check_expr(b, locals, table, calls, hint)? != ty
                || (ty == Scalar::Bool && !matches!(op, Comparison::Equal | Comparison::Unequal))
            {
                return Err("invalid public comparison".into());
            }
            Scalar::Bool
        }
    })
}

struct Structure<'a, 'r> {
    targets: Vec<Vec<(usize, usize, bool)>>,
    repeated_calls: &'r mut Vec<usize>,
    function: &'a Function,
    table: &'r Table<'a>,
    calls: &'r mut Vec<(usize, CallKind)>,
    declarations: &'r mut HashSet<usize>,
    binding_types: &'r mut HashMap<usize, Signature>,
    binding_sites: &'r mut Vec<(usize, usize, bool, Signature)>,
}

impl Structure<'_, '_> {
    fn block(&mut self, b: &Block, locals: &mut Scope) -> Result<bool> {
        let mut transitions = 0;
        for &(id, ref e) in &b.bindings {
            let transition = b.transitions.get(&id);
            transitions += usize::from(transition.is_some());
            let (writable_binding, contract, previous) = match transition {
                None => (None, None, None),
                Some(BindingTransition::Declare {
                    writable,
                    annotation,
                }) => {
                    if !writable && annotation.is_none() {
                        return Err("redundant public binding declaration transition".into());
                    }
                    (writable.then_some(id), *annotation, None)
                }
                Some(BindingTransition::Set { binding, previous }) => {
                    let old = locals.get(previous)
                        .filter(|old| old.writable_binding == Some(*binding))
                        .ok_or("assignment requires an available mutable binding at its current version")?;
                    (Some(*binding), Some(old.ty), Some(*previous))
                }
            };
            let scalar = check_expr(
                e,
                locals,
                self.table,
                self.calls,
                contract.and_then(Signature::family),
            )?;
            let ty = if let Some(contract) = contract {
                if scalar != contract.scalar() {
                    return Err(format!("incompatible public binding value at version {id}"));
                }
                self.binding_sites
                    .push((self.function.id, id, previous.is_none(), contract));
                contract
            } else {
                match e {
                    Expr::Local(source) => locals[source].ty,
                    Expr::Call(callee, ..) => self.table[callee].result,
                    _ => match scalar {
                        Scalar::Num(family) => Signature::Num(family),
                        Scalar::Bool => Signature::Bool,
                        Scalar::Unit => Signature::Unit,
                    },
                }
            };
            if !self.declarations.insert(id) {
                return Err("duplicate public value version identity".into());
            }
            if let Some(previous) = previous {
                locals.remove(&previous);
            }
            locals.insert(
                id,
                LocalVersion {
                    ty,
                    writable_binding,
                },
            );
            self.binding_types.insert(id, ty);
        }
        if transitions != b.transitions.len() {
            return Err("public transition lacks an ordered value definition".into());
        }
        let result = self.function.result;
        match &b.exit {
            Exit::Loop {
                site,
                proof: _,
                carried,
                condition,
                body,
                next,
            } => {
                if !self.declarations.insert(*site) {
                    return Err("duplicate loop header".into());
                }
                let before = self.calls.len();
                if check_expr(condition, locals, self.table, self.calls, None)? != Scalar::Bool {
                    return Err("invalid loop guard".into());
                }
                let mut after = locals.clone();
                self.targets.push(
                    locals
                        .iter()
                        .filter_map(|(&id, v)| {
                            v.writable_binding
                                .map(|b| (b, id, carried.iter().any(|e| e.binding == b)))
                        })
                        .collect(),
                );
                if !self.block(body, &mut after)? {
                    return Err("invalid loop continuation".into());
                }
                self.repeated_calls
                    .extend(self.calls[before..].iter().map(|&(id, _)| id));
                self.targets.pop();
                let mut expected = Vec::new();
                let outputs: HashMap<_, _> = after
                    .iter()
                    .filter_map(|(&id, v)| v.writable_binding.map(|b| (b, id)))
                    .collect();
                for (&input, v) in locals.iter() {
                    if let Some(binding) = v.writable_binding {
                        let output = *outputs.get(&binding).ok_or("lost loop binding")?;
                        if output != input {
                            expected.push(crate::check::native::Carry {
                                binding,
                                input,
                                output,
                            });
                        }
                    }
                }
                expected.sort_by_key(|e| e.binding);
                if expected != *carried {
                    return Err("incorrect loop edge mapping".into());
                }
                for edge in carried {
                    locals.remove(&edge.input);
                    locals.insert(edge.output, after[&edge.output]);
                }
                if matches!(next.exit, Exit::Unreachable) {
                    if !matches!(condition, Expr::Bool(true))
                        || !body.exit.only_backedges(true)
                        || !next.bindings.is_empty()
                        || !next.transitions.is_empty()
                    {
                        return Err("unjustified unreachable loop successor".into());
                    }
                    return Ok(false);
                }
                return self.block(next, locals);
            }
            Exit::Unreachable => return Err("unjustified unreachable exit".into()),
            Exit::Transfer { versions, .. } => {
                let target = self.targets.last().ok_or("transfer outside loop")?;
                let mut current: Vec<_> = locals
                    .iter()
                    .filter_map(|(&id, v)| v.writable_binding.map(|b| (b, id)))
                    .collect();
                current.sort_unstable();
                if current != *versions
                    || target.iter().any(|&(binding, id, changes)| {
                        !changes && !current.contains(&(binding, id))
                    })
                {
                    return Err("invalid transfer edge state".into());
                }
                return Ok(false);
            }
            Exit::Resume => return Ok(true),
            Exit::Join {
                branch,
                joins,
                next,
            } => {
                let edges = self.branch(branch, locals)?;
                if let Some(taken) = branch.terminating_literal_arm(joins, next) {
                    if edges[taken].is_some() {
                        return Err("unjustified unreachable public fallthrough".into());
                    }
                    return Ok(false);
                }
                if edges.iter().all(Option::is_none) {
                    return Err("public join has no continuing predecessor".into());
                }
                let current = |scope: &Scope| -> HashMap<_, _> {
                    scope
                        .iter()
                        .filter_map(|(&version, local)| {
                            local.writable_binding.map(|binding| (binding, version))
                        })
                        .collect()
                };
                let incoming = edges.each_ref().map(|edge| edge.as_ref().map(current));
                let outer = current(locals);
                let mut count = 0;
                for (&binding, &previous) in &outer {
                    let versions = incoming
                        .each_ref()
                        .map(|edge| edge.as_ref().and_then(|edge| edge.get(&binding).copied()));
                    if versions
                        .iter()
                        .flatten()
                        .all(|&version| version == previous)
                    {
                        continue;
                    }
                    let join = joins
                        .binary_search_by_key(&binding, |join| join.binding)
                        .ok()
                        .map(|index| &joins[index])
                        .ok_or("public branch assignment lacks a joined version")?;
                    if join.incoming != versions || !self.declarations.insert(join.version) {
                        return Err("join disagrees with incoming public binding versions".into());
                    }
                    let local = locals
                        .remove(&previous)
                        .ok_or("missing joined public binding")?;
                    self.binding_types.insert(join.version, local.ty);
                    self.binding_sites
                        .push((self.function.id, join.version, false, local.ty));
                    locals.insert(join.version, local);
                    count += 1;
                }
                if count != joins.len() {
                    return Err("unexpected or redundant public joined value".into());
                }
                return self.block(next, locals);
            }
            Exit::Return(e) => {
                let returned = if matches!(e, Expr::Unit) {
                    Scalar::Unit
                } else {
                    check_expr(e, locals, self.table, self.calls, result.family())?
                };
                if returned != result.scalar() {
                    return Err("invalid public return type".into());
                }
            }
            branch => {
                if self.branch(branch, locals)?.iter().any(Option::is_some) {
                    return Err("terminal public branch has a fallthrough".into());
                }
            }
        }
        Ok(false)
    }

    fn branch(&mut self, branch: &Exit, locals: &Scope) -> Result<[Option<Scope>; 2]> {
        let arms = branch.arms().ok_or("invalid public join condition")?;
        match branch {
            Exit::If { local, bound, .. } => match locals.get(local).map(|v| v.ty.scalar()) {
                Some(Scalar::Num(NumFamily::Natural)) if *bound < 0 => {
                    return Err("negative bound in natural guard".into());
                }
                Some(Scalar::Num(_)) => (),
                _ => return Err("invalid public numeric guard".into()),
            },
            Exit::When { condition, .. } => {
                if check_expr(condition, locals, self.table, self.calls, None)? != Scalar::Bool {
                    return Err("expected public Boolean guard".into());
                }
            }
            _ => return Err("expected a public conditional branch".into()),
        }
        let mut edges = [None, None];
        for (index, arm) in arms.into_iter().enumerate() {
            let mut arm_scope = locals.clone();
            if self.block(arm, &mut arm_scope)? {
                edges[index] = Some(arm_scope);
            }
        }
        Ok(edges)
    }
}

#[derive(Clone, Copy)]
enum Value {
    Num(i128),
    Bool(bool),
    Unit,
}
impl Value {
    fn number(self) -> Result<i128> {
        if let Self::Num(v) = self {
            Ok(v)
        } else {
            Err("expected whole number".into())
        }
    }
    fn boolean(self) -> Result<bool> {
        if let Self::Bool(v) = self {
            Ok(v)
        } else {
            Err("expected Boolean".into())
        }
    }
}
fn compare<T: Ord>(op: Comparison, a: T, b: T) -> bool {
    match op {
        Comparison::Equal => a == b,
        Comparison::Unequal => a != b,
        Comparison::Less => a < b,
        Comparison::LessEqual => a <= b,
        Comparison::Greater => a > b,
        Comparison::GreaterEqual => a >= b,
    }
}
fn charge(steps: &mut usize, depth: usize) -> Replay<()> {
    if depth > 96 || *steps == 0 {
        return Err(Stop::Unavailable);
    }
    *steps -= 1;
    Ok(())
}
struct Obligation<'a> {
    conditions: &'a [(Comparison, i128)],
    domain: &'a super::interval::Domain,
}

type Obligations<'a> = HashMap<(usize, ContractSite), Obligation<'a>>;

fn check_value(
    value: Value,
    function: usize,
    site: ContractSite,
    obligations: &Obligations,
    steps: &mut usize,
    depth: usize,
) -> Replay<Value> {
    if let Some(obligation) = obligations.get(&(function, site)) {
        let num = value.number()?;
        if obligation.domain.family == NumFamily::Natural && num < 0 {
            return Err("public value violates natural nonnegativity".into());
        }
        for &(op, bound) in obligation.conditions {
            charge(steps, depth)?;
            if !compare(op, num, bound) {
                let kind = match site {
                    ContractSite::Parameter(_) => "parameter",
                    ContractSite::Binding(_) => "binding",
                    ContractSite::Return => "return",
                };
                return Err(format!("public value violates recorded {kind} refinement").into());
            }
        }
    }
    Ok(value)
}
// A proven non-return propagates through argument evaluation and calls.
// Verification errors (including exhaustion) can never prove divergence.
enum Stop {
    // Only the optional summary can exhaust its search or lack a rule.
    Unavailable,
    Invalid(String),
    Diverges,
}
impl From<String> for Stop {
    fn from(error: String) -> Self {
        Self::Invalid(error)
    }
}
impl From<&str> for Stop {
    fn from(error: &str) -> Self {
        Self::Invalid(error.to_owned())
    }
}
type Replay<T> = std::result::Result<T, Stop>;

// Optional closed replay follows the same call/return protocol. A
// completed product is consumed before any subsequent invocation.
struct Execution<'a> {
    functions: &'a Table<'a>,
    products: &'a super::interface::Products,
    fields: std::collections::VecDeque<(usize, Value)>,
}

fn run_expr(
    e: &Expr,
    locals: &HashMap<usize, Value>,
    table: &mut Execution<'_>,
    obligations: &Obligations,
    steps: &mut usize,
    depth: usize,
) -> Replay<Value> {
    charge(steps, depth)?;
    Ok(match e {
        Expr::Constant(v) => Value::Num(*v),
        Expr::Bool(v) => Value::Bool(*v),
        Expr::Unit => Value::Unit,
        Expr::Negate(inner) => {
            let v = run_expr(inner, locals, table, obligations, steps, depth + 1)?.number()?;
            Value::Num(eval_negate(v).ok_or("undefined public negation")?)
        }
        Expr::Local(id) => *locals.get(id).ok_or("missing local value")?,
        Expr::Binary(op, a, b) => {
            let a = run_expr(a, locals, table, obligations, steps, depth + 1)?.number()?;
            let b = run_expr(b, locals, table, obligations, steps, depth + 1)?.number()?;
            Value::Num(eval_arithmetic(*op, a, b).ok_or("undefined public arithmetic")?)
        }
        Expr::Compare(op, a, b) => {
            let a = run_expr(a, locals, table, obligations, steps, depth + 1)?;
            let b = run_expr(b, locals, table, obligations, steps, depth + 1)?;
            Value::Bool(match a {
                Value::Num(x) => compare(*op, x, b.number()?),
                Value::Bool(x) => compare(*op, x, b.boolean()?),
                Value::Unit => return Err("unit is not a comparable operand".into()),
            })
        }
        Expr::Call(id, _, args) => {
            if table.products.reads.contains_key(id) {
                let (slot, value) = table
                    .fields
                    .pop_front()
                    .ok_or("result read outside invocation")?;
                if slot != *id {
                    return Err("result field order mismatch".into());
                }
                return Ok(value);
            }
            if !table.fields.is_empty() {
                return Err("unconsumed result".into());
            }
            let f = table.functions.get(id).ok_or("missing public callee")?;
            let mut frame = HashMap::new();
            for ((id, _), arg) in f.parameters.iter().zip(args) {
                let value = run_expr(arg, locals, table, obligations, steps, depth + 1)?;
                frame.insert(
                    *id,
                    check_value(
                        value,
                        f.id,
                        ContractSite::Parameter(*id),
                        obligations,
                        steps,
                        depth,
                    )?,
                );
            }
            let result = run_block(
                &f.body,
                f.id,
                &mut frame,
                table,
                obligations,
                steps,
                depth + 1,
            )?;
            check_value(
                match result {
                    Outcome::Return(value) => value,
                    _ => return Err("cannot establish a returning call in closed replay".into()),
                },
                f.id,
                ContractSite::Return,
                obligations,
                steps,
                depth,
            )?
        }
    })
}
enum Outcome {
    Transfer(bool, Vec<(usize, usize)>),
    Return(Value),
    Resume,
}
/// A checked interval may exclude every false guard state even when the
/// guard operands change. This proves no progress property on its own.
fn forces_guard(
    expr: &Expr,
    carried: &[crate::check::native::Carry],
    intervals: &[Option<Bounds>],
) -> bool {
    let Expr::Compare(op, l, r) = expr else {
        return false;
    };
    let (id, comparison, bound) = match (&**l, &**r) {
        (Expr::Local(id), Expr::Constant(k)) => (*id, *op, *k),
        (Expr::Constant(k), Expr::Local(id)) => (*id, op.swapped(), *k),
        _ => return false,
    };
    carried.iter().zip(intervals).any(|(u, claim)| {
        u.input == id
            && claim.is_some_and(|b| {
                let r = super::interval::Range::from_bounds(b);
                r.branch(comparison, bound, true) == Some(r)
                    && r.branch(comparison, bound, false).is_none()
            })
    })
}

fn stable(expr: &Expr, carried: &[crate::check::native::Carry]) -> bool {
    match expr {
        Expr::Local(id) => !carried.iter().any(|u| u.input == *id),
        Expr::Bool(_) | Expr::Constant(_) | Expr::Unit => true,
        Expr::Negate(x) => stable(x, carried),
        Expr::Binary(_, x, y) | Expr::Compare(_, x, y) => stable(x, carried) && stable(y, carried),
        Expr::Call(..) => false,
    }
}
fn run_block(
    mut b: &Block,
    function: usize,
    locals: &mut HashMap<usize, Value>,
    table: &mut Execution<'_>,
    obligations: &Obligations,
    steps: &mut usize,
    depth: usize,
) -> Replay<Outcome> {
    loop {
        charge(steps, depth)?;
        for (id, e) in &b.bindings {
            let value = run_expr(e, locals, table, obligations, steps, depth + 1)?;
            let value = check_value(
                value,
                function,
                ContractSite::Binding(*id),
                obligations,
                steps,
                depth,
            )?;
            locals.insert(*id, value);
        }
        b = match &b.exit {
            Exit::Return(e) => {
                if let Some(slots) = table.products.outputs.get(&function) {
                    let start = b
                        .bindings
                        .len()
                        .checked_sub(slots.len())
                        .ok_or("incomplete product")?;
                    for (&slot, (id, _)) in slots.iter().zip(&b.bindings[start..]) {
                        table.fields.push_back((slot, locals[id]));
                    }
                }
                return run_expr(e, locals, table, obligations, steps, depth + 1)
                    .map(Outcome::Return);
            }
            Exit::Loop {
                condition,
                body,
                next,
                ..
            } => {
                let Exit::Loop { carried, proof, .. } = &b.exit else {
                    unreachable!()
                };
                if let crate::check::native::Certificate::Inductive { intervals, .. } = proof {
                    // The safety rule is independent of the closed entry claim.
                    // A stable guard and total backedges prove non-return.
                    // Otherwise a single symbolic edge may prove immediate exit.
                    if run_expr(condition, locals, table, obligations, steps, depth + 1)?
                        .boolean()?
                    {
                        if (stable(condition, carried)
                            || forces_guard(condition, carried, intervals))
                            && body.exit.only_backedges(false)
                        {
                            return Err(Stop::Diverges);
                        }
                        let mut edge = locals.clone();
                        let (leaves, versions) = match run_block(
                            body,
                            function,
                            &mut edge,
                            table,
                            obligations,
                            steps,
                            depth + 1,
                        )? {
                            outcome @ Outcome::Return(_) => return Ok(outcome),
                            Outcome::Transfer(leaves, v) => (leaves, Some(v)),
                            Outcome::Resume => (false, None),
                        };
                        for u in carried {
                            let version = if let Some(v) = &versions {
                                v[v.binary_search_by_key(&u.binding, |p| p.0)
                                    .map_err(|_| "missing edge version")?]
                                .1
                            } else {
                                u.output
                            };
                            let value = *edge.get(&version).ok_or("missing successor")?;
                            locals.insert(u.input, value);
                            locals.insert(u.output, value);
                        }
                        if !leaves
                            && run_expr(condition, locals, table, obligations, steps, depth + 1)?
                                .boolean()?
                        {
                            return Err(Stop::Unavailable);
                        }
                    } else {
                        for u in carried {
                            let v = *locals.get(&u.input).ok_or("missing input")?;
                            locals.insert(u.output, v);
                        }
                    }
                    b = next;
                    continue;
                }
                let t = super::induction::Proof::establish(condition, body, carried, &|id| {
                    callee(table.functions, id)
                })
                .ok_or("invalid recurrence")?;
                let initial = locals.get(&t.driver).ok_or("missing driver")?.number()?;
                let limit =
                    run_expr(t.limit, locals, table, obligations, steps, depth + 1)?.number()?;
                let (k, returned) = t.finish(initial, limit).ok_or(Stop::Unavailable)?;
                if let Some(value) = returned {
                    return Ok(Outcome::Return(Value::Num(
                        value
                            .evaluate(|id| locals.get(&id)?.number().ok())
                            .ok_or("invalid return expression")?,
                    )));
                }
                for update in t.updates {
                    let x = locals
                        .get(&update.edge.input)
                        .ok_or("missing carried value")?
                        .number()?;
                    let delta = update.displacement(initial, t.step, k);
                    let exit = delta
                        .and_then(|d| x.checked_add(d))
                        .ok_or(Stop::Unavailable)?;
                    locals.insert(update.edge.output, Value::Num(exit));
                }
                next
            }
            Exit::Unreachable => return Err("reached impossible successor".into()),
            Exit::Transfer { leaves, versions } => {
                return Ok(Outcome::Transfer(*leaves, versions.clone()))
            }
            Exit::Resume => return Ok(Outcome::Resume),
            Exit::Join {
                branch,
                joins,
                next,
            } => {
                let (index, arm) = run_branch(branch, locals, table, obligations, steps, depth)?;
                match run_block(arm, function, locals, table, obligations, steps, depth + 1)? {
                    Outcome::Resume => (),
                    outcome => return Ok(outcome),
                }
                for join in joins {
                    let value = join.incoming[index]
                        .and_then(|version| locals.get(&version))
                        .copied()
                        .ok_or("missing public join input")?;
                    locals.insert(join.version, value);
                }
                next
            }
            branch => run_branch(branch, locals, table, obligations, steps, depth)?.1,
        }
    }
}

fn run_branch<'a>(
    branch: &'a Exit,
    locals: &HashMap<usize, Value>,
    table: &mut Execution<'_>,
    obligations: &Obligations,
    steps: &mut usize,
    depth: usize,
) -> Replay<(usize, &'a Block)> {
    let taken = match branch {
        Exit::When { condition, .. } => {
            run_expr(condition, locals, table, obligations, steps, depth + 1)?.boolean()?
        }
        Exit::If {
            local,
            comparison,
            bound,
            ..
        } => compare(
            *comparison,
            locals.get(local).ok_or("missing guard")?.number()?,
            *bound,
        ),
        _ => return Err("expected a public conditional branch".into()),
    };
    let index = usize::from(!taken);
    Ok((index, branch.arms().ok_or("missing branch arms")?[index]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::native::Arithmetic;
    fn closed(exit: Exit) -> Vec<u8> {
        serde_json::to_vec(&(
            1,
            vec![Module { imports: vec![] }],
            vec![Function {
                id: 1,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Num(NumFamily::Natural),
                body: Block {
                    transitions: Default::default(),
                    bindings: vec![],
                    exit,
                },
            }],
            Vec::<NumRefinement>::new(),
        ))
        .unwrap()
    }
    fn ret(e: Expr) -> Box<Block> {
        Box::new(Block {
            transitions: Default::default(),
            bindings: vec![],
            exit: Exit::Return(e),
        })
    }
    #[test]
    fn public_encoding_limits_include_json_delimiters() {
        let mut data = "x".repeat(MAX_PROOF - 2);
        assert_eq!(encode_evidence(&data).unwrap().len(), MAX_PROOF);
        data.push('x');
        assert!(encode_evidence(&data).unwrap_err().contains("size budget"));
    }

    #[test]
    fn replay_enforces_direct_import_and_export_for_calls() {
        let subject = |imports, exported, kind, refinement_owner| {
            let modules = [
                Module { imports },
                Module { imports: vec![2] },
                Module { imports: vec![] },
            ];
            let functions = [
                Function {
                    id: 1,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Num(NumFamily::Natural),
                    body: *ret(Expr::Call(4, kind, vec![Expr::Constant(7)])),
                },
                Function {
                    id: 4,
                    module: 2,
                    exported,
                    parameters: vec![(5, Signature::Refined(NumFamily::Natural, 6))],
                    result: Signature::Num(NumFamily::Natural),
                    body: *ret(Expr::Local(5)),
                },
            ];
            let refinements = [NumRefinement {
                id: 6,
                module: refinement_owner,
                family: NumFamily::Natural,
                conditions: vec![(Comparison::Equal, 7)],
            }];
            encode(1, &modules, &functions, &refinements).unwrap()
        };
        assert_eq!(
            replay(&subject(vec![1, 2], true, CallKind::Imported, 2)).unwrap(),
            7
        );
        for (imports, exported, kind) in [
            (vec![1], true, CallKind::Imported),
            (vec![1, 2], false, CallKind::Imported),
            (vec![1, 2], true, CallKind::Local),
        ] {
            assert!(replay(&subject(imports, exported, kind, 2))
                .unwrap_err()
                .contains("call lacks module visibility"));
        }
        assert!(replay(&subject(vec![1, 2], true, CallKind::Imported, 1))
            .unwrap_err()
            .contains("refinement belongs to another module"));
        assert!(replay(&subject(vec![1, 3], true, CallKind::Imported, 2))
            .unwrap_err()
            .contains("invalid public module imports"));
        assert!(replay(&subject(vec![2], true, CallKind::Imported, 2))
            .unwrap_err()
            .contains("unreachable public module"));
    }

    #[test]
    fn replay_charges_repeated_calls_in_uninvoked_functions() {
        let mut functions = vec![Function {
            id: 0,
            module: 0,
            exported: false,
            parameters: vec![],
            result: Signature::Num(NumFamily::Natural),
            body: *ret(Expr::Constant(7)),
        }];
        for id in 1..=19 {
            functions.push(Function {
                id,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Num(NumFamily::Natural),
                body: Block {
                    transitions: Default::default(),
                    bindings: vec![(100 + id, Expr::Call(id - 1, CallKind::Local, vec![]))],
                    exit: Exit::Return(Expr::Call(id - 1, CallKind::Local, vec![])),
                },
            });
        }
        let subject = |functions: &[Function]| {
            serde_json::to_vec(&(
                0,
                vec![Module { imports: vec![] }],
                functions,
                Vec::<NumRefinement>::new(),
            ))
            .unwrap()
        };
        assert_eq!(replay(&subject(&functions[..19])).unwrap(), 7);
        assert!(replay(&subject(&functions))
            .unwrap_err()
            .contains("call count exceeds budget"));
    }

    #[test]
    fn replay_requires_unique_and_inhabited_nominal_refinements() {
        let subject = |definitions: Vec<NumRefinement>| {
            let main = Function {
                id: 1,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Num(NumFamily::Natural),
                body: *ret(Expr::Call(4, CallKind::Local, vec![Expr::Constant(0)])),
            };
            let callee = Function {
                id: 4,
                module: 0,
                exported: false,
                parameters: vec![(2, Signature::Refined(NumFamily::Natural, 6))],
                result: Signature::Refined(NumFamily::Natural, 6),
                body: *ret(Expr::Local(2)),
            };
            serde_json::to_vec(&(
                1,
                vec![Module { imports: vec![] }],
                vec![main, callee],
                definitions,
            ))
            .unwrap()
        };
        let refined = |id, op, bound| NumRefinement {
            id,
            module: 0,
            family: NumFamily::Natural,
            conditions: vec![(op, bound)],
        };
        let valid = || refined(6, Comparison::Equal, 0);
        assert_eq!(replay(&subject(vec![valid()])).unwrap(), 0);
        assert!(replay(&subject(vec![]))
            .unwrap_err()
            .contains("unknown signature refinement"));
        assert!(replay(&subject(vec![valid(), valid()]))
            .unwrap_err()
            .contains("duplicate refinement"));
        assert!(
            replay(&subject(vec![valid(), refined(2, Comparison::Equal, 0)]))
                .unwrap_err()
                .contains("duplicate refinement")
        );
        assert!(replay(&subject(vec![refined(6, Comparison::Less, 0)]))
            .unwrap_err()
            .contains("uninhabited"));
    }

    #[test]
    fn arithmetic_in_unused_bindings_requires_a_proof_for_every_input() {
        let subject = |op, comparison, bound, guarded| {
            let checked = Block {
                transitions: Default::default(),
                bindings: vec![(
                    3,
                    Expr::Binary(op, Box::new(Expr::Constant(20)), Box::new(Expr::Local(2))),
                )],
                exit: Exit::Return(Expr::Constant(0)),
            };
            let unused = Function {
                id: 4,
                module: 0,
                exported: false,
                parameters: vec![(2, Signature::Refined(NumFamily::Natural, 99))],
                result: Signature::Num(NumFamily::Natural),
                body: if guarded {
                    Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::If {
                            local: 2,
                            comparison,
                            bound,
                            yes: Box::new(checked),
                            no: ret(Expr::Constant(0)),
                        },
                    }
                } else {
                    checked
                },
            };
            let main = Function {
                id: 1,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Num(NumFamily::Natural),
                body: *ret(Expr::Constant(7)),
            };
            serde_json::to_vec(&(
                1,
                vec![Module { imports: vec![] }],
                vec![main, unused],
                vec![NumRefinement {
                    id: 99,
                    module: 0,
                    family: NumFamily::Natural,
                    conditions: vec![(Comparison::LessEqual, i128::from(u64::MAX))],
                }],
            ))
            .unwrap()
        };
        for (op, guard, bound) in [
            (Arithmetic::Divide, Comparison::Unequal, 0),
            (Arithmetic::Remainder, Comparison::Greater, 0),
            (
                Arithmetic::Add,
                Comparison::LessEqual,
                i128::from(u64::MAX) - 20,
            ),
            (Arithmetic::Subtract, Comparison::LessEqual, 20),
            (
                Arithmetic::Multiply,
                Comparison::LessEqual,
                i128::from(u64::MAX) / 20,
            ),
        ] {
            assert_eq!(replay(&subject(op, guard, bound, true)).unwrap(), 7);
            assert!(replay(&subject(op, guard, bound, false))
                .unwrap_err()
                .contains("cannot prove public arithmetic"));
        }
    }

    #[test]
    fn native_subtraction_requires_order_on_every_continuation_and_call() {
        use Comparison::{Greater, GreaterEqual, Less, LessEqual};
        let block = |exit| {
            Box::new(Block {
                transitions: Default::default(),
                bindings: vec![],
                exit,
            })
        };
        let guard = |left, op, right, taken: bool| {
            let mut yes = block(Exit::Resume);
            let mut no = ret(Expr::Constant(0));
            if !taken {
                std::mem::swap(&mut yes, &mut no);
            }
            Exit::When {
                condition: Expr::Compare(
                    op,
                    Box::new(Expr::Local(left)),
                    Box::new(Expr::Local(right)),
                ),
                yes,
                no,
            }
        };
        let run = |branch: Exit, second_call: bool| {
            let natural = Signature::Num(NumFamily::Natural);
            let bounded = Signature::Refined(NumFamily::Natural, 99);
            let call = |flag| {
                Expr::Call(
                    5,
                    CallKind::Local,
                    vec![Expr::Constant(3), Expr::Constant(7), Expr::Constant(flag)],
                )
            };
            let entry = if second_call {
                Expr::Binary(Arithmetic::Add, Box::new(call(0)), Box::new(call(1)))
            } else {
                call(0)
            };
            let main = Function {
                id: 1,
                module: 0,
                exported: false,
                parameters: vec![],
                result: natural,
                body: *ret(entry),
            };
            let callee = Function {
                id: 5,
                module: 0,
                exported: false,
                parameters: vec![(2, bounded), (3, bounded), (4, natural)],
                result: natural,
                body: *block(Exit::Join {
                    branch: Box::new(branch),
                    joins: vec![],
                    next: ret(Expr::Binary(
                        Arithmetic::Subtract,
                        Box::new(Expr::Local(3)),
                        Box::new(Expr::Local(2)),
                    )),
                }),
            };
            let domain = NumRefinement {
                id: 99,
                module: 0,
                family: NumFamily::Natural,
                conditions: vec![(LessEqual, 10)],
            };
            replay(&encode(1, &[Module { imports: vec![] }], &[main, callee], &[domain]).unwrap())
        };
        for (a, op, b, taken) in [
            (2, LessEqual, 3, true),
            (3, GreaterEqual, 2, true),
            (2, Greater, 3, false),
            (3, Less, 2, false),
        ] {
            assert_eq!(run(guard(a, op, b, taken), false).unwrap(), 4);
            assert!(run(guard(a, op, b, !taken), false)
                .unwrap_err()
                .contains("cannot prove public arithmetic"));
        }
        let continuing = |branch| {
            block(Exit::Join {
                branch: Box::new(branch),
                joins: vec![],
                next: block(Exit::Resume),
            })
        };
        let split = |local, bound, no| Exit::If {
            local,
            comparison: Comparison::Equal,
            bound,
            yes: continuing(guard(2, LessEqual, 3, true)),
            no,
        };
        assert_eq!(
            run(split(2, 5, continuing(guard(3, Less, 2, false))), false).unwrap(),
            4
        );
        assert!(run(split(2, 5, block(Exit::Resume)), false)
            .unwrap_err()
            .contains("cannot prove public arithmetic"));
        // Only the first calling row selects the guarded continuation.
        assert_eq!(run(split(4, 0, block(Exit::Resume)), false).unwrap(), 4);
        assert!(run(split(4, 0, block(Exit::Resume)), true)
            .unwrap_err()
            .contains("cannot prove public arithmetic"));
    }

    #[test]
    fn replay_checks_dead_arms_and_uses_typed_guards() {
        let select = |guard, unselected| {
            closed(Exit::When {
                condition: guard,
                yes: ret(Expr::Constant(5)),
                no: ret(unselected),
            })
        };
        assert_eq!(
            replay(&select(Expr::Bool(true), Expr::Constant(12))).unwrap(),
            5
        );
        for bad in [
            Expr::Bool(true),
            Expr::Local(33),
            Expr::Call(1, CallKind::Local, vec![]),
            Expr::Call(99, CallKind::Local, vec![]),
        ] {
            assert!(replay(&select(Expr::Bool(true), bad)).is_err());
        }
        assert!(replay(&select(Expr::Constant(1), Expr::Constant(5))).is_err());
        assert!(replay(&closed(Exit::Return(Expr::Binary(
            Arithmetic::Divide,
            Box::new(Expr::Constant(1)),
            Box::new(Expr::Constant(0))
        ))))
        .is_err());
        assert!(replay(&vec![b'['; 1000]).is_err());
    }
}
