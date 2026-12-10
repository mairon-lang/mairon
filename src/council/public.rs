//! Replay of a closed, pure semantic program. Deserialization yields ordinary
//! syntax. Council checks their contracts and call bounds independently and
//! evaluates the closed entry before admitting a public program to Shaper.
mod ranges;
use crate::check::native::{
    Arithmetic, Block, CallKind, Comparison, Exit, Expr, Function, Module, Program, Scalar,
    Signature, WordRefinement,
};
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, String>;
type Table<'a> = HashMap<usize, &'a Function>;
const MAX_PROOF: usize = 1_000_000;
const MAX_STEPS: usize = 1_000_000;
const MAX_CALLS: usize = 1_000_000;
const MAX_FRAMES: usize = 64;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum ContractSite {
    Parameter(usize),
    Return,
}

/// Independently validated public semantic program decoded from untrusted bytes.
/// Restricted construction: only `replay_program` may issue this value after
/// canonical decoding, type/visibility/call-bound checks, universal domain
/// range checks, and closed entry evaluation all succeed.
pub(crate) struct VerifiedPublicProgram {
    entry: usize,
    functions: Vec<Function>,
    bounds: HashMap<usize, (usize, usize)>,
    result: u16,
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
    pub(crate) fn result(&self) -> u16 {
        self.result
    }
    pub(crate) fn semantic_digest(&self) -> &[u8; 32] {
        &self.semantic_digest
    }
}

/// Council's admission of the exact immutable public program used by Shaper.
pub(crate) struct AdmittedProgram<'a> {
    program: &'a Program,
    subject: Vec<u8>,
    result: u16,
    semantic_digest: [u8; 32],
}

impl<'a> AdmittedProgram<'a> {
    pub(crate) fn program(&self) -> &'a Program {
        self.program
    }
    pub(crate) fn subject(&self) -> &[u8] {
        &self.subject
    }
    pub(crate) fn result(&self) -> u16 {
        self.result
    }
    pub(crate) fn semantic_digest(&self) -> &[u8; 32] {
        &self.semantic_digest
    }
}

pub(crate) fn admit(program: &Program) -> Result<AdmittedProgram<'_>> {
    let bytes = encode(
        program.entry(),
        program.modules(),
        program.functions(),
        program.refinements(),
    )?;
    if bytes.len() > MAX_PROOF {
        return Err("public program evidence exceeds size budget".into());
    }
    let verified = replay_program(&bytes)?;
    Ok(AdmittedProgram {
        program,
        subject: bytes,
        result: verified.result,
        semantic_digest: verified.semantic_digest,
    })
}

pub(super) fn encode(
    entry: usize,
    modules: &[Module],
    functions: &[Function],
    refinements: &[WordRefinement],
) -> Result<Vec<u8>> {
    serde_json::to_vec(&(entry, modules, functions, refinements)).map_err(|e| e.to_string())
}

type Subject = (usize, Vec<Module>, Vec<Function>, Vec<WordRefinement>);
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

pub fn replay(bytes: &[u8]) -> Result<u16> {
    Ok(replay_program(bytes)?.result)
}

pub(crate) fn replay_program(bytes: &[u8]) -> Result<VerifiedPublicProgram> {
    use sha2::{Digest, Sha256};
    let (entry, modules, functions, contracts) = decode(bytes)?;
    check_modules(&modules)?;
    let table: Table = functions.iter().map(|f| (f.id, f)).collect();
    if table.len() != functions.len() {
        return Err("duplicate public function".into());
    }
    let main = table.get(&entry).ok_or("missing public entry")?;
    if main.module != 0 || !main.parameters.is_empty() || main.result != Signature::Word {
        return Err("invalid closed public entry".into());
    }
    let mut declarations: HashSet<_> = table.keys().copied().collect();
    let mut edges = HashMap::new();
    for f in &functions {
        let mut locals = HashMap::new();
        let module = modules.get(f.module).ok_or("unknown function module")?;
        let mut calls = Vec::new();
        for &(id, ty) in &f.parameters {
            if !declarations.insert(id) {
                return Err("duplicate public parameter identity".into());
            }
            locals.insert(id, ty.scalar());
        }
        check_block(
            &f.body,
            f.result.scalar(),
            &mut locals,
            &table,
            &mut calls,
            &mut declarations,
        )?;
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
            targets.push(id);
        }
        edges.insert(f.id, targets);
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
        let domain = super::interval::make_domain(ty.conditions.iter().copied().map(Some))
            .ok_or("uninhabited recorded refinement")?;
        if !declarations.insert(ty.id) {
            return Err("duplicate refinement declaration identity".into());
        }
        definitions.insert(ty.id, (ty.module, ty.conditions.as_slice(), domain));
    }
    let mut obligations = HashMap::new();
    for f in &functions {
        let sites = f
            .parameters
            .iter()
            .map(|(id, ty)| (ContractSite::Parameter(*id), *ty))
            .chain(std::iter::once((ContractSite::Return, f.result)));
        for (site, ty) in sites {
            if let Signature::RefinedWord(id) = ty {
                let (module, conditions, domain) =
                    definitions.get(&id).ok_or("unknown signature refinement")?;
                if *module != f.module {
                    return Err("signature refinement belongs to another module".into());
                }
                obligations.insert((f.id, site), Obligation { conditions, domain });
            }
        }
    }
    ranges::verify(&functions, &table, &obligations)?;
    let mut steps = MAX_STEPS;
    let value = run_block(
        &main.body,
        &mut HashMap::new(),
        &table,
        &obligations,
        &mut steps,
        0,
    )?;
    let result = value.word()?;
    let mut hash = Sha256::new();
    hash.update(b"mairon-semantic-program-v1");
    hash.update(bytes);
    let semantic_digest: [u8; 32] = hash.finalize().into();
    Ok(VerifiedPublicProgram {
        entry,
        functions,
        bounds,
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

fn check_expr(
    e: &Expr,
    locals: &HashMap<usize, Scalar>,
    table: &Table,
    calls: &mut Vec<(usize, CallKind)>,
) -> Result<Scalar> {
    Ok(match e {
        Expr::Constant(_) => Scalar::Word,
        Expr::Bool(_) => Scalar::Bool,
        Expr::Local(id) => *locals.get(id).ok_or("unknown public local")?,
        Expr::Call(id, kind, args) => {
            let f = table.get(id).ok_or("unknown public function")?;
            if args.len() != f.parameters.len() {
                return Err("invalid public argument count".into());
            }
            for (arg, (_, ty)) in args.iter().zip(&f.parameters) {
                if check_expr(arg, locals, table, calls)? != ty.scalar() {
                    return Err("invalid public argument type".into());
                }
            }
            calls.push((*id, *kind));
            f.result.scalar()
        }
        Expr::Binary(_, a, b) => {
            if check_expr(a, locals, table, calls)? != Scalar::Word
                || check_expr(b, locals, table, calls)? != Scalar::Word
            {
                return Err("expected public word operands".into());
            }
            Scalar::Word
        }
        Expr::Compare(op, a, b) => {
            let ty = check_expr(a, locals, table, calls)?;
            if check_expr(b, locals, table, calls)? != ty
                || (ty == Scalar::Bool && !matches!(op, Comparison::Equal | Comparison::Unequal))
            {
                return Err("invalid public comparison".into());
            }
            Scalar::Bool
        }
    })
}

fn check_block(
    b: &Block,
    result: Scalar,
    locals: &mut HashMap<usize, Scalar>,
    table: &Table,
    calls: &mut Vec<(usize, CallKind)>,
    declarations: &mut HashSet<usize>,
) -> Result<()> {
    for (id, e) in &b.bindings {
        let ty = check_expr(e, locals, table, calls)?;
        if !declarations.insert(*id) {
            return Err("duplicate public local identity".into());
        }
        locals.insert(*id, ty);
    }
    match &b.exit {
        Exit::Return(e) => {
            if check_expr(e, locals, table, calls)? != result {
                return Err("invalid public return type".into());
            }
        }
        Exit::If { local, yes, no, .. } => {
            if locals.get(local) != Some(&Scalar::Word) {
                return Err("invalid public word guard".into());
            }
            check_block(yes, result, locals, table, calls, declarations)?;
            check_block(no, result, locals, table, calls, declarations)?;
        }
        Exit::When { condition, yes, no } => {
            if check_expr(condition, locals, table, calls)? != Scalar::Bool {
                return Err("expected public Boolean guard".into());
            }
            check_block(yes, result, locals, table, calls, declarations)?;
            check_block(no, result, locals, table, calls, declarations)?;
        }
    }
    for (id, _) in &b.bindings {
        locals.remove(id);
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Value {
    Word(u16),
    Bool(bool),
}
impl Value {
    fn word(self) -> Result<u16> {
        if let Self::Word(v) = self {
            Ok(v)
        } else {
            Err("expected word".into())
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
fn charge(steps: &mut usize, depth: usize) -> Result<()> {
    if depth > 96 || *steps == 0 {
        return Err("closed evaluation exceeds replay budget".into());
    }
    *steps -= 1;
    Ok(())
}
struct Obligation<'a> {
    conditions: &'a [(Comparison, u64)],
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
) -> Result<Value> {
    if let Some(obligation) = obligations.get(&(function, site)) {
        let word = u64::from(value.word()?);
        for &(op, bound) in obligation.conditions {
            charge(steps, depth)?;
            if !compare(op, word, bound) {
                let kind = match site {
                    ContractSite::Parameter(_) => "parameter",
                    ContractSite::Return => "return",
                };
                return Err(format!("public call violates recorded {kind} refinement"));
            }
        }
    }
    Ok(value)
}
fn run_expr(
    e: &Expr,
    locals: &HashMap<usize, Value>,
    table: &Table,
    obligations: &Obligations,
    steps: &mut usize,
    depth: usize,
) -> Result<Value> {
    charge(steps, depth)?;
    Ok(match e {
        Expr::Constant(v) => Value::Word(*v),
        Expr::Bool(v) => Value::Bool(*v),
        Expr::Local(id) => *locals.get(id).ok_or("missing local value")?,
        Expr::Binary(op, a, b) => {
            let a = run_expr(a, locals, table, obligations, steps, depth + 1)?.word()?;
            let b = run_expr(b, locals, table, obligations, steps, depth + 1)?.word()?;
            Value::Word(
                match op {
                    Arithmetic::Add => a.checked_add(b),
                    Arithmetic::Subtract => a.checked_sub(b),
                    Arithmetic::Multiply => a.checked_mul(b),
                    Arithmetic::Divide => a.checked_div(b),
                    Arithmetic::Remainder => a.checked_rem(b),
                }
                .ok_or("undefined public arithmetic")?,
            )
        }
        Expr::Compare(op, a, b) => {
            let a = run_expr(a, locals, table, obligations, steps, depth + 1)?;
            let b = run_expr(b, locals, table, obligations, steps, depth + 1)?;
            Value::Bool(match a {
                Value::Word(x) => compare(*op, x, b.word()?),
                Value::Bool(x) => compare(*op, x, b.boolean()?),
            })
        }
        Expr::Call(id, _, args) => {
            let f = table.get(id).ok_or("missing public callee")?;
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
            let result = run_block(&f.body, &mut frame, table, obligations, steps, depth + 1)?;
            check_value(
                result,
                f.id,
                ContractSite::Return,
                obligations,
                steps,
                depth,
            )?
        }
    })
}
fn run_block(
    mut b: &Block,
    locals: &mut HashMap<usize, Value>,
    table: &Table,
    obligations: &Obligations,
    steps: &mut usize,
    depth: usize,
) -> Result<Value> {
    loop {
        charge(steps, depth)?;
        for (id, e) in &b.bindings {
            let value = run_expr(e, locals, table, obligations, steps, depth + 1)?;
            locals.insert(*id, value);
        }
        b = match &b.exit {
            Exit::Return(e) => return run_expr(e, locals, table, obligations, steps, depth + 1),
            Exit::When { condition, yes, no } => {
                if run_expr(condition, locals, table, obligations, steps, depth + 1)?.boolean()? {
                    yes
                } else {
                    no
                }
            }
            Exit::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => {
                if compare(
                    *comparison,
                    u64::from(locals.get(local).ok_or("missing guard")?.word()?),
                    *bound,
                ) {
                    yes
                } else {
                    no
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn closed(exit: Exit) -> Vec<u8> {
        serde_json::to_vec(&(
            1,
            vec![Module { imports: vec![] }],
            vec![Function {
                id: 1,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Word,
                body: Block {
                    bindings: vec![],
                    exit,
                },
            }],
            Vec::<WordRefinement>::new(),
        ))
        .unwrap()
    }
    fn ret(e: Expr) -> Box<Block> {
        Box::new(Block {
            bindings: vec![],
            exit: Exit::Return(e),
        })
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
                    result: Signature::Word,
                    body: *ret(Expr::Call(4, kind, vec![Expr::Constant(7)])),
                },
                Function {
                    id: 4,
                    module: 2,
                    exported,
                    parameters: vec![(5, Signature::RefinedWord(6))],
                    result: Signature::Word,
                    body: *ret(Expr::Local(5)),
                },
            ];
            let refinements = [WordRefinement {
                id: 6,
                module: refinement_owner,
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
            result: Signature::Word,
            body: *ret(Expr::Constant(7)),
        }];
        for id in 1..=19 {
            functions.push(Function {
                id,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Word,
                body: Block {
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
                Vec::<WordRefinement>::new(),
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
        let subject = |definitions: Vec<WordRefinement>| {
            let main = Function {
                id: 1,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Word,
                body: *ret(Expr::Call(4, CallKind::Local, vec![Expr::Constant(0)])),
            };
            let callee = Function {
                id: 4,
                module: 0,
                exported: false,
                parameters: vec![(2, Signature::RefinedWord(6))],
                result: Signature::RefinedWord(6),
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
        let refined = |id, op, bound| WordRefinement {
            id,
            module: 0,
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
                parameters: vec![(2, Signature::Word)],
                result: Signature::Word,
                body: if guarded {
                    Block {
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
                result: Signature::Word,
                body: *ret(Expr::Constant(7)),
            };
            serde_json::to_vec(&(
                1,
                vec![Module { imports: vec![] }],
                vec![main, unused],
                Vec::<WordRefinement>::new(),
            ))
            .unwrap()
        };
        for (op, guard, bound) in [
            (Arithmetic::Divide, Comparison::Unequal, 0),
            (Arithmetic::Remainder, Comparison::Greater, 0),
            (Arithmetic::Add, Comparison::LessEqual, 65515),
            (Arithmetic::Subtract, Comparison::LessEqual, 20),
            (Arithmetic::Multiply, Comparison::LessEqual, 3276),
        ] {
            assert_eq!(replay(&subject(op, guard, bound, true)).unwrap(), 7);
            assert!(replay(&subject(op, guard, bound, false))
                .unwrap_err()
                .contains("cannot prove public arithmetic"));
        }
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
