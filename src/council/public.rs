//! Replay of a closed, pure semantic program. Deserialization yields ordinary
//! syntax, never a checker-issued Program. The only conclusion is the public
//! value of one invocation, including the recorded parameter and return contracts of its calls.
mod ranges;
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Function, Program, Scalar};
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, String>;
type Table<'a> = HashMap<usize, &'a Function>;
const MAX_PROOF: usize = 1_000_000;
const MAX_STEPS: usize = 1_000_000;

#[derive(Clone, Copy, Eq, PartialEq, Hash, serde::Serialize, serde::Deserialize)]
enum ContractSite {
    Parameter(usize),
    Return,
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct WordContract {
    function: usize,
    site: ContractSite,
    conditions: Vec<(Comparison, u64)>,
}

pub(super) fn contracts(programs: &[crate::parser::Program]) -> Result<Vec<WordContract>> {
    let mut contracts = Vec::new();
    let mut predicate_budget = MAX_PROOF / 8;
    for module in programs {
        let types: HashMap<_, _> = module.types.iter().map(|t| (t.name.text, t)).collect();
        for f in &module.functions {
            let sites = f
                .parameters
                .iter()
                .map(|(name, ty)| (ContractSite::Parameter(name.offset), ty))
                .chain(std::iter::once((ContractSite::Return, &f.result)));
            for (site, ty) in sites {
                if let Some(refinement) = types.get(ty.name.text) {
                    // Every encoded predicate occupies more than eight bytes.
                    predicate_budget = predicate_budget
                        .checked_sub(refinement.conditions.len())
                        .ok_or("public refinement contracts exceed evidence budget")?;
                    let conditions = refinement
                        .conditions
                        .iter()
                        .map(|(op, k)| {
                            Comparison::resolve(*op)
                                .map(|cmp| (cmp, *k))
                                .map_err(|e| e.2.text)
                        })
                        .collect::<Result<_>>()?;
                    contracts.push(WordContract {
                        function: f.name.offset,
                        site,
                        conditions,
                    });
                }
            }
        }
    }
    Ok(contracts)
}

pub fn subject(program: &Program, modules: &[crate::parser::Program]) -> Result<Vec<u8>> {
    let bytes = serde_json::to_vec(&(program.entry(), program.functions(), contracts(modules)?))
        .map_err(|e| e.to_string())?;
    if bytes.len() > MAX_PROOF {
        return Err("public program evidence exceeds size budget".into());
    }
    Ok(bytes)
}

type Subject = (usize, Vec<Function>, Vec<WordContract>);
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
    let (entry, functions, contracts): Subject =
        serde_json::from_slice(bytes).map_err(|e| format!("invalid public evidence: {e}"))?;
    if serde_json::to_vec(&(entry, &functions, &contracts)).map_err(|e| e.to_string())? != bytes {
        return Err("noncanonical public evidence".into());
    }
    Ok((entry, functions, contracts))
}

pub fn replay(bytes: &[u8]) -> Result<u16> {
    let (entry, functions, contracts) = decode(bytes)?;
    let table: Table = functions.iter().map(|f| (f.id, f)).collect();
    if table.len() != functions.len() {
        return Err("duplicate public function".into());
    }
    let main = table.get(&entry).ok_or("missing public entry")?;
    if !main.parameters.is_empty() || main.result != Scalar::Word {
        return Err("invalid closed public entry".into());
    }
    let mut edges = HashMap::new();
    for f in &functions {
        let mut locals = HashMap::new();
        let calls = edges.entry(f.id).or_insert_with(Vec::new);
        for &(id, ty) in &f.parameters {
            if locals.insert(id, ty).is_some() {
                return Err("duplicate public parameter".into());
            }
        }
        check_block(&f.body, f.result, &mut locals, &table, calls)?;
    }
    // Check acyclicity and maximum call depth across *all* arms before
    // evaluating any path. Memoize heights to avoid expanding shared callees.
    let mut heights = HashMap::new();
    for f in &functions {
        height(f.id, &edges, &mut heights, &mut HashSet::new())?;
    }
    let mut obligations = HashMap::new();
    let parameters: HashMap<_, _> = functions
        .iter()
        .flat_map(|f| f.parameters.iter().map(move |(id, ty)| ((f.id, *id), *ty)))
        .collect();
    for c in &contracts {
        let key = (c.function, c.site);
        let ty = match c.site {
            ContractSite::Parameter(id) => parameters.get(&(c.function, id)).copied(),
            ContractSite::Return if c.function != entry => table.get(&c.function).map(|f| f.result),
            ContractSite::Return => None,
        };
        if ty != Some(Scalar::Word)
            || c.conditions.is_empty()
            || obligations.insert(key, c.conditions.as_slice()).is_some()
        {
            return Err("invalid public refinement contract".into());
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
    value.word()
}

fn height(
    id: usize,
    edges: &HashMap<usize, Vec<usize>>,
    done: &mut HashMap<usize, usize>,
    active: &mut HashSet<usize>,
) -> Result<usize> {
    if let Some(&v) = done.get(&id) {
        return Ok(v);
    }
    if active.len() >= 64 || !active.insert(id) {
        return Err("invalid public call graph".into());
    }
    let mut h = 1;
    for &callee in &edges[&id] {
        h = h.max(1 + height(callee, edges, done, active)?);
    }
    if h > 64 {
        return Err("public call depth exceeds budget".into());
    }
    done.insert(id, h);
    active.remove(&id);
    Ok(h)
}

fn check_expr(
    e: &Expr,
    locals: &HashMap<usize, Scalar>,
    table: &Table,
    calls: &mut Vec<usize>,
) -> Result<Scalar> {
    Ok(match e {
        Expr::Constant(_) => Scalar::Word,
        Expr::Bool(_) => Scalar::Bool,
        Expr::Local(id) => *locals.get(id).ok_or("unknown public local")?,
        Expr::Call(id, args) => {
            let f = table.get(id).ok_or("unknown public function")?;
            if args.len() != f.parameters.len() {
                return Err("invalid public argument count".into());
            }
            for (arg, (_, ty)) in args.iter().zip(&f.parameters) {
                if check_expr(arg, locals, table, calls)? != *ty {
                    return Err("invalid public argument type".into());
                }
            }
            calls.push(*id);
            f.result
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
    calls: &mut Vec<usize>,
) -> Result<()> {
    for (id, e) in &b.bindings {
        let ty = check_expr(e, locals, table, calls)?;
        if locals.insert(*id, ty).is_some() {
            return Err("duplicate public local".into());
        }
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
            check_block(yes, result, locals, table, calls)?;
            check_block(no, result, locals, table, calls)?;
        }
        Exit::When { condition, yes, no } => {
            if check_expr(condition, locals, table, calls)? != Scalar::Bool {
                return Err("expected public Boolean guard".into());
            }
            check_block(yes, result, locals, table, calls)?;
            check_block(no, result, locals, table, calls)?;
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
type Obligations<'a> = HashMap<(usize, ContractSite), &'a [(Comparison, u64)]>;

fn check_value(
    value: Value,
    function: usize,
    site: ContractSite,
    obligations: &Obligations,
    steps: &mut usize,
    depth: usize,
) -> Result<Value> {
    if let Some(conditions) = obligations.get(&(function, site)) {
        let word = u64::from(value.word()?);
        for &(op, bound) in *conditions {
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
        Expr::Call(id, args) => {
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
            vec![Function {
                id: 1,
                parameters: vec![],
                result: Scalar::Word,
                body: Block {
                    bindings: vec![],
                    exit,
                },
            }],
            Vec::<WordContract>::new(),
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
                parameters: vec![(2, Scalar::Word)],
                result: Scalar::Word,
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
                parameters: vec![],
                result: Scalar::Word,
                body: *ret(Expr::Constant(7)),
            };
            serde_json::to_vec(&(1, vec![main, unused], Vec::<WordContract>::new())).unwrap()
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
            Expr::Call(1, vec![]),
            Expr::Call(99, vec![]),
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
