//! Replay of a closed, pure semantic program. Deserialization yields ordinary
//! syntax, never a checker-issued Program. The only conclusion is the public
//! value of one invocation. No refinement or source-identity claim is issued.
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Function, Program, Scalar};
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, String>;
type Table<'a> = HashMap<usize, &'a Function>;
const MAX_PROOF: usize = 1_000_000;
const MAX_STEPS: usize = 1_000_000;

pub fn subject(program: &Program) -> Result<Vec<u8>> {
    let bytes =
        serde_json::to_vec(&(program.entry(), program.functions())).map_err(|e| e.to_string())?;
    if bytes.len() > MAX_PROOF {
        return Err("public program evidence exceeds size budget".into());
    }
    Ok(bytes)
}

pub fn replay(bytes: &[u8]) -> Result<u16> {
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
    let (entry, functions): (usize, Vec<Function>) =
        serde_json::from_slice(bytes).map_err(|e| format!("invalid public evidence: {e}"))?;
    if serde_json::to_vec(&(entry, &functions)).map_err(|e| e.to_string())? != bytes {
        return Err("noncanonical public evidence".into());
    }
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
    let mut steps = MAX_STEPS;
    let value = run_block(&main.body, &mut HashMap::new(), &table, &mut steps, 0)?;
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
fn run_expr(
    e: &Expr,
    locals: &HashMap<usize, Value>,
    table: &Table,
    steps: &mut usize,
    depth: usize,
) -> Result<Value> {
    charge(steps, depth)?;
    Ok(match e {
        Expr::Constant(v) => Value::Word(*v),
        Expr::Bool(v) => Value::Bool(*v),
        Expr::Local(id) => *locals.get(id).ok_or("missing local value")?,
        Expr::Binary(op, a, b) => {
            let a = run_expr(a, locals, table, steps, depth + 1)?.word()?;
            let b = run_expr(b, locals, table, steps, depth + 1)?.word()?;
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
            let a = run_expr(a, locals, table, steps, depth + 1)?;
            let b = run_expr(b, locals, table, steps, depth + 1)?;
            Value::Bool(match a {
                Value::Word(x) => compare(*op, x, b.word()?),
                Value::Bool(x) => compare(*op, x, b.boolean()?),
            })
        }
        Expr::Call(id, args) => {
            let f = table.get(id).ok_or("missing public callee")?;
            let mut frame = HashMap::new();
            for ((id, _), arg) in f.parameters.iter().zip(args) {
                frame.insert(*id, run_expr(arg, locals, table, steps, depth + 1)?);
            }
            run_block(&f.body, &mut frame, table, steps, depth + 1)?
        }
    })
}
fn run_block(
    mut b: &Block,
    locals: &mut HashMap<usize, Value>,
    table: &Table,
    steps: &mut usize,
    depth: usize,
) -> Result<Value> {
    loop {
        charge(steps, depth)?;
        for (id, e) in &b.bindings {
            let value = run_expr(e, locals, table, steps, depth + 1)?;
            locals.insert(*id, value);
        }
        b = match &b.exit {
            Exit::Return(e) => return run_expr(e, locals, table, steps, depth + 1),
            Exit::When { condition, yes, no } => {
                if run_expr(condition, locals, table, steps, depth + 1)?.boolean()? {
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
