//! Function-local virtual registers and explicit control-flow successors.
//! All scalar registers in this IR are public. An owned protected page has
//! a separate consuming operand type and cannot enter a scalar register.
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Signature};
use std::collections::HashMap;

#[derive(Clone, Copy)]
struct Reg(usize);
enum Immediate {
    Word(u16),
    Bool(bool),
    GuardBound(u64),
}
impl Immediate {
    fn value(&self) -> u64 {
        match *self {
            Self::Word(n) => u64::from(n),
            Self::Bool(b) => u64::from(b),
            Self::GuardBound(n) => n,
        }
    }
}
enum Op {
    Constant(Immediate),
    Binary(Arithmetic, Reg, Reg),
    Compare(Comparison, Reg, Reg),
    Call(usize, Vec<Reg>),
}
enum End {
    DestroyInputAndReturn(u16),
    Return(Reg),
    Branch(Reg, usize, usize),
}
struct BasicBlock {
    instructions: Vec<(Reg, Op)>,
    end: End,
}
enum Parameters {
    Public(Vec<(usize, Signature)>),
    ProtectedPage(super::machine::LockedPage),
}
struct Function {
    parameters: Parameters,
    registers: usize,
    entry: usize,
    blocks: Vec<BasicBlock>,
}
pub(crate) struct Functions {
    entry: usize,
    functions: HashMap<usize, Function>,
}
type Locals = HashMap<usize, Reg>;
impl Function {
    fn emit(&mut self, ops: &mut Vec<(Reg, Op)>, op: Op) -> Reg {
        let reg = Reg(self.registers);
        self.registers += 1;
        ops.push((reg, op));
        reg
    }

    fn expr(&mut self, e: &Expr, ops: &mut Vec<(Reg, Op)>, locals: &Locals) -> Result<Reg, String> {
        let op = match e {
            Expr::Local(id) => {
                return locals
                    .get(id)
                    .copied()
                    .ok_or_else(|| "unbound machine operand".into())
            }
            Expr::Constant(v) => Op::Constant(Immediate::Word(*v)),
            Expr::Bool(v) => Op::Constant(Immediate::Bool(*v)),
            Expr::Binary(op, a, b) => {
                Op::Binary(*op, self.expr(a, ops, locals)?, self.expr(b, ops, locals)?)
            }
            Expr::Compare(op, a, b) => {
                Op::Compare(*op, self.expr(a, ops, locals)?, self.expr(b, ops, locals)?)
            }
            Expr::Call(id, _, args) => Op::Call(
                *id,
                args.iter()
                    .map(|arg| self.expr(arg, ops, locals))
                    .collect::<Result<_, _>>()?,
            ),
        };
        Ok(self.emit(ops, op))
    }

    fn block(&mut self, b: &Block, locals: &mut Locals) -> Result<usize, String> {
        let mut instructions = Vec::new();
        let mut bound = Vec::new();
        for (id, e) in &b.bindings {
            let r = self.expr(e, &mut instructions, locals)?;
            locals.insert(*id, r);
            bound.push(*id);
        }
        let end = match &b.exit {
            Exit::Return(e) => End::Return(self.expr(e, &mut instructions, locals)?),
            exit => {
                let (r, yes, no) = match exit {
                    Exit::When { condition, yes, no } => {
                        (self.expr(condition, &mut instructions, locals)?, yes, no)
                    }
                    Exit::If {
                        local,
                        comparison,
                        bound,
                        yes,
                        no,
                    } => {
                        let lhs = *locals.get(local).ok_or("missing branch operand")?;
                        let rhs = self.emit(
                            &mut instructions,
                            Op::Constant(Immediate::GuardBound(*bound)),
                        );
                        (
                            self.emit(&mut instructions, Op::Compare(*comparison, lhs, rhs)),
                            yes,
                            no,
                        )
                    }
                    Exit::Return(_) => unreachable!(),
                };
                End::Branch(r, self.block(yes, locals)?, self.block(no, locals)?)
            }
        };
        for id in bound {
            locals.remove(&id);
        }
        let index = self.blocks.len();
        self.blocks.push(BasicBlock { instructions, end });
        Ok(index)
    }
}
impl Functions {
    pub(crate) fn lower(
        admitted: &crate::council::public::AdmittedProgram,
    ) -> Result<Self, String> {
        let p = admitted.program();
        let mut functions = HashMap::new();
        for source in p.functions() {
            let mut f = Function {
                parameters: Parameters::Public(source.parameters.clone()),
                registers: source.parameters.len(),
                entry: 0,
                blocks: vec![],
            };
            let mut locals = source
                .parameters
                .iter()
                .enumerate()
                .map(|(i, (id, _))| (*id, Reg(i)))
                .collect();
            f.entry = f.block(&source.body, &mut locals)?;
            functions.insert(source.id, f);
        }
        Ok(Self {
            entry: p.entry(),
            functions,
        })
    }

    pub(crate) fn immediate_add(&self) -> Option<(u16, Vec<u16>)> {
        use Op::{Binary, Constant};
        let f = self.functions.get(&self.entry)?;
        let [b] = f.blocks.as_slice() else {
            return None;
        };
        let [(Reg(0), Constant(Immediate::Word(first))), tail @ ..] = b.instructions.as_slice()
        else {
            return None;
        };
        let mut current = 0;
        let mut addends = Vec::new();
        for pair in tail.chunks(2) {
            let [(Reg(rhs), Constant(Immediate::Word(n))), (Reg(dst), Binary(Arithmetic::Add, Reg(a), Reg(b)))] =
                pair
            else {
                return None;
            };
            if *a != current || b != rhs || addends.len() == 101 {
                return None;
            }
            current = *dst;
            addends.push(*n);
        }
        matches!(b.end,End::Return(Reg(r)) if r==current && !addends.is_empty())
            .then_some((*first, addends))
    }
    pub(crate) fn closed_result(&self) -> Result<u16, String> {
        let mut fuel = 1_000_000;
        self.call(self.entry, &[], &mut fuel, 0)?
            .try_into()
            .map_err(|_| "invalid public machine return".into())
    }

    fn call(&self, id: usize, args: &[u64], fuel: &mut usize, depth: usize) -> Result<u64, String> {
        let f = self.functions.get(&id).ok_or("missing machine function")?;
        let Parameters::Public(parameters) = &f.parameters else {
            return Err("protected input requires the hosted ABI".into());
        };
        if depth > 96 || args.len() != parameters.len() {
            return Err("invalid machine call".into());
        }
        // Sparse frames allocate only definitions reached by this invocation.
        let mut frame: HashMap<usize, u64> = args.iter().copied().enumerate().collect();
        let read = |frame: &HashMap<usize, u64>, r: Reg| {
            frame.get(&r.0).copied().ok_or("undefined machine register")
        };
        let mut pc = f.entry;
        loop {
            let block = &f.blocks[pc];
            *fuel = fuel
                .checked_sub(block.instructions.len() + 1)
                .ok_or("machine execution exceeds budget")?;
            for (dest, op) in &block.instructions {
                let value = match op {
                    Op::Constant(v) => v.value(),
                    Op::Call(id, regs) => {
                        let args = regs
                            .iter()
                            .map(|r| read(&frame, *r))
                            .collect::<Result<Vec<_>, _>>()?;
                        self.call(*id, &args, fuel, depth + 1)?
                    }
                    Op::Compare(op, a, b) => {
                        let (a, b) = (read(&frame, *a)?, read(&frame, *b)?);
                        u64::from(match op {
                            Comparison::Equal => a == b,
                            Comparison::Unequal => a != b,
                            Comparison::Less => a < b,
                            Comparison::LessEqual => a <= b,
                            Comparison::Greater => a > b,
                            Comparison::GreaterEqual => a >= b,
                        })
                    }
                    Op::Binary(op, a, b) => {
                        let a =
                            u16::try_from(read(&frame, *a)?).map_err(|_| "invalid machine word")?;
                        let b =
                            u16::try_from(read(&frame, *b)?).map_err(|_| "invalid machine word")?;
                        u64::from(
                            match op {
                                Arithmetic::Add => a.checked_add(b),
                                Arithmetic::Subtract => a.checked_sub(b),
                                Arithmetic::Multiply => a.checked_mul(b),
                                Arithmetic::Divide => a.checked_div(b),
                                Arithmetic::Remainder => a.checked_rem(b),
                            }
                            .ok_or("undefined machine arithmetic")?,
                        )
                    }
                };
                frame.insert(dest.0, value);
            }
            pc = match block.end {
                End::DestroyInputAndReturn(_) => {
                    return Err("protected return in public function".into())
                }
                End::Return(r) => return Ok(read(&frame, r)?),
                End::Branch(r, y, n) => match read(&frame, r)? {
                    0 => n,
                    1 => y,
                    _ => return Err("invalid machine guard".into()),
                },
            };
        }
    }
}
mod encode;

/// The same function and block representation carries the owned input and
/// its mandatory terminal operation. Only the hosted encoder can consume it.
pub(super) fn hosted(
    plan: &crate::check::native::CredentialEntry,
    windows: bool,
) -> Result<(Vec<u8>, [u8; 4]), String> {
    let f = Function {
        parameters: Parameters::ProtectedPage(super::machine::LockedPage::parameter(windows)),
        entry: 0,
        registers: 0,
        blocks: vec![BasicBlock {
            instructions: vec![],
            end: End::DestroyInputAndReturn(plan.result()),
        }],
    };
    encode_hosted(f)
}
fn encode_hosted(f: Function) -> Result<(Vec<u8>, [u8; 4]), String> {
    match (f.parameters, f.blocks.as_slice()) {
        (
            Parameters::ProtectedPage(input),
            [BasicBlock {
                instructions,
                end: End::DestroyInputAndReturn(value),
            }],
        ) if f.entry == 0 && instructions.is_empty() => Ok(input.destroy_and_return(*value)),
        _ => Err("hosted function must consume its input before returning".into()),
    }
}
