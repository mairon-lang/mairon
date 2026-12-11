//! Independent x86-64 decoding and universal symbolic translation validation
//! for multi-function public native modules on Windows x64 and Linux x86-64.
//!
//! Council decodes the actual `.maiword` bytes, checks ABI frame alignment,
//! stack bounds, register preservation, acyclic CALL targets, and instruction
//! reachability, then symbolically executes every control-flow path of each
//! native function to prove exact correspondence with the verified semantic
//! function across all permitted inputs.
use crate::{
    check::native::{Arithmetic, Block, Comparison, Exit, Expr, Function, Scalar},
    council::public::VerifiedPublicProgram,
    shaper::{FunctionLayout, MAX_CODE_SIZE},
};
use std::collections::{HashMap, HashSet, VecDeque};

const MAX_VERIFY_STEPS: usize = 16_384;
const GUARD_PAGE: u32 = 4096;
const RETURN_ADDRESS: u32 = 8;
const PUBLIC_STACK_BUDGET: u32 = 64 * GUARD_PAGE + 80 + RETURN_ADDRESS;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum AbiReg {
    Eax,
    Ecx,
    Edx,
    Esi,
    Edi,
    R8d,
    R9d,
}

fn abi_param_regs(windows: bool) -> &'static [AbiReg] {
    if windows {
        &[AbiReg::Ecx, AbiReg::Edx, AbiReg::R8d, AbiReg::R9d]
    } else {
        &[
            AbiReg::Edi,
            AbiReg::Esi,
            AbiReg::Edx,
            AbiReg::Ecx,
            AbiReg::R8d,
            AbiReg::R9d,
        ]
    }
}

fn abi_shadow_space(windows: bool) -> u32 {
    if windows {
        32
    } else {
        0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Inst {
    SubRsp(u32),
    ProbeFrame,
    AddRsp(u32),
    MovImm(u32),
    LoadReg(AbiReg, u32),
    StoreReg(AbiReg, u32),
    StoreRax64(u32),
    Add,
    Sub,
    Mul,
    Div(bool),
    Compare(Comparison),
    TestJz(usize),
    Jmp(usize),
    Call(u32),
    Ret,
}

fn decode_reg(rex_r: bool, reg_bits: u8, windows: bool) -> Result<AbiReg, String> {
    let reg = match (rex_r, reg_bits) {
        (false, 0) => AbiReg::Eax,
        (false, 1) => AbiReg::Ecx,
        (false, 2) => AbiReg::Edx,
        (false, 6) => AbiReg::Esi,
        (false, 7) => AbiReg::Edi,
        (true, 0) => AbiReg::R8d,
        (true, 1) => AbiReg::R9d,
        _ => return Err("unsupported or callee-saved register in public function".into()),
    };
    if windows && matches!(reg, AbiReg::Edi | AbiReg::Esi) {
        return Err("callee-saved register modified on Windows x64".into());
    }
    Ok(reg)
}

fn decode_rsp_mem(
    bytes: &[u8],
    rex_r: bool,
    windows: bool,
) -> Result<(AbiReg, u32, usize), String> {
    let (&modrm, rest) = bytes
        .split_first()
        .ok_or("truncated stack memory operand")?;
    let mod_bits = modrm >> 6;
    let reg_bits = (modrm >> 3) & 7;
    let rm_bits = modrm & 7;
    if rm_bits != 4 {
        return Err("unsupported memory addressing mode".into());
    }
    let (&sib, rest) = rest.split_first().ok_or("truncated SIB byte")?;
    if sib != 0x24 {
        return Err("only RSP-relative stack addressing is permitted".into());
    }
    let reg = decode_reg(rex_r, reg_bits, windows)?;
    match mod_bits {
        1 => {
            let &d = rest.first().ok_or("truncated disp8")?;
            if d > 127 {
                return Err("negative stack displacement is disallowed".into());
            }
            Ok((reg, u32::from(d), 3))
        }
        2 => {
            if rest.len() < 4 {
                return Err("truncated disp32".into());
            }
            let d = u32::from_le_bytes(rest[..4].try_into().unwrap());
            if d > 8192 {
                return Err("stack displacement exceeds bound".into());
            }
            Ok((reg, d, 6))
        }
        _ => Err("unsupported stack displacement encoding".into()),
    }
}

fn decode_inst(
    func_bytes: &[u8],
    pc: usize,
    func_base: u32,
    module_len: usize,
    windows: bool,
) -> Result<(Inst, usize), String> {
    let b = &func_bytes[pc..];
    match b {
        [0xc6, 0x04, 0x24, 0x00, ..] => Ok((Inst::ProbeFrame, 4)),
        [0x48, 0x83, 0xec, d, ..] if *d <= 127 => Ok((Inst::SubRsp(u32::from(*d)), 4)),
        [0x48, 0x81, 0xec, d0, d1, d2, d3, ..] => {
            let amt = u32::from_le_bytes([*d0, *d1, *d2, *d3]);
            if amt > 4096 {
                return Err("stack allocation exceeds 4096-byte bound".into());
            }
            Ok((Inst::SubRsp(amt), 7))
        }
        [0x48, 0x83, 0xc4, d, ..] if *d <= 127 => Ok((Inst::AddRsp(u32::from(*d)), 4)),
        [0x48, 0x81, 0xc4, d0, d1, d2, d3, ..] => {
            let amt = u32::from_le_bytes([*d0, *d1, *d2, *d3]);
            if amt > 4096 {
                return Err("stack deallocation exceeds 4096-byte bound".into());
            }
            Ok((Inst::AddRsp(amt), 7))
        }
        [0xb8, d0, d1, d2, d3, ..] => {
            Ok((Inst::MovImm(u32::from_le_bytes([*d0, *d1, *d2, *d3])), 5))
        }
        [0x48, 0x89, rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, false, windows)?;
            if reg != AbiReg::Eax {
                return Err("64-bit stack store only permitted from RAX".into());
            }
            Ok((Inst::StoreRax64(disp), 2 + n))
        }
        [0x44, op @ (0x89 | 0x8b), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, true, windows)?;
            let inst = if *op == 0x8b {
                Inst::LoadReg(reg, disp)
            } else {
                Inst::StoreReg(reg, disp)
            };
            Ok((inst, 2 + n))
        }
        [op @ (0x89 | 0x8b), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, false, windows)?;
            let inst = if *op == 0x8b {
                Inst::LoadReg(reg, disp)
            } else {
                Inst::StoreReg(reg, disp)
            };
            Ok((inst, 1 + n))
        }
        [0x01, 0xc8, ..] => Ok((Inst::Add, 2)),
        [0x29, 0xc8, ..] => Ok((Inst::Sub, 2)),
        [0x0f, 0xaf, 0xc1, ..] => Ok((Inst::Mul, 3)),
        [0x31, 0xd2, 0xf7, 0xf1, 0x89, 0xd0, ..] => Ok((Inst::Div(true), 6)),
        [0x31, 0xd2, 0xf7, 0xf1, ..] => Ok((Inst::Div(false), 4)),
        [0x39, 0xc8, 0x0f, c @ 0x92..=0x97, 0xc0, 0x0f, 0xb6, 0xc0, ..] => {
            let cmp = match c {
                0x92 => Comparison::Less,
                0x93 => Comparison::GreaterEqual,
                0x94 => Comparison::Equal,
                0x95 => Comparison::Unequal,
                0x96 => Comparison::LessEqual,
                0x97 => Comparison::Greater,
                _ => unreachable!(),
            };
            Ok((Inst::Compare(cmp), 8))
        }
        [0x85, 0xc0, 0x0f, 0x84, d0, d1, d2, d3, ..] => {
            let offset = u32::from_le_bytes([*d0, *d1, *d2, *d3]) as usize;
            let target = (pc + 8)
                .checked_add(offset)
                .filter(|t| *t < func_bytes.len())
                .ok_or("conditional branch outside function")?;
            Ok((Inst::TestJz(target), 8))
        }
        [0xe9, d0, d1, d2, d3, ..] => {
            let offset = u32::from_le_bytes([*d0, *d1, *d2, *d3]) as usize;
            let target = (pc + 5)
                .checked_add(offset)
                .filter(|t| *t < func_bytes.len())
                .ok_or("unconditional jump outside function")?;
            Ok((Inst::Jmp(target), 5))
        }
        [0xe8, d0, d1, d2, d3, ..] => {
            let rel = i32::from_le_bytes([*d0, *d1, *d2, *d3]) as i64;
            let next_ip = i64::from(func_base) + (pc as i64) + 5;
            let target = next_ip
                .checked_add(rel)
                .and_then(|t| u32::try_from(t).ok())
                .filter(|&t| (t as usize) < module_len)
                .ok_or("call target outside native module")?;
            Ok((Inst::Call(target), 5))
        }
        [0xc3, ..] => Ok((Inst::Ret, 1)),
        _ => Err("unsupported public machine instruction".into()),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum SymExpr {
    Param(usize),
    Const(u32),
    Binary(Arithmetic, usize, usize),
    Compare(Comparison, usize, usize),
    Call(usize, Vec<usize>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SymKind {
    Word,
    Bool,
    Const(u32),
}

impl SymKind {
    fn from_scalar(s: Scalar) -> Self {
        match s {
            Scalar::Word => Self::Word,
            Scalar::Bool => Self::Bool,
        }
    }

    fn is_word_operand(self) -> bool {
        match self {
            Self::Word => true,
            Self::Const(v) => v <= u32::from(u16::MAX),
            Self::Bool => false,
        }
    }

    fn is_compare_word(self) -> bool {
        matches!(self, Self::Word | Self::Const(_))
    }

    fn is_bool(self) -> bool {
        match self {
            Self::Bool => true,
            Self::Const(v) => v <= 1,
            Self::Word => false,
        }
    }

    fn matches_scalar(self, s: Scalar) -> bool {
        match s {
            Scalar::Word => self.is_word_operand(),
            Scalar::Bool => self.is_bool(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SymVal {
    id: usize,
    kind: SymKind,
}

#[derive(Default)]
struct SymArena {
    exprs: Vec<SymExpr>,
    index: HashMap<SymExpr, usize>,
    obligations: VecDeque<usize>,
}

impl SymArena {
    fn intern(&mut self, expr: SymExpr) -> usize {
        if let Some(&id) = self.index.get(&expr) {
            return id;
        }
        let id = self.exprs.len();
        self.exprs.push(expr.clone());
        self.index.insert(expr, id);
        id
    }

    fn require_operation(&mut self, id: usize, diagnostic: &'static str) -> Result<(), String> {
        if self.obligations.pop_front() != Some(id) {
            return Err(diagnostic.into());
        }
        Ok(())
    }

    fn semantic_operation(&mut self, expr: SymExpr) -> usize {
        let id = self.intern(expr);
        self.obligations.push_back(id);
        id
    }

    fn eval_semantic(
        &mut self,
        expr: &Expr,
        env: &HashMap<usize, SymVal>,
        table: &HashMap<usize, &Function>,
    ) -> Result<SymVal, String> {
        Ok(match expr {
            Expr::Constant(n) => {
                let v = u32::from(*n);
                SymVal {
                    id: self.intern(SymExpr::Const(v)),
                    kind: SymKind::Const(v),
                }
            }
            Expr::Bool(b) => {
                let v = u32::from(*b);
                SymVal {
                    id: self.intern(SymExpr::Const(v)),
                    kind: SymKind::Const(v),
                }
            }
            Expr::Local(id) => *env.get(id).ok_or("unbound semantic local")?,
            Expr::Binary(op, a, b) => {
                let a = self.eval_semantic(a, env, table)?;
                let b = self.eval_semantic(b, env, table)?;
                SymVal {
                    id: self.semantic_operation(SymExpr::Binary(*op, a.id, b.id)),
                    kind: SymKind::Word,
                }
            }
            Expr::Compare(op, a, b) => {
                let a = self.eval_semantic(a, env, table)?;
                let b = self.eval_semantic(b, env, table)?;
                SymVal {
                    id: self.intern(SymExpr::Compare(*op, a.id, b.id)),
                    kind: SymKind::Bool,
                }
            }
            Expr::Call(id, _, args) => {
                let callee = table.get(id).ok_or("unknown semantic callee")?;
                let mut sym_args = Vec::with_capacity(args.len());
                for arg in args {
                    sym_args.push(self.eval_semantic(arg, env, table)?.id);
                }
                SymVal {
                    id: self.semantic_operation(SymExpr::Call(*id, sym_args)),
                    kind: SymKind::from_scalar(callee.result.scalar()),
                }
            }
        })
    }
}

#[derive(Clone)]
struct MachState {
    rsp_allocated: u32,
    regs: HashMap<AbiReg, SymVal>,
    stack: Stack,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Width {
    Dword = 4,
    Qword = 8,
}

#[derive(Clone, Default)]
struct Stack(HashMap<u32, (Width, SymVal)>);

impl Stack {
    fn invalidate(&mut self, start: u32, end: u32) {
        self.0
            .retain(|&offset, (width, _)| offset >= end || offset + *width as u32 <= start);
    }

    fn store(&mut self, offset: u32, width: Width, value: SymVal) {
        self.invalidate(offset, offset + width as u32);
        self.0.insert(offset, (width, value));
    }

    fn load(&self, offset: u32, width: Width) -> Option<SymVal> {
        self.0
            .get(&offset)
            .and_then(|&(stored, value)| (stored == width).then_some(value))
    }
}

enum StepEvent {
    Return(SymVal),
    Branch {
        cond: SymVal,
        yes_pc: usize,
        no_pc: usize,
    },
}

struct FunctionVerifier<'a> {
    func: &'a Function,
    frame_size: u32,
    windows: bool,
    steps: Vec<Option<(Inst, usize)>>,
    visited: Vec<bool>,
    func_table: &'a HashMap<usize, &'a Function>,
    offset_to_func: &'a HashMap<u32, &'a Function>,
    bounds: &'a HashMap<usize, (usize, usize)>,
    arena: SymArena,
    budget: usize,
}

impl<'a> FunctionVerifier<'a> {
    fn step_until_event(
        &mut self,
        mut pc: usize,
        state: &mut MachState,
    ) -> Result<StepEvent, String> {
        let shadow = abi_shadow_space(self.windows);
        let param_regs = abi_param_regs(self.windows);
        loop {
            self.budget = self
                .budget
                .checked_sub(1)
                .ok_or("machine verification step budget exceeded")?;
            let (inst, len) = self
                .steps
                .get(pc)
                .copied()
                .flatten()
                .ok_or("machine execution jumped off instruction boundary")?;
            self.visited[pc] = true;
            let next_pc = pc + len;
            match inst {
                Inst::SubRsp(_) | Inst::ProbeFrame => {
                    return Err("unexpected stack prologue operation inside function body".into())
                }
                Inst::AddRsp(amt) => {
                    if state.rsp_allocated == 0 || amt != state.rsp_allocated {
                        return Err("mismatched stack deallocation".into());
                    }
                    state.rsp_allocated = 0;
                    // Must be immediately followed by RET.
                    if !matches!(
                        self.steps.get(next_pc).copied().flatten(),
                        Some((Inst::Ret, _))
                    ) {
                        return Err("stack deallocation must immediately precede RET".into());
                    }
                    pc = next_pc;
                }
                Inst::MovImm(v) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("instruction executed with unbalanced stack".into());
                    }
                    let id = self.arena.intern(SymExpr::Const(v));
                    state.regs.insert(
                        AbiReg::Eax,
                        SymVal {
                            id,
                            kind: SymKind::Const(v),
                        },
                    );
                    pc = next_pc;
                }
                Inst::StoreReg(reg, disp) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("stack store with unbalanced stack".into());
                    }
                    if disp % 4 != 0 || disp + 4 > self.frame_size {
                        return Err("stack store outside local frame bounds".into());
                    }
                    let val = *state
                        .regs
                        .get(&reg)
                        .ok_or("store from uninitialized register")?;
                    state.stack.store(disp, Width::Dword, val);
                    pc = next_pc;
                }
                Inst::StoreRax64(disp) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("64-bit stack store with unbalanced stack".into());
                    }
                    if disp < shadow || disp % 8 != 0 || disp + 8 > self.frame_size {
                        return Err("outgoing stack argument outside frame bounds".into());
                    }
                    let val = *state
                        .regs
                        .get(&AbiReg::Eax)
                        .ok_or("64-bit store from uninitialized RAX")?;
                    state.stack.store(disp, Width::Qword, val);
                    pc = next_pc;
                }
                Inst::LoadReg(reg, disp) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("stack load with unbalanced stack".into());
                    }
                    let val = state
                        .stack
                        .load(disp, Width::Dword)
                        .ok_or("load from uninitialized or incompatible stack slot")?;
                    state.regs.insert(reg, val);
                    pc = next_pc;
                }
                Inst::Add | Inst::Sub | Inst::Mul | Inst::Div(_) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("arithmetic with unbalanced stack".into());
                    }
                    let a = *state
                        .regs
                        .get(&AbiReg::Eax)
                        .ok_or("arithmetic with uninitialized EAX")?;
                    let b = *state
                        .regs
                        .get(&AbiReg::Ecx)
                        .ok_or("arithmetic with uninitialized ECX")?;
                    if !a.kind.is_word_operand() || !b.kind.is_word_operand() {
                        return Err("machine arithmetic requires public word operands".into());
                    }
                    let op = match inst {
                        Inst::Add => Arithmetic::Add,
                        Inst::Sub => Arithmetic::Subtract,
                        Inst::Mul => Arithmetic::Multiply,
                        Inst::Div(false) => Arithmetic::Divide,
                        Inst::Div(true) => Arithmetic::Remainder,
                        _ => unreachable!(),
                    };
                    if matches!(inst, Inst::Div(_)) {
                        state.regs.remove(&AbiReg::Edx);
                    }
                    let id = self.arena.intern(SymExpr::Binary(op, a.id, b.id));
                    self.arena.require_operation(
                        id,
                        "machine arithmetic lacks a matching verified semantic obligation",
                    )?;
                    state.regs.insert(
                        AbiReg::Eax,
                        SymVal {
                            id,
                            kind: SymKind::Word,
                        },
                    );
                    pc = next_pc;
                }
                Inst::Compare(cmp) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("comparison with unbalanced stack".into());
                    }
                    let a = *state
                        .regs
                        .get(&AbiReg::Eax)
                        .ok_or("comparison with uninitialized EAX")?;
                    let b = *state
                        .regs
                        .get(&AbiReg::Ecx)
                        .ok_or("comparison with uninitialized ECX")?;
                    let valid = (a.kind.is_compare_word() && b.kind.is_compare_word())
                        || (a.kind.is_bool()
                            && b.kind.is_bool()
                            && matches!(cmp, Comparison::Equal | Comparison::Unequal));
                    if !valid {
                        return Err("machine comparison operand type mismatch".into());
                    }
                    let id = self.arena.intern(SymExpr::Compare(cmp, a.id, b.id));
                    state.regs.insert(
                        AbiReg::Eax,
                        SymVal {
                            id,
                            kind: SymKind::Bool,
                        },
                    );
                    pc = next_pc;
                }
                Inst::Call(target_offset) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("CALL with unbalanced stack".into());
                    }
                    if self.frame_size % 16 != 8 {
                        return Err("RSP is not 16-byte aligned before CALL".into());
                    }
                    if self.frame_size < shadow {
                        return Err("missing ABI shadow space before CALL".into());
                    }
                    let callee = self
                        .offset_to_func
                        .get(&target_offset)
                        .copied()
                        .ok_or("CALL target is not a verified function entry")?;
                    let caller_depth = self.bounds[&self.func.id].0;
                    let callee_depth = self.bounds[&callee.id].0;
                    if callee_depth >= caller_depth {
                        return Err("CALL violates acyclic call-graph rank".into());
                    }
                    let mut sym_args = Vec::with_capacity(callee.parameters.len());
                    for (i, &(_, sig)) in callee.parameters.iter().enumerate() {
                        let val = if let Some(&reg) = param_regs.get(i) {
                            *state
                                .regs
                                .get(&reg)
                                .ok_or("CALL missing initialized register argument")?
                        } else {
                            let stack_idx = (i - param_regs.len()) as u32;
                            let off = shadow + stack_idx * 8;
                            if off + 8 > self.frame_size {
                                return Err("CALL stack argument outside frame".into());
                            }
                            state
                                .stack
                                .load(off, Width::Qword)
                                .ok_or("CALL missing initialized full-width stack argument")?
                        };
                        if !val.kind.matches_scalar(sig.scalar()) {
                            return Err("CALL argument type disagrees with callee signature".into());
                        }
                        sym_args.push(val.id);
                    }
                    let id = self.arena.intern(SymExpr::Call(callee.id, sym_args));
                    self.arena.require_operation(
                        id,
                        "CALL operands lack a matching verified semantic precondition",
                    )?;

                    // ABI clobbers all caller-saved registers and outgoing shadow/arg slots.
                    state.regs.clear();
                    let outgoing_end = shadow
                        + (callee.parameters.len().saturating_sub(param_regs.len()) as u32) * 8;
                    state.stack.invalidate(0, outgoing_end);
                    state.regs.insert(
                        AbiReg::Eax,
                        SymVal {
                            id,
                            kind: SymKind::from_scalar(callee.result.scalar()),
                        },
                    );
                    pc = next_pc;
                }
                Inst::Jmp(target) => {
                    pc = target;
                }
                Inst::TestJz(no_pc) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("conditional branch with unbalanced stack".into());
                    }
                    let cond = *state
                        .regs
                        .get(&AbiReg::Eax)
                        .ok_or("branch on uninitialized EAX")?;
                    if !cond.kind.is_bool() {
                        return Err("machine branch condition is not a public bool".into());
                    }
                    return Ok(StepEvent::Branch {
                        cond,
                        yes_pc: next_pc,
                        no_pc,
                    });
                }
                Inst::Ret => {
                    if state.rsp_allocated != 0 {
                        return Err("RET reached without restoring RSP".into());
                    }
                    let val = *state
                        .regs
                        .get(&AbiReg::Eax)
                        .ok_or("RET with uninitialized EAX")?;
                    return Ok(StepEvent::Return(val));
                }
            }
        }
    }

    fn verify_block(
        &mut self,
        block: &Block,
        pc: usize,
        mut state: MachState,
        sem_env: &mut HashMap<usize, SymVal>,
    ) -> Result<(), String> {
        let mut bound = Vec::new();
        for (id, expr) in &block.bindings {
            let val = self.arena.eval_semantic(expr, sem_env, self.func_table)?;
            sem_env.insert(*id, val);
            bound.push(*id);
        }
        // The independently range-verified semantic segment supplies the
        // exact arithmetic and call obligations, in evaluation order. Both
        // executions enter it under identical preceding branch predicates.
        let expected = match &block.exit {
            Exit::Return(expr)
            | Exit::When {
                condition: expr, ..
            } => self.arena.eval_semantic(expr, sem_env, self.func_table)?.id,
            Exit::If {
                local,
                comparison,
                bound,
                ..
            } => {
                let lhs = *sem_env.get(local).ok_or("unbound semantic guard local")?;
                let bound = u32::try_from(*bound)
                    .map_err(|_| "semantic guard bound exceeds 32-bit machine immediate")?;
                let rhs = self.arena.intern(SymExpr::Const(bound));
                self.arena
                    .intern(SymExpr::Compare(*comparison, lhs.id, rhs))
            }
        };
        let event = self.step_until_event(pc, &mut state)?;
        let branch = match (&block.exit, event) {
            (Exit::Return(_), StepEvent::Return(actual)) => {
                if actual.id != expected || !actual.kind.matches_scalar(self.func.result.scalar()) {
                    return Err("machine return expression disagrees with semantic function".into());
                }
                None
            }
            (
                Exit::When { yes, no, .. } | Exit::If { yes, no, .. },
                StepEvent::Branch {
                    cond,
                    yes_pc,
                    no_pc,
                },
            ) => {
                if cond.id != expected {
                    return Err("machine branch condition disagrees with semantic guard".into());
                }
                Some((yes, no, yes_pc, no_pc))
            }
            _ => {
                return Err(
                    "machine control-flow structure disagrees with semantic function".into(),
                )
            }
        };
        if !self.arena.obligations.is_empty() {
            return Err("machine segment omitted a verified semantic operation".into());
        }
        if let Some((yes, no, yes_pc, no_pc)) = branch {
            self.verify_block(yes, yes_pc, state.clone(), sem_env)?;
            self.verify_block(no, no_pc, state, sem_env)?;
        }
        for id in bound {
            sem_env.remove(&id);
        }
        Ok(())
    }
}

/// Independently verify that every function in `program` is faithfully
/// implemented by its native x86-64 code slice in `code` across all permitted
/// inputs under the target ABI, with modular call-contract composition.
pub(crate) fn verify_module(
    code: &[u8],
    windows: bool,
    program: &VerifiedPublicProgram,
    layouts: &[FunctionLayout],
) -> Result<(), String> {
    if code.len() < 6 || code.len() > MAX_CODE_SIZE {
        return Err("invalid public native module size".into());
    }
    if layouts.len() != program.functions().len() {
        return Err("native function table length disagrees with semantic program".into());
    }
    let func_table: HashMap<usize, &Function> =
        program.functions().iter().map(|f| (f.id, f)).collect();
    let mut offset_to_func: HashMap<u32, &Function> = HashMap::new();
    let mut seen_ids = HashSet::new();
    let mut cursor = 0u32;
    for (idx, layout) in layouts.iter().enumerate() {
        if idx == 0 && (layout.id != program.entry() || layout.offset != 0) {
            return Err(
                "native module entry must be the verified main function at offset 0".into(),
            );
        }
        if layout.size == 0 || layout.offset != cursor {
            return Err(
                "native function slices must contiguously partition the code section".into(),
            );
        }
        if layout.frame_size > GUARD_PAGE || (layout.frame_size > 0 && layout.frame_size % 16 != 8)
        {
            return Err("invalid native function stack frame size".into());
        }
        if !seen_ids.insert(layout.id) {
            return Err("duplicate native function layout".into());
        }
        let func = *func_table
            .get(&layout.id)
            .ok_or("native function layout references unknown semantic function")?;
        offset_to_func.insert(layout.offset, func);
        cursor = cursor
            .checked_add(layout.size)
            .ok_or("native function layout overflow")?;
    }
    if cursor as usize != code.len() {
        return Err("trailing or unmapped bytes in native code section".into());
    }

    let param_regs = abi_param_regs(windows);
    let shadow = abi_shadow_space(windows);

    let mut ordered: Vec<_> = layouts.iter().collect();
    ordered.sort_unstable_by_key(|layout| program.bounds()[&layout.id].0);
    let mut peaks = HashMap::new();
    for layout in ordered {
        let func = func_table[&layout.id];
        let start = layout.offset as usize;
        let end = start + layout.size as usize;
        let func_bytes = &code[start..end];

        // 1. Independently decode every instruction in the function slice.
        let mut steps = vec![None; func_bytes.len()];
        let mut pc = 0usize;
        while pc < func_bytes.len() {
            let (inst, len) = decode_inst(func_bytes, pc, layout.offset, code.len(), windows)?;
            steps[pc] = Some((inst, len));
            pc += len;
        }
        // Check all internal jump targets land on decoded instruction boundaries.
        for &(inst, _) in steps.iter().flatten() {
            if let Inst::TestJz(target) | Inst::Jmp(target) = inst {
                if steps.get(target).copied().flatten().is_none() {
                    return Err("native branch splits an instruction".into());
                }
            }
        }

        // 2. Check prologue matches layout.frame_size.
        let mut visited = vec![false; func_bytes.len()];
        let body_start = if layout.frame_size > 0 {
            let Some((Inst::SubRsp(amt), len)) = steps.first().copied().flatten() else {
                return Err("missing stack frame prologue".into());
            };
            if amt != layout.frame_size {
                return Err("prologue stack allocation disagrees with function layout".into());
            }
            let Some((Inst::ProbeFrame, probe_len)) = steps.get(len).copied().flatten() else {
                return Err("missing guard-page touch after stack allocation".into());
            };
            visited[0] = true;
            visited[len] = true;
            len + probe_len
        } else {
            if matches!(steps.first().copied().flatten(), Some((Inst::SubRsp(_), _))) {
                return Err("unexpected stack allocation in zero-frame leaf".into());
            }
            0
        };

        // 3. Build initial symbolic machine state and semantic environment.
        let mut arena = SymArena::default();
        let mut regs = HashMap::new();
        let mut stack = Stack::default();
        let mut sem_env = HashMap::new();
        for (i, &(param_id, sig)) in func.parameters.iter().enumerate() {
            let id = arena.intern(SymExpr::Param(i));
            let val = SymVal {
                id,
                kind: SymKind::from_scalar(sig.scalar()),
            };
            sem_env.insert(param_id, val);
            if let Some(&reg) = param_regs.get(i) {
                regs.insert(reg, val);
            } else {
                let stack_idx = (i - param_regs.len()) as u32;
                let off = layout.frame_size + 8 + shadow + stack_idx * 8;
                stack.store(off, Width::Dword, val);
            }
        }
        let state = MachState {
            rsp_allocated: layout.frame_size,
            regs,
            stack,
        };

        // 4. Symbolically verify every control-flow path against the semantic body.
        let mut verifier = FunctionVerifier {
            func,
            frame_size: layout.frame_size,
            windows,
            steps,
            visited,
            func_table: &func_table,
            offset_to_func: &offset_to_func,
            bounds: program.bounds(),
            arena,
            budget: MAX_VERIFY_STEPS,
        };
        verifier.verify_block(&func.body, body_start, state, &mut sem_env)?;

        // 5. Reject any unreachable or unverified instruction inside the function.
        for (idx, entry) in verifier.steps.iter().enumerate() {
            if entry.is_some() && !verifier.visited[idx] {
                return Err("unreachable instruction in native function".into());
            }
        }
        let nested = verifier
            .steps
            .iter()
            .flatten()
            .filter_map(|(inst, _)| match inst {
                Inst::Call(target) => Some(*target),
                _ => None,
            });
        let peak = stack_peak(layout.frame_size, nested, &peaks, windows)?;
        peaks.insert(layout.offset, peak);
    }
    Ok(())
}

fn stack_peak(
    frame: u32,
    targets: impl Iterator<Item = u32>,
    verified_callees: &HashMap<u32, u32>,
    windows: bool,
) -> Result<u32, String> {
    let mut child = 0;
    for target in targets {
        let peak = verified_callees
            .get(&target)
            .ok_or("stack bound requires a verified call target of lower rank")?;
        child = child.max(
            peak.checked_add(RETURN_ADDRESS)
                .ok_or("native stack bound overflow")?,
        );
    }
    let peak = frame
        .checked_add(child)
        .ok_or("native stack bound overflow")?;
    // Outgoing arguments and shadow space already occupy bytes in `frame`.
    // The independently recognized entry stub reserves 72 bytes on Windows
    // or 80 on Linux, then CALL contributes the root return address.
    let runtime = if windows { 72 } else { 80 };
    if peak > PUBLIC_STACK_BUDGET - runtime - RETURN_ADDRESS {
        return Err("aggregate native stack requirement exceeds the public stack budget".into());
    }
    Ok(peak)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        check::native::{CallKind, Module, Signature, WordRefinement},
        council, shaper,
    };

    #[test]
    fn obligations_bind_kind_order_and_operands_even_without_a_result_use() {
        let mut arena = SymArena::default();
        let value = arena.intern(SymExpr::Const(3));
        let other = arena.intern(SymExpr::Const(4));
        let add = arena.semantic_operation(SymExpr::Binary(Arithmetic::Add, value, other));
        let call = arena.semantic_operation(SymExpr::Call(1, vec![value]));
        assert!(arena
            .require_operation(add, "missing arithmetic obligation")
            .is_ok());
        assert!(arena
            .require_operation(call, "missing call obligation")
            .is_ok());
        assert!(arena.require_operation(add, "extra arithmetic").is_err());
        let expected = arena.semantic_operation(SymExpr::Call(1, vec![value]));
        let different = arena.intern(SymExpr::Call(1, vec![other]));
        assert_ne!(expected, different);
        assert!(arena
            .require_operation(different, "wrong call argument")
            .is_err());
        let zero = arena.intern(SymExpr::Const(0));
        let zero_argument = arena.intern(SymExpr::Call(1, vec![zero]));
        arena.semantic_operation(SymExpr::Call(1, vec![value]));
        assert!(arena
            .require_operation(zero_argument, "wrong call argument")
            .is_err());
    }

    #[test]
    fn stack_cells_follow_the_written_width_and_outgoing_clobber() {
        let left = SymVal {
            id: 1,
            kind: SymKind::Word,
        };
        let right = SymVal {
            id: 2,
            kind: SymKind::Word,
        };
        let mut stack = Stack::default();
        stack.store(0, Width::Dword, left);
        stack.store(4, Width::Dword, right);
        stack.store(8, Width::Dword, right);
        stack.store(0, Width::Qword, left);
        assert_eq!(stack.load(0, Width::Qword), Some(left));
        assert_eq!(stack.load(4, Width::Dword), None);
        assert_eq!(stack.load(8, Width::Dword), Some(right));
        stack.store(4, Width::Dword, right);
        assert_eq!(stack.load(0, Width::Qword), None);
        assert_eq!(stack.load(4, Width::Dword), Some(right));
        stack.store(0, Width::Qword, right);
        stack.invalidate(0, 8);
        assert_eq!(stack.load(0, Width::Qword), None);
        assert_eq!(stack.load(8, Width::Dword), Some(right));
        stack.store(8, Width::Qword, right);
        stack.store(16, Width::Dword, left);
        stack.invalidate(0, 12);
        assert_eq!(stack.load(8, Width::Qword), None);
        assert_eq!(stack.load(16, Width::Dword), Some(left));
    }

    #[test]
    fn stack_bound_charges_frames_and_return_addresses_at_each_level() {
        for windows in [false, true] {
            let mut checked = HashMap::new();
            checked.insert(
                10,
                stack_peak(40, [].into_iter(), &checked, windows).unwrap(),
            );
            checked.insert(
                20,
                stack_peak(72, [10].into_iter(), &checked, windows).unwrap(),
            );
            assert_eq!(
                stack_peak(104, [10, 20].into_iter(), &checked, windows).unwrap(),
                232
            );
            assert!(stack_peak(40, [30].into_iter(), &checked, windows).is_err());
            assert!(stack_peak(
                40,
                [40].into_iter(),
                &HashMap::from([(40, PUBLIC_STACK_BUDGET)]),
                windows
            )
            .is_err());
        }
    }

    fn compile_and_admit(
        entry: usize,
        functions: Vec<Function>,
        refinements: Vec<WordRefinement>,
        windows: bool,
    ) -> (
        VerifiedPublicProgram,
        shaper::Functions,
        Vec<u8>,
        Vec<FunctionLayout>,
    ) {
        let bytes = serde_json::to_vec(&(
            entry,
            vec![Module { imports: vec![] }],
            functions,
            refinements,
        ))
        .unwrap();
        let verified = council::public::replay_program(&bytes).unwrap();
        let ir = shaper::Functions::lower_verified(&verified).unwrap();
        let compiled = ir.compile(windows).expect("expected native compilation");
        (verified, ir, compiled.code, compiled.functions)
    }

    #[test]
    fn universal_correspondence_rejects_single_result_preserving_and_abi_mutations() {
        let refinements = vec![WordRefinement {
            id: 1,
            module: 0,
            conditions: vec![(Comparison::LessEqual, 65534)],
        }];
        let functions = vec![
            Function {
                id: 10,
                module: 0,
                exported: false,
                parameters: vec![(11, Signature::RefinedWord(1))],
                result: Signature::Word,
                body: Block {
                    bindings: vec![],
                    exit: Exit::Return(Expr::Binary(
                        Arithmetic::Add,
                        Box::new(Expr::Local(11)),
                        Box::new(Expr::Constant(1)),
                    )),
                },
            },
            Function {
                id: 20,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Word,
                body: Block {
                    bindings: vec![],
                    exit: Exit::Return(Expr::Call(10, CallKind::Local, vec![Expr::Constant(41)])),
                },
            },
        ];
        for windows in [false, true] {
            let (verified, _, code, layouts) = compile_and_admit(
                20,
                serde_json::from_slice(&serde_json::to_vec(&functions).unwrap()).unwrap(),
                serde_json::from_slice(&serde_json::to_vec(&refinements).unwrap()).unwrap(),
                windows,
            );
            assert_eq!(layouts.len(), 2);
            verify_module(&code, windows, &verified, &layouts).unwrap();

            // 1. Single-result-preserving mutation: replace `increment(n)` with
            //    `MOV EAX, 42; RET` so `main()` STILL returns 42, while `increment`
            //    no longer implements `n + 1` across all permitted inputs.
            let mut mutated_code = code[..layouts[1].offset as usize].to_vec();
            mutated_code.extend([0xb8, 42, 0, 0, 0, 0xc3]);
            let mut mutated_layouts = layouts.clone();
            mutated_layouts[1].size = 6;
            mutated_layouts[1].frame_size = 0;
            let err = verify_module(&mutated_code, windows, &verified, &mutated_layouts)
                .expect_err("must reject single-result-preserving constant replacement");
            assert!(err.contains("disagrees"), "unexpected error: {err}");

            // 2. Arithmetic operator mutation (ADD 0x01 0xC8 -> SUB 0x29 0xC8).
            let mut op_mut = code.clone();
            let pos = op_mut
                .windows(2)
                .position(|w| w == [0x01, 0xc8])
                .expect("ADD instruction");
            op_mut[pos] = 0x29;
            assert!(verify_module(&op_mut, windows, &verified, &layouts).is_err());

            // 3. Immediate operand mutation (1 -> 2 in `increment`).
            let mut imm_mut = code.clone();
            let inc_start = layouts[1].offset as usize;
            let imm_pos = imm_mut[inc_start..]
                .windows(5)
                .position(|w| w == [0xb8, 1, 0, 0, 0])
                .expect("MOV EAX, 1");
            imm_mut[inc_start + imm_pos + 1] = 2;
            assert!(verify_module(&imm_mut, windows, &verified, &layouts).is_err());

            // 4. Cross-ABI check: Windows code must fail Linux ABI check and vice versa.
            assert!(verify_module(&code, !windows, &verified, &layouts).is_err());

            // 5. Trailing dead instruction / unmapped byte must fail.
            let mut trailing = code.clone();
            trailing.push(0xc3);
            assert!(verify_module(&trailing, windows, &verified, &layouts).is_err());

            // 6. Corrupted CALL target (self-recursion in main) must fail.
            let mut call_mut = code.clone();
            let call_pos = call_mut[..layouts[0].size as usize]
                .iter()
                .position(|&b| b == 0xe8)
                .expect("CALL rel32 in main");
            let self_rel = -((call_pos as i32) + 5);
            call_mut[call_pos + 1..call_pos + 5].copy_from_slice(&self_rel.to_le_bytes());
            assert!(verify_module(&call_mut, windows, &verified, &layouts).is_err());
        }
    }

    #[test]
    fn validates_multi_function_branches_and_seven_arg_stack_abi_on_both_targets() {
        let make_program = || {
            let refinements = vec![
                WordRefinement {
                    id: 1,
                    module: 0,
                    conditions: vec![(Comparison::LessEqual, 1000)],
                },
                WordRefinement {
                    id: 2,
                    module: 0,
                    conditions: vec![(Comparison::LessEqual, 65534)],
                },
            ];
            let sum7_expr = (31usize..=37)
                .map(Expr::Local)
                .reduce(|acc, e| Expr::Binary(Arithmetic::Add, Box::new(acc), Box::new(e)))
                .unwrap();
            let functions = vec![
                // increment(n: SafeInput) -> u16 { return n + 1 }
                Function {
                    id: 10,
                    module: 0,
                    exported: false,
                    parameters: vec![(11, Signature::RefinedWord(2))],
                    result: Signature::Word,
                    body: Block {
                        bindings: vec![],
                        exit: Exit::Return(Expr::Binary(
                            Arithmetic::Add,
                            Box::new(Expr::Local(11)),
                            Box::new(Expr::Constant(1)),
                        )),
                    },
                },
                // classify(n: u16, flag: bool) -> SafeInput
                Function {
                    id: 20,
                    module: 0,
                    exported: false,
                    parameters: vec![(21, Signature::Word), (22, Signature::Bool)],
                    result: Signature::RefinedWord(2),
                    body: Block {
                        bindings: vec![],
                        exit: Exit::When {
                            condition: Expr::Local(22),
                            yes: Box::new(Block {
                                bindings: vec![],
                                exit: Exit::If {
                                    local: 21,
                                    comparison: Comparison::GreaterEqual,
                                    bound: 100,
                                    yes: Box::new(Block {
                                        bindings: vec![],
                                        exit: Exit::Return(Expr::Binary(
                                            Arithmetic::Subtract,
                                            Box::new(Expr::Local(21)),
                                            Box::new(Expr::Constant(100)),
                                        )),
                                    }),
                                    no: Box::new(Block {
                                        bindings: vec![],
                                        exit: Exit::Return(Expr::Binary(
                                            Arithmetic::Add,
                                            Box::new(Expr::Local(21)),
                                            Box::new(Expr::Constant(1)),
                                        )),
                                    }),
                                },
                            }),
                            no: Box::new(Block {
                                bindings: vec![],
                                exit: Exit::Return(Expr::Binary(
                                    Arithmetic::Divide,
                                    Box::new(Expr::Local(21)),
                                    Box::new(Expr::Constant(2)),
                                )),
                            }),
                        },
                    },
                },
                // sum7(a..g: Small) -> u16
                Function {
                    id: 30,
                    module: 0,
                    exported: false,
                    parameters: (31..=37)
                        .map(|id| (id, Signature::RefinedWord(1)))
                        .collect(),
                    result: Signature::Word,
                    body: Block {
                        bindings: vec![],
                        exit: Exit::Return(sum7_expr),
                    },
                },
                // main() -> u16
                Function {
                    id: 40,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Word,
                    body: Block {
                        bindings: vec![
                            (
                                41,
                                Expr::Call(
                                    30,
                                    CallKind::Local,
                                    (1..=7).map(Expr::Constant).collect(),
                                ),
                            ),
                            (
                                42,
                                Expr::Call(
                                    20,
                                    CallKind::Local,
                                    vec![Expr::Local(41), Expr::Bool(true)],
                                ),
                            ),
                        ],
                        exit: Exit::Return(Expr::Call(10, CallKind::Local, vec![Expr::Local(42)])),
                    },
                },
            ];
            (40usize, functions, refinements)
        };

        // Validate both Windows x64 PE and Linux x86-64 ELF.
        for windows in [false, true] {
            let (entry, functions, refinements) = make_program();
            let (verified, ir, code, layouts) =
                compile_and_admit(entry, functions, refinements, windows);
            assert_eq!(layouts.len(), 4);
            verify_module(&code, windows, &verified, &layouts).unwrap();
            assert_eq!(ir.closed_result().unwrap(), 30);

            // Mutate comparison opcode in `classify` (`>=` 0x93 -> `>` 0x97):
            // `main` calls `classify(28, true)` where 28 >= 100 and 28 > 100 are both false,
            // so `main()` would still return 30 — universal validation MUST reject it!
            let mut cmp_mut = code.clone();
            let pos = cmp_mut
                .windows(4)
                .position(|w| w == [0x39, 0xc8, 0x0f, 0x93])
                .expect("CMP+SETGE");
            cmp_mut[pos + 3] = 0x97;
            assert!(verify_module(&cmp_mut, windows, &verified, &layouts).is_err());
        }

        // Native execution differential test on the current host x86-64 ABI:
        // Exhaustively test `increment` across all 65,535 permitted u16 inputs,
        // `classify` across boundary inputs x both bools, and `sum7` with 7 runtime args!
        #[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
        {
            let (entry, functions, refinements) = make_program();
            let (verified, ir, code, layouts) =
                compile_and_admit(entry, functions, refinements, cfg!(windows));
            verify_module(&code, cfg!(windows), &verified, &layouts).unwrap();
            let exec = map_executable(&code);
            let func_offset = |idx: usize| -> usize { layouts[idx].offset as usize };
            let inc_id = layouts[1].id;
            let cls_id = layouts[2].id;
            let sum7_id = layouts[3].id;

            let inc_fn: extern "C" fn(u32) -> u32 =
                unsafe { std::mem::transmute(exec.ptr.add(func_offset(1))) };
            for n in 0u32..=65534 {
                assert_eq!(inc_fn(n), n + 1);
            }
            for &n in &[0u32, 1, 41, 32767, 65534] {
                assert_eq!(
                    u64::from(inc_fn(n)),
                    ir.eval(inc_id, &[u64::from(n)]).unwrap()
                );
            }

            let cls_fn: extern "C" fn(u32, u32) -> u32 =
                unsafe { std::mem::transmute(exec.ptr.add(func_offset(2))) };
            for &n in &[0u32, 1, 28, 99, 100, 101, 500, 65534, 65535] {
                for flag in [0u32, 1u32] {
                    assert_eq!(
                        u64::from(cls_fn(n, flag)),
                        ir.eval(cls_id, &[u64::from(n), u64::from(flag)]).unwrap()
                    );
                }
            }

            let sum7_fn: extern "C" fn(u32, u32, u32, u32, u32, u32, u32) -> u32 =
                unsafe { std::mem::transmute(exec.ptr.add(func_offset(3))) };
            for args in [
                [0u32, 0, 0, 0, 0, 0, 0],
                [1, 2, 3, 4, 5, 6, 7],
                [100, 200, 300, 400, 500, 600, 700],
                [1000, 999, 500, 250, 125, 62, 31],
            ] {
                let got = sum7_fn(
                    args[0], args[1], args[2], args[3], args[4], args[5], args[6],
                );
                let expected = ir.eval(sum7_id, &args.map(u64::from)).unwrap();
                assert_eq!(u64::from(got), expected);
            }
            drop(exec);
        }
    }

    #[test]
    fn verify_module_rejects_mr023_mr024_mr025_on_both_abis() {
        for windows in [false, true] {
            // MR-023: discarded division-by-zero in `increment(n)` while preserving `n + 1`.
            let (verified, _, code, layouts) = compile_and_admit(
                20,
                vec![
                    Function {
                        id: 10,
                        module: 0,
                        exported: false,
                        parameters: vec![(11, Signature::RefinedWord(1))],
                        result: Signature::Word,
                        body: Block {
                            bindings: vec![],
                            exit: Exit::Return(Expr::Binary(
                                Arithmetic::Add,
                                Box::new(Expr::Local(11)),
                                Box::new(Expr::Constant(1)),
                            )),
                        },
                    },
                    Function {
                        id: 20,
                        module: 0,
                        exported: false,
                        parameters: vec![],
                        result: Signature::Word,
                        body: Block {
                            bindings: vec![],
                            exit: Exit::Return(Expr::Call(
                                10,
                                CallKind::Local,
                                vec![Expr::Constant(41)],
                            )),
                        },
                    },
                ],
                vec![WordRefinement {
                    id: 1,
                    module: 0,
                    conditions: vec![(Comparison::LessEqual, 65534)],
                }],
                windows,
            );
            verify_module(&code, windows, &verified, &layouts).unwrap();
            let tail: &[u8] = &[
                0x8b, 0x44, 0x24, 0x08, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x18, 0xc3,
            ];
            let inc_start = layouts[1].offset as usize;
            let mut inc = code[inc_start..].to_vec();
            assert!(inc.ends_with(tail));
            let split = inc.len() - tail.len();
            inc.splice(
                split..split,
                [
                    0xb8, 0, 0, 0, 0, // MOV EAX, 0
                    0x89, 0x44, 0x24, 0x10, // MOV [RSP+16], EAX
                    0xb8, 1, 0, 0, 0, // MOV EAX, 1
                    0x8b, 0x4c, 0x24, 0x10, // MOV ECX, [RSP+16]
                    0x31, 0xd2, 0xf7, 0xf1, // XOR EDX, EDX; DIV ECX (1 / 0)
                ],
            );
            let mut mutated = code[..inc_start].to_vec();
            mutated.extend_from_slice(&inc);
            let mut mutated_layouts = layouts.clone();
            mutated_layouts[1].size = inc.len() as u32;
            let err = verify_module(&mutated, windows, &verified, &mutated_layouts).unwrap_err();
            assert!(
                err.contains("machine arithmetic lacks a matching verified semantic obligation"),
                "windows={windows}: {err}"
            );

            // MR-024: discarded `invert(2)` mutated to `invert(0)` (NonZero violation)
            // while `main()` still returns 7.
            let (verified_nz, _, code_nz, layouts_nz) = compile_and_admit(
                20,
                vec![
                    Function {
                        id: 10,
                        module: 0,
                        exported: false,
                        parameters: vec![(11, Signature::RefinedWord(1))],
                        result: Signature::Word,
                        body: Block {
                            bindings: vec![],
                            exit: Exit::Return(Expr::Binary(
                                Arithmetic::Divide,
                                Box::new(Expr::Constant(100)),
                                Box::new(Expr::Local(11)),
                            )),
                        },
                    },
                    Function {
                        id: 20,
                        module: 0,
                        exported: false,
                        parameters: vec![],
                        result: Signature::Word,
                        body: Block {
                            bindings: vec![(
                                21,
                                Expr::Call(10, CallKind::Local, vec![Expr::Constant(2)]),
                            )],
                            exit: Exit::Return(Expr::Constant(7)),
                        },
                    },
                ],
                vec![WordRefinement {
                    id: 1,
                    module: 0,
                    conditions: vec![(Comparison::GreaterEqual, 1)],
                }],
                windows,
            );
            verify_module(&code_nz, windows, &verified_nz, &layouts_nz).unwrap();
            let mut bad_call = code_nz.clone();
            let pos = bad_call[..layouts_nz[0].size as usize]
                .windows(5)
                .position(|w| w == [0xb8, 2, 0, 0, 0])
                .expect("MOV EAX, 2");
            bad_call[pos + 1] = 0;
            let err = verify_module(&bad_call, windows, &verified_nz, &layouts_nz).unwrap_err();
            assert!(
                err.contains("CALL operands lack a matching verified semantic precondition"),
                "windows={windows}: {err}"
            );

            // MR-025: 64-bit store at [RSP+local0] clobbering 32-bit local at [RSP+local0+4].
            let (verified_stk, _, code_stk, layouts_stk) = compile_and_admit(
                20,
                vec![
                    Function {
                        id: 10,
                        module: 0,
                        exported: false,
                        parameters: vec![(11, Signature::Word)],
                        result: Signature::Word,
                        body: Block {
                            bindings: vec![],
                            exit: Exit::Return(Expr::Local(11)),
                        },
                    },
                    Function {
                        id: 20,
                        module: 0,
                        exported: false,
                        parameters: vec![],
                        result: Signature::Word,
                        body: Block {
                            bindings: vec![(21, Expr::Constant(10)), (22, Expr::Constant(20))],
                            exit: Exit::Return(Expr::Call(
                                10,
                                CallKind::Local,
                                vec![Expr::Local(22)],
                            )),
                        },
                    },
                ],
                vec![],
                windows,
            );
            verify_module(&code_stk, windows, &verified_stk, &layouts_stk).unwrap();
            let local0: u8 = if windows { 32 } else { 0 };
            let local1: u8 = local0 + 4;
            let main_len = layouts_stk[0].size as usize;
            let mut main_code = code_stk[..main_len].to_vec();
            let pos = main_code
                .windows(4)
                .position(|w| w == [0x89, 0x44, 0x24, local1])
                .expect("store local b");
            main_code.splice(pos + 4..pos + 4, [0x48, 0x89, 0x44, 0x24, local0]);
            let mut mutated_stk = main_code.clone();
            mutated_stk.extend_from_slice(&code_stk[main_len..]);
            let mut mutated_stk_layouts = layouts_stk.clone();
            mutated_stk_layouts[0].size = main_code.len() as u32;
            mutated_stk_layouts[1].offset = main_code.len() as u32;
            let err = verify_module(&mutated_stk, windows, &verified_stk, &mutated_stk_layouts)
                .unwrap_err();
            assert!(
                err.contains("load from uninitialized or incompatible stack slot"),
                "windows={windows}: {err}"
            );
        }
    }

    #[cfg(all(target_arch = "x86_64", windows))]
    extern "system" {
        fn VirtualAlloc(addr: *const u8, size: usize, kind: u32, protect: u32) -> *mut u8;
        fn VirtualProtect(addr: *mut u8, size: usize, protect: u32, old: *mut u32) -> i32;
        fn VirtualFree(addr: *mut u8, size: usize, kind: u32) -> i32;
    }
    #[cfg(all(target_arch = "x86_64", windows))]
    struct ExecMap {
        ptr: *mut u8,
    }
    #[cfg(all(target_arch = "x86_64", windows))]
    impl Drop for ExecMap {
        fn drop(&mut self) {
            unsafe {
                VirtualFree(self.ptr, 0, 0x8000);
            }
        }
    }
    #[cfg(all(target_arch = "x86_64", windows))]
    fn map_executable(code: &[u8]) -> ExecMap {
        let ptr = unsafe { VirtualAlloc(std::ptr::null(), code.len(), 0x3000, 0x04) };
        assert!(!ptr.is_null());
        unsafe {
            std::ptr::copy_nonoverlapping(code.as_ptr(), ptr, code.len());
            let mut old = 0u32;
            assert_ne!(VirtualProtect(ptr, code.len(), 0x20, &mut old), 0);
        }
        ExecMap { ptr }
    }

    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    struct ExecMap {
        ptr: *mut u8,
        len: usize,
    }
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    impl Drop for ExecMap {
        fn drop(&mut self) {
            unsafe {
                libc::munmap(self.ptr.cast(), self.len);
            }
        }
    }
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    fn map_executable(code: &[u8]) -> ExecMap {
        let len = code.len().next_multiple_of(4096);
        let ptr = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        assert_ne!(ptr, libc::MAP_FAILED);
        unsafe {
            std::ptr::copy_nonoverlapping(code.as_ptr(), ptr.cast::<u8>(), code.len());
            assert_eq!(
                libc::mprotect(ptr, len, libc::PROT_READ | libc::PROT_EXEC),
                0
            );
        }
        ExecMap {
            ptr: ptr.cast(),
            len,
        }
    }
}
