//! Independent x86-64 decoding and universal symbolic translation validation
//! for multi-function public native modules on Windows x64 and Linux x86-64.
//!
//! Council decodes the actual `.maiword` bytes, checks ABI frame alignment,
//! compact 1/2/4/8-byte stack bounds and signed/unsigned extension soundness,
//! 64-bit intermediate arithmetic and Euclidean division/remainder obligations,
//! register preservation, acyclic CALL targets, and instruction reachability,
//! then symbolically executes every control-flow path of each native function
//! to prove exact correspondence with the verified semantic function across
//! all permitted inputs.
use crate::{
    check::native::{
        Arithmetic, Block, Bounds, Comparison, Exit, Expr, Function, IntRep, NumFamily, Scalar,
    },
    council::{interval::Range, public::VerifiedPublicProgram},
    shaper::{FunctionLayout, MAX_CODE_SIZE},
};
use std::collections::{HashMap, HashSet, VecDeque};

const MAX_VERIFY_STEPS: usize = 16_384;
const GUARD_PAGE: u32 = 4096;
const RETURN_ADDRESS: u32 = 8;
const PUBLIC_STACK_BUDGET: u32 = 64 * GUARD_PAGE + 96 + RETURN_ADDRESS;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum AbiReg {
    Rax,
    Rcx,
    Rdx,
    Rsi,
    Rdi,
    R8,
    R9,
}

fn abi_param_regs(windows: bool) -> &'static [AbiReg] {
    if windows {
        &[AbiReg::Rcx, AbiReg::Rdx, AbiReg::R8, AbiReg::R9]
    } else {
        &[
            AbiReg::Rdi,
            AbiReg::Rsi,
            AbiReg::Rdx,
            AbiReg::Rcx,
            AbiReg::R8,
            AbiReg::R9,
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
enum Width {
    Byte = 1,
    Word = 2,
    Dword = 4,
    Qword = 8,
}

impl Width {
    fn from_rep(rep: IntRep) -> Self {
        match rep {
            IntRep::U8 | IntRep::I8 => Self::Byte,
            IntRep::U16 | IntRep::I16 => Self::Word,
            IntRep::U32 | IntRep::I32 => Self::Dword,
            IntRep::U64 | IntRep::I64 => Self::Qword,
        }
    }

    fn bytes(self) -> u32 {
        self as u32
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Inst {
    SubRsp(u32),
    ProbeFrame,
    AddRsp(u32),
    MovImm32(u32),
    MovImm64(u64),
    LoadRep(AbiReg, IntRep, u32),
    StoreRep(AbiReg, Width, u32),
    Add64,
    Sub64,
    Mul64,
    Neg64,
    UDiv64(bool),
    SEuclidDiv64(bool),
    Compare64(Comparison, bool),
    TestJz(usize),
    Repeat,
    Backedge(usize),
    Jmp(usize),
    Call(u32),
    Ret,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RegEncoding {
    /// 16/32/64-bit GP register (or 32/64-bit destination of MOVZX/MOVSX/MOVSXD).
    Wide { rex_r: bool },
    /// 8-bit GP register with a REX prefix (AL, CL, DL, SIL, DIL, R8B, R9B).
    ByteWithRex { rex_r: bool },
    /// 8-bit GP register without a REX prefix: ONLY AL(0), CL(1), DL(2) are
    /// low-byte ABI registers; reg_bits 4..=7 encode legacy high-byte registers
    /// (AH, CH, DH, BH) and MUST be rejected.
    ByteNoRex,
}

fn decode_reg(encoding: RegEncoding, reg_bits: u8, windows: bool) -> Result<AbiReg, String> {
    let reg = match encoding {
        RegEncoding::ByteNoRex => match reg_bits {
            0 => AbiReg::Rax,
            1 => AbiReg::Rcx,
            2 => AbiReg::Rdx,
            4..=7 => return Err("unsupported legacy high-byte register encoding".into()),
            _ => return Err("unsupported or callee-saved register in public function".into()),
        },
        RegEncoding::Wide { rex_r } | RegEncoding::ByteWithRex { rex_r } => {
            match (rex_r, reg_bits) {
                (false, 0) => AbiReg::Rax,
                (false, 1) => AbiReg::Rcx,
                (false, 2) => AbiReg::Rdx,
                (false, 6) => AbiReg::Rsi,
                (false, 7) => AbiReg::Rdi,
                (true, 0) => AbiReg::R8,
                (true, 1) => AbiReg::R9,
                _ => return Err("unsupported or callee-saved register in public function".into()),
            }
        }
    };
    if windows && matches!(reg, AbiReg::Rdi | AbiReg::Rsi) {
        return Err("callee-saved register modified on Windows x64".into());
    }
    Ok(reg)
}

fn decode_rsp_mem(
    bytes: &[u8],
    encoding: RegEncoding,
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
    let reg = decode_reg(encoding, reg_bits, windows)?;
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

const SIGNED_EUCLID_DIV: &[u8] = &[
    0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x85, 0xd2, 0x79, 0x0d, 0x48, 0x85, 0xc9, 0x78, 0x05, 0x48,
    0xff, 0xc8, 0xeb, 0x03, 0x48, 0xff, 0xc0,
];
const SIGNED_EUCLID_REM: &[u8] = &[
    0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x85, 0xd2, 0x79, 0x0d, 0x48, 0x85, 0xc9, 0x78, 0x05, 0x48,
    0x01, 0xca, 0xeb, 0x03, 0x48, 0x29, 0xca, 0x48, 0x89, 0xd0,
];

fn decode_inst(
    func_bytes: &[u8],
    pc: usize,
    func_base: u32,
    module_len: usize,
    windows: bool,
) -> Result<(Inst, usize), String> {
    let b = &func_bytes[pc..];
    if b.starts_with(SIGNED_EUCLID_DIV) {
        return Ok((Inst::SEuclidDiv64(false), SIGNED_EUCLID_DIV.len()));
    }
    if b.starts_with(SIGNED_EUCLID_REM) {
        return Ok((Inst::SEuclidDiv64(true), SIGNED_EUCLID_REM.len()));
    }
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
            Ok((Inst::MovImm32(u32::from_le_bytes([*d0, *d1, *d2, *d3])), 5))
        }
        [0x48, 0xb8, d0, d1, d2, d3, d4, d5, d6, d7, ..] => Ok((
            Inst::MovImm64(u64::from_le_bytes([*d0, *d1, *d2, *d3, *d4, *d5, *d6, *d7])),
            10,
        )),
        // 64-bit ALU & NEG
        [0x48, 0x01, 0xc8, ..] => Ok((Inst::Add64, 3)),
        [0x48, 0x29, 0xc8, ..] => Ok((Inst::Sub64, 3)),
        [0x48, 0x0f, 0xaf, 0xc1, ..] => Ok((Inst::Mul64, 4)),
        [0x48, 0xf7, 0xd8, ..] => Ok((Inst::Neg64, 3)),
        [0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x48, 0x89, 0xd0, ..] => Ok((Inst::UDiv64(true), 8)),
        [0x31, 0xd2, 0x48, 0xf7, 0xf1, ..] => Ok((Inst::UDiv64(false), 5)),
        // 64-bit CMP RAX, RCX; SETcc AL; MOVZX EAX, AL
        [0x48, 0x39, 0xc8, 0x0f, c, 0xc0, 0x0f, 0xb6, 0xc0, ..] => {
            let (cmp, signed) = match *c {
                0x92 => (Comparison::Less, false),
                0x93 => (Comparison::GreaterEqual, false),
                0x94 => (Comparison::Equal, false),
                0x95 => (Comparison::Unequal, false),
                0x96 => (Comparison::LessEqual, false),
                0x97 => (Comparison::Greater, false),
                0x9c => (Comparison::Less, true),
                0x9d => (Comparison::GreaterEqual, true),
                0x9e => (Comparison::LessEqual, true),
                0x9f => (Comparison::Greater, true),
                _ => return Err("unsupported comparison condition code".into()),
            };
            Ok((Inst::Compare64(cmp, signed), 9))
        }
        // Compact zero/sign-extending loads:
        // U8 / U16 without REX
        [0x0f, op @ (0xb6 | 0xb7), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, RegEncoding::Wide { rex_r: false }, windows)?;
            let rep = if *op == 0xb6 { IntRep::U8 } else { IntRep::U16 };
            Ok((Inst::LoadRep(reg, rep, disp), 2 + n))
        }
        // U8 / U16 with REX.R (0x44)
        [0x44, 0x0f, op @ (0xb6 | 0xb7), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, RegEncoding::Wide { rex_r: true }, windows)?;
            let rep = if *op == 0xb6 { IntRep::U8 } else { IntRep::U16 };
            Ok((Inst::LoadRep(reg, rep, disp), 3 + n))
        }
        // I8 / I16 with REX.W (0x48) or REX.W|R (0x4c)
        [rex @ (0x48 | 0x4c), 0x0f, op @ (0xbe | 0xbf), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(
                rest,
                RegEncoding::Wide {
                    rex_r: *rex == 0x4c,
                },
                windows,
            )?;
            let rep = if *op == 0xbe { IntRep::I8 } else { IntRep::I16 };
            Ok((Inst::LoadRep(reg, rep, disp), 3 + n))
        }
        // I32 (MOVSXD) with REX.W (0x48) or REX.W|R (0x4c)
        [rex @ (0x48 | 0x4c), 0x63, rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(
                rest,
                RegEncoding::Wide {
                    rex_r: *rex == 0x4c,
                },
                windows,
            )?;
            Ok((Inst::LoadRep(reg, IntRep::I32, disp), 2 + n))
        }
        // 64-bit Load/Store with REX.W (0x48) or REX.W|R (0x4c)
        [rex @ (0x48 | 0x4c), op @ (0x89 | 0x8b), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(
                rest,
                RegEncoding::Wide {
                    rex_r: *rex == 0x4c,
                },
                windows,
            )?;
            let inst = if *op == 0x8b {
                Inst::LoadRep(reg, IntRep::U64, disp)
            } else {
                Inst::StoreRep(reg, Width::Qword, disp)
            };
            Ok((inst, 2 + n))
        }
        // 16-bit Store (66 [44] 89)
        [0x66, 0x44, 0x89, rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, RegEncoding::Wide { rex_r: true }, windows)?;
            Ok((Inst::StoreRep(reg, Width::Word, disp), 3 + n))
        }
        [0x66, 0x89, rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, RegEncoding::Wide { rex_r: false }, windows)?;
            Ok((Inst::StoreRep(reg, Width::Word, disp), 2 + n))
        }
        // 8-bit Store ([40|44] 88 with REX vs 88 without REX)
        [rex @ (0x40 | 0x44), 0x88, rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(
                rest,
                RegEncoding::ByteWithRex {
                    rex_r: *rex == 0x44,
                },
                windows,
            )?;
            Ok((Inst::StoreRep(reg, Width::Byte, disp), 2 + n))
        }
        [0x88, rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, RegEncoding::ByteNoRex, windows)?;
            Ok((Inst::StoreRep(reg, Width::Byte, disp), 1 + n))
        }
        // 32-bit Load (U32) / Store (Dword)
        [0x44, op @ (0x89 | 0x8b), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, RegEncoding::Wide { rex_r: true }, windows)?;
            let inst = if *op == 0x8b {
                Inst::LoadRep(reg, IntRep::U32, disp)
            } else {
                Inst::StoreRep(reg, Width::Dword, disp)
            };
            Ok((inst, 2 + n))
        }
        [op @ (0x89 | 0x8b), rest @ ..] => {
            let (reg, disp, n) = decode_rsp_mem(rest, RegEncoding::Wide { rex_r: false }, windows)?;
            let inst = if *op == 0x8b {
                Inst::LoadRep(reg, IntRep::U32, disp)
            } else {
                Inst::StoreRep(reg, Width::Dword, disp)
            };
            Ok((inst, 1 + n))
        }
        // Control flow
        [0x85, 0xc0, 0x0f, 0x84, d0, d1, d2, d3, ..] => {
            let offset = u32::from_le_bytes([*d0, *d1, *d2, *d3]) as usize;
            let target = (pc + 8)
                .checked_add(offset)
                .filter(|t| *t < func_bytes.len())
                .ok_or("conditional branch outside function")?;
            Ok((Inst::TestJz(target), 8))
        }
        [0xe9, 0xfb, 0xff, 0xff, 0xff, ..] => Ok((Inst::Repeat, 5)),
        [0xe9, d0, d1, d2, d3, ..] => {
            let offset = i32::from_le_bytes([*d0, *d1, *d2, *d3]) as isize;
            let target = (pc + 5)
                .checked_add_signed(offset)
                .filter(|t| *t < func_bytes.len())
                .ok_or("unconditional jump outside function")?;
            Ok((
                if target < pc {
                    Inst::Backedge(target)
                } else {
                    Inst::Jmp(target)
                },
                5,
            ))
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
    Header(usize),
    Param(usize),
    Const(i128),
    Negate(usize),
    Binary(Arithmetic, usize, usize),
    Compare(Comparison, usize, usize),
    Call(usize, Vec<usize>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SymVal {
    Int(usize),
    Bool(usize),
    Unit,
    /// Unresolved 64-bit immediate with bit 63 set (`bits > i64::MAX as u64`).
    /// Its mathematical value is resolved deterministically by a
    /// representation-bearing machine consumer or exact head obligation.
    RawImm64(u64),
}

impl SymVal {
    fn id(self) -> Option<usize> {
        match self {
            Self::Int(id) | Self::Bool(id) => Some(id),
            Self::RawImm64(_) | Self::Unit => None,
        }
    }

    fn matches_scalar(self, s: Scalar, path_bounds: &HashMap<usize, Bounds>) -> bool {
        match (self, s) {
            (Self::Int(_), Scalar::Num(_)) => true,
            (Self::Bool(_), Scalar::Bool) => true,
            (Self::Unit, Scalar::Unit) => true,
            (Self::Int(id), Scalar::Bool) => {
                path_bounds.get(&id).is_some_and(|b| b.lo >= 0 && b.hi <= 1)
            }
            _ => false,
        }
    }

    fn is_bool(self, path_bounds: &HashMap<usize, Bounds>) -> bool {
        self.matches_scalar(Scalar::Bool, path_bounds)
    }
}

#[derive(Default)]
struct SymArena {
    exprs: Vec<SymExpr>,
    index: HashMap<SymExpr, usize>,
    obligations: VecDeque<(usize, Option<Bounds>)>,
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

    fn require_operation(&mut self, id: usize, diagnostic: &'static str) -> Result<Bounds, String> {
        self.take_operation(id, diagnostic)?
            .ok_or_else(|| diagnostic.into())
    }

    fn take_operation(
        &mut self,
        id: usize,
        diagnostic: &'static str,
    ) -> Result<Option<Bounds>, String> {
        match self.obligations.pop_front() {
            Some((expected_id, bounds)) if expected_id == id => Ok(bounds),
            _ => Err(diagnostic.into()),
        }
    }

    fn semantic_operation(&mut self, expr: SymExpr, bounds: Bounds) -> usize {
        let id = self.intern(expr);
        self.obligations.push_back((id, Some(bounds)));
        id
    }

    fn eval_semantic(
        &mut self,
        expr: &Expr,
        env: &HashMap<usize, SymVal>,
        path_bounds: &mut HashMap<usize, Bounds>,
        table: &HashMap<usize, &Function>,
        return_bounds: &HashMap<usize, Bounds>,
    ) -> Result<SymVal, String> {
        Ok(match expr {
            Expr::Unit => SymVal::Unit,
            Expr::Constant(n) => {
                let id = self.intern(SymExpr::Const(*n));
                path_bounds.insert(id, Bounds::singleton(*n));
                SymVal::Int(id)
            }
            Expr::Bool(b) => {
                let id = self.intern(SymExpr::Const(i128::from(*b)));
                SymVal::Bool(id)
            }
            Expr::Local(id) => *env.get(id).ok_or("unbound semantic local")?,
            Expr::Negate(inner) => {
                let a = self.eval_semantic(inner, env, path_bounds, table, return_bounds)?;
                let SymVal::Int(aid) = a else {
                    return Err("negation requires integer".into());
                };
                let ab = *path_bounds
                    .get(&aid)
                    .ok_or("missing negation operand bounds")?;
                let rb = Range::from_bounds(ab)
                    .negate()
                    .ok_or("negation exceeds 64-bit bounds")?
                    .bounds();
                let id = self.semantic_operation(SymExpr::Negate(aid), rb);
                path_bounds.insert(id, rb);
                SymVal::Int(id)
            }
            Expr::Binary(op, a, b) => {
                let a = self.eval_semantic(a, env, path_bounds, table, return_bounds)?;
                let b = self.eval_semantic(b, env, path_bounds, table, return_bounds)?;
                let (SymVal::Int(aid), SymVal::Int(bid)) = (a, b) else {
                    return Err("arithmetic requires number".into());
                };
                let ab = *path_bounds
                    .get(&aid)
                    .ok_or("missing left arithmetic operand bounds")?;
                let bb = *path_bounds
                    .get(&bid)
                    .ok_or("missing right arithmetic operand bounds")?;
                // Public semantic replay has already checked the numerical family.
                // Native correspondence needs the mathematical result even when
                // two nonnegative integer operands produce a negative value.
                let rb = Range::from_bounds(ab)
                    .arithmetic(*op, Range::from_bounds(bb), NumFamily::Integer)
                    .ok_or("semantic arithmetic exceeds 64-bit bounds")?
                    .bounds();
                let id = self.semantic_operation(SymExpr::Binary(*op, aid, bid), rb);
                path_bounds.insert(id, rb);
                SymVal::Int(id)
            }
            Expr::Compare(op, a, b) => {
                let a = self.eval_semantic(a, env, path_bounds, table, return_bounds)?;
                let b = self.eval_semantic(b, env, path_bounds, table, return_bounds)?;
                let (Some(aid), Some(bid)) = (a.id(), b.id()) else {
                    return Err("invalid comparison operand".into());
                };
                if let (SymVal::Int(aid), SymVal::Int(bid)) = (a, b) {
                    let ab = *path_bounds
                        .get(&aid)
                        .ok_or("missing left comparison operand bounds")?;
                    let bb = *path_bounds
                        .get(&bid)
                        .ok_or("missing right comparison operand bounds")?;
                    crate::check::native::compare_strategy(ab, bb).ok_or(
                        "comparison operands exceed common 64-bit signed or unsigned range",
                    )?;
                }
                let id = self.semantic_operation(
                    SymExpr::Compare(*op, aid, bid),
                    Bounds::new(0, 1).unwrap(),
                );
                SymVal::Bool(id)
            }
            Expr::Call(id, _, args) => {
                let callee = table.get(id).ok_or("unknown semantic callee")?;
                let mut sym_args = Vec::with_capacity(args.len());
                for (arg, (_, sig)) in args.iter().zip(&callee.parameters) {
                    let av = self.eval_semantic(arg, env, path_bounds, table, return_bounds)?;
                    if *sig == crate::check::native::Signature::Unit {
                        if av != SymVal::Unit {
                            return Err("semantic call requires a unit argument".into());
                        }
                    } else {
                        sym_args.push(av.id().ok_or("unresolved semantic call argument")?);
                    }
                }
                match callee.result.family() {
                    Some(_) => {
                        let rb = *return_bounds
                            .get(id)
                            .ok_or("missing verified callee return bounds")?;
                        let cid = self.semantic_operation(SymExpr::Call(*id, sym_args), rb);
                        path_bounds.insert(cid, rb);
                        SymVal::Int(cid)
                    }
                    None if callee.result == crate::check::native::Signature::Unit => {
                        let cid = self.intern(SymExpr::Call(*id, sym_args));
                        self.obligations.push_back((cid, None));
                        SymVal::Unit
                    }
                    None => {
                        let cid = self.semantic_operation(
                            SymExpr::Call(*id, sym_args),
                            Bounds::new(0, 1).unwrap(),
                        );
                        SymVal::Bool(cid)
                    }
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

#[derive(Clone, Default)]
struct Stack(HashMap<u32, (Width, SymVal)>);

impl Stack {
    fn invalidate(&mut self, start: u32, end: u32) {
        self.0
            .retain(|&offset, (width, _)| offset >= end || offset + width.bytes() <= start);
    }

    fn store(&mut self, offset: u32, width: Width, value: SymVal) {
        self.invalidate(offset, offset + width.bytes());
        self.0.insert(offset, (width, value));
    }

    fn load(&self, offset: u32, width: Width) -> Option<SymVal> {
        self.0
            .get(&offset)
            .and_then(|&(stored, value)| (stored == width).then_some(value))
    }
}

enum StepEvent {
    Backedge(usize),
    Repeat,
    Return(SymVal),
    Jump(usize),
    Branch {
        cond: SymVal,
        yes_pc: usize,
        no_pc: usize,
    },
}

struct Incoming {
    pc: usize,
    state: MachState,
    env: HashMap<usize, SymVal>,
    bounds: HashMap<usize, Bounds>,
}

struct FunctionVerifier<'a> {
    func: &'a Function,
    layout: &'a FunctionLayout,
    layout_map: &'a HashMap<usize, &'a FunctionLayout>,
    frame_size: u32,
    windows: bool,
    steps: Vec<Option<(Inst, usize)>>,
    visited: Vec<bool>,
    func_table: &'a HashMap<usize, &'a Function>,
    offset_to_func: &'a HashMap<u32, &'a Function>,
    bounds: &'a HashMap<usize, (usize, usize)>,
    return_bounds: &'a HashMap<usize, Bounds>,
    arena: SymArena,
    joined_bounds: &'a HashMap<usize, Bounds>,
    loop_exits: &'a HashMap<usize, Bounds>,
    stores: Vec<(u32, Width)>,
    budget: usize,
    continuations: HashMap<*const Block, usize>,
}

fn bounds_fit_width(bounds: Bounds, width: Width) -> bool {
    match width {
        Width::Byte => IntRep::U8.contains(bounds) || IntRep::I8.contains(bounds),
        Width::Word => IntRep::U16.contains(bounds) || IntRep::I16.contains(bounds),
        Width::Dword => IntRep::U32.contains(bounds) || IntRep::I32.contains(bounds),
        Width::Qword => IntRep::U64.contains(bounds) || IntRep::I64.contains(bounds),
    }
}

fn load_rep_valid_for_bounds(load_rep: IntRep, bounds: Bounds) -> bool {
    // 64-bit MOV RAX, [RSP+d] loads all 64 bits identically for U64 and I64.
    if matches!(load_rep, IntRep::U64 | IntRep::I64) {
        return IntRep::U64.contains(bounds) || IntRep::I64.contains(bounds);
    }
    load_rep.contains(bounds)
}

impl<'a> FunctionVerifier<'a> {
    fn resolve_const_as(
        &mut self,
        bits: u64,
        signed: bool,
        path_bounds: &mut HashMap<usize, Bounds>,
    ) -> (usize, Bounds) {
        let val = if signed {
            i128::from(bits as i64)
        } else {
            i128::from(bits)
        };
        let id = self.arena.intern(SymExpr::Const(val));
        let b = Bounds::singleton(val);
        path_bounds.insert(id, b);
        (id, b)
    }

    fn resolve_raw_against_expected_const(
        &self,
        bits: u64,
        expected_id: usize,
    ) -> Option<(usize, Bounds)> {
        let Some(&SymExpr::Const(k)) = self.arena.exprs.get(expected_id) else {
            return None;
        };
        let matches_signed = k < 0 && k >= i128::from(i64::MIN) && (k as i64) as u64 == bits;
        let matches_unsigned =
            k > i128::from(i64::MAX) && k <= i128::from(u64::MAX) && (k as u64) == bits;
        (matches_signed || matches_unsigned).then_some((expected_id, Bounds::singleton(k)))
    }

    // A full-width store does not decide the sign of a high-bit immediate.
    // The preheader/edge obligation supplies the exact mathematical value.
    fn matches_carried_cell(&self, stored: Option<SymVal>, expected: usize) -> bool {
        match stored {
            Some(SymVal::RawImm64(bits)) => self
                .resolve_raw_against_expected_const(bits, expected)
                .is_some(),
            other => other.and_then(SymVal::id) == Some(expected),
        }
    }

    fn int_operand(
        val: SymVal,
        path_bounds: &HashMap<usize, Bounds>,
        err: &'static str,
    ) -> Result<(usize, Bounds), String> {
        match val {
            SymVal::Int(id) => path_bounds
                .get(&id)
                .copied()
                .map(|b| (id, b))
                .ok_or_else(|| "missing path bounds for symbolic integer".into()),
            _ => Err(err.into()),
        }
    }

    fn step_until_event(
        &mut self,
        mut pc: usize,
        state: &mut MachState,
        path_bounds: &mut HashMap<usize, Bounds>,
        stop_at_jump: bool,
    ) -> Result<StepEvent, String> {
        self.stores.clear();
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
                Inst::MovImm32(v) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("instruction executed with unbalanced stack".into());
                    }
                    let val = i128::from(v);
                    let id = self.arena.intern(SymExpr::Const(val));
                    path_bounds.insert(id, Bounds::singleton(val));
                    state.regs.insert(AbiReg::Rax, SymVal::Int(id));
                    pc = next_pc;
                }
                Inst::MovImm64(bits) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("instruction executed with unbalanced stack".into());
                    }
                    if bits <= i64::MAX as u64 {
                        let val = i128::from(bits);
                        let id = self.arena.intern(SymExpr::Const(val));
                        path_bounds.insert(id, Bounds::singleton(val));
                        state.regs.insert(AbiReg::Rax, SymVal::Int(id));
                    } else {
                        // Top bit set: defer mathematical interpretation until a
                        // representation-bearing consumer or head semantic obligation.
                        state.regs.insert(AbiReg::Rax, SymVal::RawImm64(bits));
                    }
                    pc = next_pc;
                }
                Inst::StoreRep(reg, width, disp) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("stack store with unbalanced stack".into());
                    }
                    let w = width.bytes();
                    if disp % w != 0 || disp + w > self.frame_size {
                        return Err("stack store outside local frame bounds".into());
                    }
                    let val = *state
                        .regs
                        .get(&reg)
                        .ok_or("store from uninitialized register")?;
                    let stored_val = match val {
                        SymVal::RawImm64(bits) if width != Width::Qword => {
                            // Unsigned values > i64::MAX never fit in 1/2/4 bytes;
                            // only a signed negative value fitting `width` is valid.
                            let signed = i128::from(bits as i64);
                            let sb = Bounds::singleton(signed);
                            if !bounds_fit_width(sb, width) {
                                return Err(
                                    "narrowing stack store loses bits of immediate constant".into(),
                                );
                            }
                            let id = self.arena.intern(SymExpr::Const(signed));
                            path_bounds.insert(id, sb);
                            SymVal::Int(id)
                        }
                        SymVal::Int(id) => {
                            let bounds = *path_bounds
                                .get(&id)
                                .ok_or("missing path bounds for stored integer")?;
                            if !bounds_fit_width(bounds, width) {
                                return Err(
                                    "narrowing stack store loses bits of established bounds".into(),
                                );
                            }
                            val
                        }
                        _ => val,
                    };
                    state.stack.store(disp, width, stored_val);
                    self.stores.push((disp, width));
                    pc = next_pc;
                }
                Inst::LoadRep(reg, load_rep, disp) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("stack load with unbalanced stack".into());
                    }
                    let width = Width::from_rep(load_rep);
                    let val = state
                        .stack
                        .load(disp, width)
                        .ok_or("load from uninitialized or incompatible stack slot")?;
                    match val {
                        SymVal::Int(id) => {
                            let bounds = *path_bounds
                                .get(&id)
                                .ok_or("missing path bounds for loaded integer")?;
                            if !load_rep_valid_for_bounds(load_rep, bounds) {
                                return Err(
                                    "load extension signedness or width disagrees with value bounds"
                                        .into(),
                                );
                            }
                        }
                        SymVal::RawImm64(_) => {
                            if !matches!(load_rep, IntRep::U64 | IntRep::I64) {
                                return Err("narrowing load of unresolved 64-bit immediate".into());
                            }
                        }
                        SymVal::Bool(_) => {}
                        SymVal::Unit => {
                            return Err("unit cannot occupy a machine stack slot".into())
                        }
                    }
                    state.regs.insert(reg, val);
                    pc = next_pc;
                }
                Inst::Neg64 => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("negation with unbalanced stack".into());
                    }
                    let a = *state
                        .regs
                        .get(&AbiReg::Rax)
                        .ok_or("negation with uninitialized RAX")?;
                    let (aid, ab) = match a {
                        SymVal::RawImm64(bits) => self.resolve_const_as(bits, true, path_bounds),
                        _ => Self::int_operand(
                            a,
                            path_bounds,
                            "machine negation requires integer operand",
                        )?,
                    };
                    if ab.lo <= i128::from(i64::MIN) {
                        return Err("negation may overflow signed 64-bit representation".into());
                    }
                    let id = self.arena.intern(SymExpr::Negate(aid));
                    let rb = self.arena.require_operation(
                        id,
                        "machine negation lacks a matching verified semantic obligation",
                    )?;
                    path_bounds.insert(id, rb);
                    state.regs.insert(AbiReg::Rax, SymVal::Int(id));
                    pc = next_pc;
                }
                Inst::Add64
                | Inst::Sub64
                | Inst::Mul64
                | Inst::UDiv64(_)
                | Inst::SEuclidDiv64(_) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("arithmetic with unbalanced stack".into());
                    }
                    let a = *state
                        .regs
                        .get(&AbiReg::Rax)
                        .ok_or("arithmetic with uninitialized RAX")?;
                    let b = *state
                        .regs
                        .get(&AbiReg::Rcx)
                        .ok_or("arithmetic with uninitialized RCX")?;
                    let op = match inst {
                        Inst::Add64 => Arithmetic::Add,
                        Inst::Sub64 => Arithmetic::Subtract,
                        Inst::Mul64 => Arithmetic::Multiply,
                        Inst::UDiv64(false) | Inst::SEuclidDiv64(false) => Arithmetic::Divide,
                        Inst::UDiv64(true) | Inst::SEuclidDiv64(true) => Arithmetic::Remainder,
                        _ => unreachable!(),
                    };
                    let (aid, ab, bid, bb) = match inst {
                        Inst::UDiv64(_) => {
                            let (aid, ab) = match a {
                                SymVal::RawImm64(bits) => {
                                    self.resolve_const_as(bits, false, path_bounds)
                                }
                                _ => Self::int_operand(
                                    a,
                                    path_bounds,
                                    "machine arithmetic requires whole-number operands",
                                )?,
                            };
                            let (bid, bb) = match b {
                                SymVal::RawImm64(bits) => {
                                    self.resolve_const_as(bits, false, path_bounds)
                                }
                                _ => Self::int_operand(
                                    b,
                                    path_bounds,
                                    "machine arithmetic requires whole-number operands",
                                )?,
                            };
                            if ab.lo < 0 || bb.lo <= 0 {
                                return Err(
                                    "unsigned division requires nonnegative dividend and positive divisor"
                                        .into(),
                                );
                            }
                            state.regs.remove(&AbiReg::Rdx);
                            (aid, ab, bid, bb)
                        }
                        Inst::SEuclidDiv64(_) => {
                            let (aid, ab) = match a {
                                SymVal::RawImm64(bits) => {
                                    self.resolve_const_as(bits, true, path_bounds)
                                }
                                _ => Self::int_operand(
                                    a,
                                    path_bounds,
                                    "machine arithmetic requires whole-number operands",
                                )?,
                            };
                            let (bid, bb) = match b {
                                SymVal::RawImm64(bits) => {
                                    self.resolve_const_as(bits, true, path_bounds)
                                }
                                _ => Self::int_operand(
                                    b,
                                    path_bounds,
                                    "machine arithmetic requires whole-number operands",
                                )?,
                            };
                            if !IntRep::I64.contains(ab) || !IntRep::I64.contains(bb) {
                                return Err(
                                    "signed Euclidean division requires 64-bit signed operands"
                                        .into(),
                                );
                            }
                            if bb.contains_value(0) {
                                return Err("signed Euclidean division divisor may be zero".into());
                            }
                            if ab.lo == i128::from(i64::MIN) && bb.contains_value(-1) {
                                return Err(
                                    "signed Euclidean division may trap on i64::MIN / -1".into()
                                );
                            }
                            state.regs.remove(&AbiReg::Rdx);
                            (aid, ab, bid, bb)
                        }
                        Inst::Add64 | Inst::Sub64 | Inst::Mul64 => {
                            let head_binary =
                                self.arena
                                    .obligations
                                    .front()
                                    .and_then(|&(head_id, _)| {
                                        match self.arena.exprs.get(head_id) {
                                            Some(&SymExpr::Binary(hop, ea, eb)) if hop == op => {
                                                Some((ea, eb))
                                            }
                                            _ => None,
                                        }
                                    });
                            let (aid, ab) = match a {
                                SymVal::RawImm64(bits) => {
                                    let (ea, _) = head_binary.ok_or(
                                        "machine arithmetic lacks a matching verified semantic obligation",
                                    )?;
                                    let (id, b) = self
                                        .resolve_raw_against_expected_const(bits, ea)
                                        .ok_or("ambiguous or mismatched 64-bit immediate in arithmetic")?;
                                    path_bounds.insert(id, b);
                                    (id, b)
                                }
                                _ => Self::int_operand(
                                    a,
                                    path_bounds,
                                    "machine arithmetic requires whole-number operands",
                                )?,
                            };
                            let (bid, bb) = match b {
                                SymVal::RawImm64(bits) => {
                                    let (_, eb) = head_binary.ok_or(
                                        "machine arithmetic lacks a matching verified semantic obligation",
                                    )?;
                                    let (id, b) = self
                                        .resolve_raw_against_expected_const(bits, eb)
                                        .ok_or("ambiguous or mismatched 64-bit immediate in arithmetic")?;
                                    path_bounds.insert(id, b);
                                    (id, b)
                                }
                                _ => Self::int_operand(
                                    b,
                                    path_bounds,
                                    "machine arithmetic requires whole-number operands",
                                )?,
                            };
                            (aid, ab, bid, bb)
                        }
                        _ => unreachable!(),
                    };
                    let _ = (ab, bb);
                    let id = self.arena.intern(SymExpr::Binary(op, aid, bid));
                    let rb = self.arena.require_operation(
                        id,
                        "machine arithmetic lacks a matching verified semantic obligation",
                    )?;
                    path_bounds.insert(id, rb);
                    state.regs.insert(AbiReg::Rax, SymVal::Int(id));
                    pc = next_pc;
                }
                Inst::Compare64(cmp, signed_cc) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("comparison with unbalanced stack".into());
                    }
                    let a = *state
                        .regs
                        .get(&AbiReg::Rax)
                        .ok_or("comparison with uninitialized RAX")?;
                    let b = *state
                        .regs
                        .get(&AbiReg::Rcx)
                        .ok_or("comparison with uninitialized RCX")?;
                    let is_equality = matches!(cmp, Comparison::Equal | Comparison::Unequal);
                    let (aid, bid) = match (a, b) {
                        (SymVal::Bool(aid), SymVal::Bool(bid)) if is_equality && !signed_cc => {
                            (aid, bid)
                        }
                        _ => {
                            let head_cmp = if is_equality {
                                self.arena
                                    .obligations
                                    .front()
                                    .and_then(|&(head_id, _)| match self.arena.exprs.get(head_id) {
                                        Some(&SymExpr::Compare(hcmp, ea, eb)) if hcmp == cmp => {
                                            Some((ea, eb))
                                        }
                                        _ => None,
                                    })
                            } else {
                                None
                            };
                            let (aid, ab) = match a {
                                SymVal::RawImm64(bits) if !is_equality => {
                                    self.resolve_const_as(bits, signed_cc, path_bounds)
                                }
                                SymVal::RawImm64(bits) => {
                                    let (ea, _) = head_cmp.ok_or(
                                        "machine comparison lacks a matching verified semantic obligation",
                                    )?;
                                    let (id, b) = self
                                        .resolve_raw_against_expected_const(bits, ea)
                                        .ok_or("ambiguous or mismatched 64-bit immediate in comparison")?;
                                    path_bounds.insert(id, b);
                                    (id, b)
                                }
                                _ => Self::int_operand(
                                    a,
                                    path_bounds,
                                    "machine comparison operand type mismatch",
                                )?,
                            };
                            let (bid, bb) = match b {
                                SymVal::RawImm64(bits) if !is_equality => {
                                    self.resolve_const_as(bits, signed_cc, path_bounds)
                                }
                                SymVal::RawImm64(bits) => {
                                    let (_, eb) = head_cmp.ok_or(
                                        "machine comparison lacks a matching verified semantic obligation",
                                    )?;
                                    let (id, b) = self
                                        .resolve_raw_against_expected_const(bits, eb)
                                        .ok_or("ambiguous or mismatched 64-bit immediate in comparison")?;
                                    path_bounds.insert(id, b);
                                    (id, b)
                                }
                                _ => Self::int_operand(
                                    b,
                                    path_bounds,
                                    "machine comparison operand type mismatch",
                                )?,
                            };
                            let both_u64 = IntRep::U64.contains(ab) && IntRep::U64.contains(bb);
                            let both_i64 = IntRep::I64.contains(ab) && IntRep::I64.contains(bb);
                            if !both_u64 && !both_i64 {
                                return Err(
                                    "comparison operands exceed common 64-bit signed or unsigned range"
                                        .into(),
                                );
                            }
                            if !is_equality {
                                if signed_cc && !both_i64 {
                                    return Err(
                                        "signed comparison used on values outside i64".into()
                                    );
                                }
                                if !signed_cc && !both_u64 {
                                    return Err(
                                        "unsigned comparison used on potentially negative values"
                                            .into(),
                                    );
                                }
                            }
                            (aid, bid)
                        }
                    };
                    let id = self.arena.intern(SymExpr::Compare(cmp, aid, bid));
                    self.arena.require_operation(
                        id,
                        "machine comparison lacks a matching verified semantic obligation",
                    )?;
                    state.regs.insert(AbiReg::Rax, SymVal::Bool(id));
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
                    let callee_layout = self
                        .layout_map
                        .get(&callee.id)
                        .copied()
                        .ok_or("missing verified callee layout")?;
                    let caller_depth = self.bounds[&self.func.id].0;
                    let callee_depth = self.bounds[&callee.id].0;
                    if callee_depth >= caller_depth {
                        return Err("CALL violates acyclic call-graph rank".into());
                    }
                    let mut sym_args = Vec::with_capacity(callee.parameters.len());
                    let value_params = callee
                        .parameters
                        .iter()
                        .enumerate()
                        .filter(|(_, (_, sig))| *sig != crate::check::native::Signature::Unit);
                    for (i, (semantic, &(_, sig))) in value_params.enumerate() {
                        let raw_val = if let Some(&reg) = param_regs.get(i) {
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
                        let val = match raw_val {
                            SymVal::RawImm64(bits) => {
                                let rep = callee_layout.param_reps[semantic].ok_or(
                                    "CALL passed 64-bit integer immediate to non-integer parameter",
                                )?;
                                let (id, _) =
                                    self.resolve_const_as(bits, rep.signed(), path_bounds);
                                SymVal::Int(id)
                            }
                            other => other,
                        };
                        if !val.matches_scalar(sig.scalar(), path_bounds) {
                            return Err("CALL argument type disagrees with callee signature".into());
                        }
                        sym_args.push(val.id().ok_or("unresolved CALL argument")?);
                    }
                    let physical_count = sym_args.len();
                    let id = self.arena.intern(SymExpr::Call(callee.id, sym_args));
                    let rb = self.arena.take_operation(
                        id,
                        "CALL operands lack a matching verified semantic precondition",
                    )?;
                    state.regs.clear();
                    let outgoing_end =
                        shadow + (physical_count.saturating_sub(param_regs.len()) as u32) * 8;
                    state.stack.invalidate(0, outgoing_end);
                    let ret_val = match callee.result.family() {
                        Some(_) => {
                            path_bounds.insert(id, rb.ok_or("numeric call evidence lacks bounds")?);
                            SymVal::Int(id)
                        }
                        None if callee.result == crate::check::native::Signature::Unit => {
                            if rb.is_some() {
                                return Err("unit call carries unexpected scalar evidence".into());
                            }
                            pc = next_pc;
                            continue;
                        }
                        None => SymVal::Bool(id),
                    };
                    state.regs.insert(AbiReg::Rax, ret_val);
                    pc = next_pc;
                }
                Inst::Backedge(target) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("unbalanced native loop frame".into());
                    }
                    return Ok(StepEvent::Backedge(target));
                }
                Inst::Repeat => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("unbalanced stack at loop header".into());
                    }
                    return Ok(StepEvent::Repeat);
                }
                Inst::Jmp(target) => {
                    if stop_at_jump {
                        if state.rsp_allocated != self.frame_size {
                            return Err("continuation jump has an unbalanced stack".into());
                        }
                        return Ok(StepEvent::Jump(target));
                    }
                    pc = target;
                }
                Inst::TestJz(no_pc) => {
                    if state.rsp_allocated != self.frame_size {
                        return Err("conditional branch with unbalanced stack".into());
                    }
                    let cond = *state
                        .regs
                        .get(&AbiReg::Rax)
                        .ok_or("branch on uninitialized RAX")?;
                    if !cond.is_bool(path_bounds) {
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
                    if self.func.result == crate::check::native::Signature::Unit {
                        return Ok(StepEvent::Return(SymVal::Unit));
                    }
                    let raw_val = *state
                        .regs
                        .get(&AbiReg::Rax)
                        .ok_or("RET with uninitialized RAX")?;
                    let val = match raw_val {
                        SymVal::RawImm64(bits) => {
                            let rep = self.layout.return_rep.ok_or(
                                "RET returned 64-bit integer immediate from non-integer function",
                            )?;
                            let (id, _) = self.resolve_const_as(bits, rep.signed(), path_bounds);
                            SymVal::Int(id)
                        }
                        other => other,
                    };
                    return Ok(StepEvent::Return(val));
                }
            }
        }
    }

    fn verify_block(
        &mut self,
        block: &Block,
        mut input: Incoming,
    ) -> Result<Vec<Incoming>, String> {
        for (id, expr) in &block.bindings {
            let value = self.arena.eval_semantic(
                expr,
                &input.env,
                &mut input.bounds,
                self.func_table,
                self.return_bounds,
            )?;
            input.env.insert(*id, value);
        }
        match &block.exit {
            Exit::Cycle {
                input: initial,
                output,
                invariant,
                body,
            } => {
                let StepEvent::Jump(header) =
                    self.step_until_event(input.pc, &mut input.state, &mut input.bounds, true)?
                else {
                    return Err("missing cycle entry".into());
                };
                self.complete_segment()?;
                let &(offset, width) = self.stores.last().ok_or("missing carried store")?;
                let incoming = input
                    .env
                    .get(initial)
                    .and_then(|v| v.id())
                    .ok_or("missing cyclic input")?;
                if !self.matches_carried_cell(input.state.stack.load(offset, width), incoming) {
                    return Err("wrong cycle initialization".into());
                }
                let symbol = self.arena.intern(SymExpr::Header(*output));
                let value = if let Some(b) = invariant {
                    if !bounds_fit_width(*b, width) {
                        return Err("cycle cell too narrow".into());
                    }
                    input.bounds.insert(symbol, *b);
                    SymVal::Int(symbol)
                } else {
                    SymVal::Bool(symbol)
                };
                input.state.regs.clear();
                input.state.stack.store(offset, width, value);
                input.env.insert(*initial, value);
                input.pc = header;
                let stable = input.state.stack.clone();
                let edges = self.verify_block(body, input)?;
                if edges.len() != 2 {
                    return Err("cycle requires both paths".into());
                }
                for mut edge in edges {
                    let StepEvent::Backedge(target) =
                        self.step_until_event(edge.pc, &mut edge.state, &mut edge.bounds, true)?
                    else {
                        return Err("missing cyclic backedge".into());
                    };
                    self.complete_segment()?;
                    let stored = edge.state.stack.load(offset, width);
                    if target != header
                        || !edge
                            .env
                            .get(output)
                            .and_then(|v| v.id())
                            .is_some_and(|id| self.matches_carried_cell(stored, id))
                        || stable.0.iter().any(|(at, cell)| {
                            *at != offset && edge.state.stack.0.get(at) != Some(cell)
                        })
                    {
                        return Err("cycle fails to restore the inductive frame".into());
                    }
                }
                Ok(Vec::new())
            }
            Exit::Loop {
                prefix,
                stop,
                condition,
                body,
                next,
            } => {
                let exit = self.verify_loop(condition, body, prefix.as_deref(), *stop, input)?;
                self.verify_block(next, exit)
            }
            Exit::Repeat => {
                let StepEvent::Repeat =
                    self.step_until_event(input.pc, &mut input.state, &mut input.bounds, false)?
                else {
                    return Err("native code lacks the required identity backedge".into());
                };
                self.complete_segment()?;
                Ok(Vec::new())
            }
            Exit::Resume => {
                let StepEvent::Jump(target) =
                    self.step_until_event(input.pc, &mut input.state, &mut input.bounds, true)?
                else {
                    return Err(
                        "native fallthrough does not transfer control to a continuation".into(),
                    );
                };
                self.complete_segment()?;
                input.pc = target;
                Ok(vec![input])
            }
            Exit::Return(expr) => {
                let expected = self.arena.eval_semantic(
                    expr,
                    &input.env,
                    &mut input.bounds,
                    self.func_table,
                    self.return_bounds,
                )?;
                let StepEvent::Return(actual) =
                    self.step_until_event(input.pc, &mut input.state, &mut input.bounds, false)?
                else {
                    return Err("native function exit disagrees with semantic return".into());
                };
                let agrees = matches!((actual, expected), (SymVal::Unit, SymVal::Unit))
                    || (actual.id().is_some() && actual.id() == expected.id());
                if !agrees || !actual.matches_scalar(self.func.result.scalar(), &input.bounds) {
                    return Err("machine return expression disagrees with semantic function".into());
                }
                self.complete_segment()?;
                Ok(Vec::new())
            }
            Exit::Join {
                branch,
                joins,
                next,
            } => {
                if let Some(taken) = branch.terminating_literal_arm(joins, next) {
                    let arm = branch.arms().ok_or("missing literal branch arms")?[taken];
                    return self.verify_block(arm, input);
                }
                let edges = self.verify_branch(branch, input)?;
                let mut outgoing = Vec::new();
                for (index, predecessors) in edges.into_iter().enumerate() {
                    for mut incoming in predecessors {
                        let previous = self
                            .continuations
                            .entry(next.as_ref())
                            .or_insert(incoming.pc);
                        if *previous != incoming.pc {
                            return Err(
                                "native edges disagree on the destination of a joined continuation"
                                    .into(),
                            );
                        }
                        for join in joins {
                            let value = join.incoming[index]
                                .and_then(|id| incoming.env.get(&id))
                                .copied()
                                .ok_or("missing semantic value on a native continuation edge")?;
                            incoming.env.insert(join.version, value);
                        }
                        let remaining = self.verify_block(next, incoming)?;
                        if outgoing.len() + remaining.len() > 128 {
                            return Err(
                                "native continuation verification path budget exhausted".into()
                            );
                        }
                        outgoing.extend(remaining);
                    }
                }
                Ok(outgoing)
            }
            branch => {
                if self
                    .verify_branch(branch, input)?
                    .iter()
                    .any(|edges| !edges.is_empty())
                {
                    return Err("terminal native branch reaches a continuation".into());
                }
                Ok(Vec::new())
            }
        }
    }

    fn verify_loop(
        &mut self,
        condition: &Expr,
        body: &Block,
        prefix: Option<&Block>,
        stop: Option<crate::parser::Stop>,
        mut input: Incoming,
    ) -> Result<Incoming, String> {
        let t = super::interval::Translation::read(condition, body, stop)
            .ok_or("unsupported machine loop")?;
        let StepEvent::Jump(header) =
            self.step_until_event(input.pc, &mut input.state, &mut input.bounds, true)?
        else {
            return Err("missing native loop entry".into());
        };
        self.complete_segment()?;
        // The preheader's last stores identify the proposed carried cells.
        // Validate every incoming value before generalizing the cells. A fresh
        // symbol prevents aliasing an immutable copy of the initial value.
        let start = self
            .stores
            .len()
            .checked_sub(t.updates.len())
            .ok_or("missing loop initialization stores")?;
        let cells = self.stores[start..].to_vec();
        let mut distinct = HashSet::new();
        input.state.regs.clear();
        for (u, &(offset, width)) in t.updates.iter().zip(&cells) {
            let initial = input
                .env
                .get(&u.input)
                .and_then(|v| v.id())
                .ok_or("missing loop input")?;
            let bounds = *self
                .joined_bounds
                .get(&u.output)
                .ok_or("missing inductive domain")?;
            if !distinct.insert(offset)
                || !self.matches_carried_cell(input.state.stack.load(offset, width), initial)
                || !bounds_fit_width(bounds, width)
            {
                return Err("native loop initialization or cell width mismatch".into());
            }
            let id = self.arena.intern(SymExpr::Header(u.output));
            input.bounds.insert(id, bounds);
            input.env.insert(u.input, SymVal::Int(id));
            input.env.insert(u.output, SymVal::Int(id));
            input.state.stack.store(offset, width, SymVal::Int(id));
        }
        let mut expected = input.state.stack.clone();
        let stable = input.state.stack.clone();
        let guard = self.arena.eval_semantic(
            condition,
            &input.env,
            &mut input.bounds,
            self.func_table,
            self.return_bounds,
        )?;
        let StepEvent::Branch {
            cond,
            yes_pc,
            no_pc,
        } = self.step_until_event(header, &mut input.state, &mut input.bounds, true)?
        else {
            return Err("expected native loop guard".into());
        };
        if guard != cond {
            return Err("native loop guard mismatch".into());
        }
        self.complete_segment()?;
        // Universal replay has established all translation results lie in
        // their header ranges on the true edge, including the final overshoot.
        let mut iteration = input.state.clone();
        let mut bounds = input.bounds.clone();
        let yes_pc = if let Some(work) = prefix {
            let mut edges = self.verify_block(
                work,
                Incoming {
                    pc: yes_pc,
                    state: iteration,
                    env: input.env.clone(),
                    bounds,
                },
            )?;
            if edges.len() != 1 {
                return Err("iteration-local region requires one backedge continuation".into());
            }
            let edge = edges.pop().unwrap();
            iteration = edge.state;
            bounds = edge.bounds;
            edge.pc
        } else {
            yes_pc
        };
        let mut driver = None;
        for ((u, (_, expr)), &(offset, width)) in t.updates.iter().zip(&body.bindings).zip(&cells) {
            let Expr::Binary(op, _, rhs) = expr else {
                return Err("invalid loop operation".into());
            };
            if u.delta.is_none() {
                continue;
            }
            let left = input.env[&u.input].id().ok_or("non-numeric loop cell")?;
            let right = self
                .arena
                .eval_semantic(
                    rhs,
                    &input.env,
                    &mut bounds,
                    self.func_table,
                    self.return_bounds,
                )?
                .id()
                .ok_or("invalid loop stride")?;
            let id = self.arena.semantic_operation(
                SymExpr::Binary(*op, left, right),
                self.joined_bounds[&u.output],
            );
            if u.input == t.driver {
                driver = Some(id);
            }
            expected.store(offset, width, SymVal::Int(id));
        }
        let latch = if let Some(stop) = stop {
            let driver = driver.ok_or("missing updated loop driver")?;
            let rhs = self.arena.intern(SymExpr::Const(stop.bound));
            bounds.insert(rhs, Bounds::singleton(stop.bound));
            let test = self.arena.semantic_operation(
                SymExpr::Compare(Comparison::Equal, driver, rhs),
                Bounds::new(0, 1).unwrap(),
            );
            let StepEvent::Branch {
                cond,
                yes_pc: early,
                no_pc: back,
            } = self.step_until_event(yes_pc, &mut iteration, &mut bounds, true)?
            else {
                return Err("missing early exit branch".into());
            };
            self.complete_segment()?;
            if cond.id() != Some(test) {
                return Err("early exit tests wrong driver or bound".into());
            }
            let mut exit = iteration.clone();
            let event =
                self.step_until_event(early, &mut exit, &mut bounds.clone(), !stop.returns())?;
            self.complete_segment()?;
            if stop.skips() {
                let StepEvent::Jump(pc) = event else {
                    return Err("missing continue jump".into());
                };
                if !matches!(self.steps.get(pc),Some(Some((Inst::Backedge(target),_))) if *target==header)
                    || expected
                        .0
                        .iter()
                        .any(|(at, v)| exit.stack.0.get(at) != Some(v))
                {
                    return Err("continue does not preserve the loop header".into());
                }
                self.visited[pc] = true;
                let update = t.updates.last().ok_or("missing accumulator")?;
                let &(offset, width) = cells.last().ok_or("missing accumulator slot")?;
                let sum = input.env[&update.input].id().ok_or("missing sum value")?;
                let added = self.arena.semantic_operation(
                    SymExpr::Binary(Arithmetic::Add, sum, driver),
                    self.joined_bounds[&update.output],
                );
                expected.store(offset, width, SymVal::Int(added));
            } else if stop.returns() {
                if !matches!(event,StepEvent::Return(SymVal::Int(id)) if id==driver) {
                    return Err("wrong early return value".into());
                }
            } else {
                // Both exits must reach the same PC. Only the inductively
                // established cells are available after this merge.
                if !matches!(event,StepEvent::Jump(pc) if pc==no_pc)
                    || expected
                        .0
                        .iter()
                        .any(|(at, v)| exit.stack.0.get(at) != Some(v))
                    || stable
                        .0
                        .iter()
                        .any(|(at, v)| input.state.stack.0.get(at) != Some(v))
                {
                    return Err("loop break violates the continuation state".into());
                }
                input.state.stack = stable;
                input.state.regs.clear();
            }
            back
        } else {
            yes_pc
        };
        let StepEvent::Backedge(target) =
            self.step_until_event(latch, &mut iteration, &mut bounds, true)?
        else {
            return Err("missing native backedge".into());
        };
        self.complete_segment()?;
        if target != header
            || expected
                .0
                .iter()
                .any(|(offset, cell)| iteration.stack.0.get(offset) != Some(cell))
        {
            return Err("native backedge violates the header state".into());
        }
        for update in &t.updates {
            let id = input.env[&update.output]
                .id()
                .ok_or("missing carried value")?;
            input.bounds.insert(id, self.loop_exits[&update.output]);
        }
        input.pc = no_pc;
        Ok(input)
    }

    fn complete_segment(&self) -> Result<(), String> {
        if self.arena.obligations.is_empty() {
            Ok(())
        } else {
            Err("machine segment omitted a verified semantic operation".into())
        }
    }

    fn verify_branch(
        &mut self,
        branch: &Exit,
        mut input: Incoming,
    ) -> Result<[Vec<Incoming>; 2], String> {
        let arms = branch
            .arms()
            .ok_or("expected semantic branch for native execution")?;
        let expected = match branch {
            Exit::When { condition, .. } => self
                .arena
                .eval_semantic(
                    condition,
                    &input.env,
                    &mut input.bounds,
                    self.func_table,
                    self.return_bounds,
                )?
                .id()
                .ok_or("unresolved semantic branch condition")?,
            Exit::If {
                local,
                comparison,
                bound,
                ..
            } => {
                let Some(SymVal::Int(lhs_id)) = input.env.get(local).copied() else {
                    return Err("semantic guard local is not a whole number".into());
                };
                let lhs_bound = *input
                    .bounds
                    .get(&lhs_id)
                    .ok_or("missing path bounds for guard local")?;
                let rhs_bound = Bounds::singleton(*bound);
                crate::check::native::compare_strategy(lhs_bound, rhs_bound).ok_or(
                    "guard comparison operands exceed common 64-bit signed or unsigned range",
                )?;
                let rhs_id = self.arena.intern(SymExpr::Const(*bound));
                input.bounds.insert(rhs_id, rhs_bound);
                self.arena.semantic_operation(
                    SymExpr::Compare(*comparison, lhs_id, rhs_id),
                    Bounds::new(0, 1).unwrap(),
                )
            }
            _ => return Err("expected native conditional guard".into()),
        };
        let StepEvent::Branch {
            cond,
            yes_pc,
            no_pc,
        } = self.step_until_event(input.pc, &mut input.state, &mut input.bounds, false)?
        else {
            return Err("machine control-flow structure disagrees with semantic function".into());
        };
        if cond.id() != Some(expected) {
            return Err("machine branch condition disagrees with semantic guard".into());
        }
        self.complete_segment()?;
        let mut edges = [Vec::new(), Vec::new()];
        for (index, (arm, pc)) in arms.into_iter().zip([yes_pc, no_pc]).enumerate() {
            let mut bounds = input.bounds.clone();
            if let Some((local, operation, limit)) = branch.narrow() {
                if let Some(SymVal::Int(symbol)) = input.env.get(&local) {
                    if let Some(bound) = bounds.get_mut(symbol) {
                        if let Some(range) =
                            Range::from_bounds(*bound).branch(operation, limit, index == 0)
                        {
                            *bound = range.bounds();
                        }
                    }
                }
            }
            edges[index] = self.verify_block(
                arm,
                Incoming {
                    pc,
                    state: input.state.clone(),
                    env: input.env.clone(),
                    bounds,
                },
            )?;
        }
        Ok(edges)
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
        // Independently verify claimed parameter and return representations cover verified bounds.
        if layout.param_reps.len() != func.parameters.len() {
            return Err(
                "native parameter representation list disagrees with function signature".into(),
            );
        }
        for (&(pid, sig), &claimed_rep) in func.parameters.iter().zip(&layout.param_reps) {
            match (sig.family(), claimed_rep) {
                (Some(_), Some(rep)) => {
                    let b = *program
                        .param_bounds()
                        .get(&(func.id, pid))
                        .ok_or("missing verified parameter bounds")?;
                    if !rep.contains(b) {
                        return Err(
                            "claimed parameter representation does not contain verified bounds"
                                .into(),
                        );
                    }
                }
                (None, None) => (),
                _ => return Err("parameter representation kind mismatch".into()),
            }
        }
        match (func.result.family(), layout.return_rep) {
            (Some(_), None) if matches!(func.body.exit, Exit::Cycle { .. } | Exit::Repeat) => (),
            (Some(_), Some(rep)) => {
                let b = *program
                    .return_bounds()
                    .get(&func.id)
                    .ok_or("missing verified return bounds")?;
                if !rep.contains(b) {
                    return Err(
                        "claimed return representation does not contain verified bounds".into(),
                    );
                }
            }
            (None, None) => (),
            _ => return Err("return representation kind mismatch".into()),
        }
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
    let layout_map: HashMap<usize, &FunctionLayout> = layouts.iter().map(|l| (l.id, l)).collect();

    let mut ordered: Vec<_> = layouts.iter().collect();
    ordered.sort_unstable_by_key(|layout| program.bounds()[&layout.id].0);
    let mut peaks = HashMap::new();
    for layout in ordered {
        let func = func_table[&layout.id];
        let start = layout.offset as usize;
        let end = start + layout.size as usize;
        let func_bytes = &code[start..end];

        let mut steps = vec![None; func_bytes.len()];
        let mut pc = 0usize;
        while pc < func_bytes.len() {
            let (inst, len) = decode_inst(func_bytes, pc, layout.offset, code.len(), windows)?;
            steps[pc] = Some((inst, len));
            pc += len;
        }
        for &(inst, _) in steps.iter().flatten() {
            if let Inst::TestJz(target) | Inst::Jmp(target) | Inst::Backedge(target) = inst {
                if steps.get(target).copied().flatten().is_none() {
                    return Err("native branch splits an instruction".into());
                }
            }
        }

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

        let mut arena = SymArena::default();
        let mut regs = HashMap::new();
        let mut stack = Stack::default();
        let mut sem_env = HashMap::new();
        let mut path_bounds = HashMap::new();
        let mut physical = 0;
        for (i, &(param_id, sig)) in func.parameters.iter().enumerate() {
            if sig == crate::check::native::Signature::Unit {
                sem_env.insert(param_id, SymVal::Unit);
                continue;
            }
            let id = arena.intern(SymExpr::Param(i));
            let val = match sig.family() {
                Some(_) => {
                    path_bounds.insert(id, program.param_bounds()[&(func.id, param_id)]);
                    SymVal::Int(id)
                }
                None => SymVal::Bool(id),
            };
            sem_env.insert(param_id, val);
            if let Some(&reg) = param_regs.get(physical) {
                regs.insert(reg, val);
            } else {
                let stack_idx = (physical - param_regs.len()) as u32;
                let off = layout.frame_size + 8 + shadow + stack_idx * 8;
                stack.store(off, Width::Qword, val);
            }
            physical += 1;
        }
        let state = MachState {
            rsp_allocated: layout.frame_size,
            regs,
            stack,
        };

        let mut verifier = FunctionVerifier {
            func,
            layout,
            layout_map: &layout_map,
            frame_size: layout.frame_size,
            windows,
            steps,
            visited,
            func_table: &func_table,
            offset_to_func: &offset_to_func,
            bounds: program.bounds(),
            return_bounds: program.return_bounds(),
            arena,
            joined_bounds: program.joined_bounds(),
            loop_exits: program.loop_exits(),
            stores: Vec::new(),
            budget: MAX_VERIFY_STEPS,
            continuations: HashMap::new(),
        };
        if !verifier
            .verify_block(
                &func.body,
                Incoming {
                    pc: body_start,
                    state,
                    env: sem_env,
                    bounds: path_bounds,
                },
            )?
            .is_empty()
        {
            return Err("native function ran into a continuation outside its scope".into());
        }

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
    let runtime = if windows { 88 } else { 96 };
    if peak > PUBLIC_STACK_BUDGET - runtime - RETURN_ADDRESS {
        return Err("aggregate native stack requirement exceeds the public stack budget".into());
    }
    Ok(peak)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        check::native::{CallKind, Module, NumRefinement, Signature},
        council, shaper,
    };

    #[test]
    fn obligations_bind_kind_order_and_operands_even_without_a_result_use() {
        let mut arena = SymArena::default();
        let b = Bounds::new(0, 100).unwrap();
        let value = arena.intern(SymExpr::Const(3));
        let other = arena.intern(SymExpr::Const(4));
        let add = arena.semantic_operation(SymExpr::Binary(Arithmetic::Add, value, other), b);
        let call = arena.semantic_operation(SymExpr::Call(1, vec![value]), b);
        assert!(arena
            .require_operation(add, "missing arithmetic obligation")
            .is_ok());
        assert!(arena
            .require_operation(call, "missing call obligation")
            .is_ok());
        assert!(arena.require_operation(add, "extra arithmetic").is_err());
        let expected = arena.semantic_operation(SymExpr::Call(1, vec![value]), b);
        let different = arena.intern(SymExpr::Call(1, vec![other]));
        assert_ne!(expected, different);
        assert!(arena
            .require_operation(different, "wrong call argument")
            .is_err());
        let zero = arena.intern(SymExpr::Const(0));
        let zero_argument = arena.intern(SymExpr::Call(1, vec![zero]));
        arena.semantic_operation(SymExpr::Call(1, vec![value]), b);
        assert!(arena
            .require_operation(zero_argument, "wrong call argument")
            .is_err());
    }

    #[test]
    fn stack_cells_follow_the_written_width_and_outgoing_clobber() {
        let left = SymVal::Int(1);
        let right = SymVal::Int(2);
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
        refinements: Vec<NumRefinement>,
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
    fn affine_replay_checks_progress_and_the_decoded_backedge() {
        use crate::check::native::BindingTransition::{Declare, Set};
        let declaration = Declare {
            writable: true,
            annotation: None,
        };
        let update =
            |op, id| Expr::Binary(op, Box::new(Expr::Local(id)), Box::new(Expr::Constant(1)));
        let function = Function {
            id: 1,
            module: 0,
            exported: false,
            parameters: vec![],
            result: Signature::Num(NumFamily::Natural),
            body: Block {
                bindings: vec![(2, Expr::Constant(999)), (3, Expr::Constant(0))],
                transitions: [(2, declaration), (3, declaration)].into(),
                exit: Exit::Loop {
                    prefix: None,
                    stop: None,
                    condition: Expr::Compare(
                        Comparison::Greater,
                        Box::new(Expr::Local(2)),
                        Box::new(Expr::Constant(0)),
                    ),
                    body: Box::new(Block {
                        bindings: vec![
                            (4, update(Arithmetic::Subtract, 2)),
                            (5, update(Arithmetic::Add, 3)),
                        ],
                        transitions: [
                            (
                                4,
                                Set {
                                    binding: 2,
                                    previous: 2,
                                },
                            ),
                            (
                                5,
                                Set {
                                    binding: 3,
                                    previous: 3,
                                },
                            ),
                        ]
                        .into(),
                        exit: Exit::Resume,
                    }),
                    next: Box::new(Block {
                        bindings: vec![],
                        transitions: Default::default(),
                        exit: Exit::Return(Expr::Local(5)),
                    }),
                },
            },
        };
        let subject =
            council::public::encode(1, &[Module { imports: vec![] }], &[function], &[]).unwrap();
        let verified = council::public::replay_program(&subject).unwrap();
        let ir = shaper::Functions::lower_verified(&verified).unwrap();
        for change in 0..3 {
            let (entry, modules, mut functions, refinements): (
                usize,
                Vec<Module>,
                Vec<Function>,
                Vec<NumRefinement>,
            ) = serde_json::from_slice(&subject).unwrap();
            let Exit::Loop { body, .. } = &mut functions[0].body.exit else {
                panic!("missing loop")
            };
            let Expr::Binary(op, _, n) = &mut body.bindings[0].1 else {
                panic!("missing decrement")
            };
            match change {
                0 => *op = Arithmetic::Add,
                1 => **n = Expr::Constant(2),
                _ => body.bindings.swap(0, 1),
            }
            if change == 2 {
                body.transitions.clear();
            }
            let forged = serde_json::to_vec(&(entry, modules, functions, refinements)).unwrap();
            assert!(council::public::replay_program(&forged).is_err());
        }
        for windows in [false, true] {
            let compiled = ir.compile(windows).unwrap();
            verify_module(&compiled.code, windows, &verified, &compiled.functions).unwrap();
            let layout = compiled
                .functions
                .iter()
                .find(|f| f.id == verified.functions()[0].id)
                .unwrap();
            let start = layout.offset as usize;
            let bytes = &compiled.code[start..start + layout.size as usize];
            let mut pc = 0;
            let mut tested = 0;
            while pc < bytes.len() {
                let (inst, len) =
                    decode_inst(bytes, pc, layout.offset, compiled.code.len(), windows).unwrap();
                let mut changed = compiled.code.clone();
                match inst {
                    Inst::Backedge(_) => {
                        changed[start + pc + 1..start + pc + 5].copy_from_slice(&0i32.to_le_bytes())
                    }
                    Inst::Add64 => changed[start + pc + 1] = 0x29,
                    Inst::Sub64 => changed[start + pc + 1] = 0x01,
                    _ => {
                        pc += len;
                        continue;
                    }
                }
                assert!(verify_module(&changed, windows, &verified, &compiled.functions).is_err());
                tested += 1;
                pc += len;
            }
            assert_eq!(tested, 3);
        }
    }

    #[test]
    fn cl03_rejects_bad_join_inputs_and_native_destinations() {
        let text = "
            function select(flag: bool) -> natural {
                start result at 10
                if flag { set result to 1000 }
                return result
            }
            function main() -> natural { return select(false) }
        ";
        let parsed = [crate::parser::parse(crate::lexer::lex(text).unwrap(), text.len()).unwrap()];
        let imports = [HashMap::new()];
        let project =
            crate::project::AdmittedProject::untrusted_fixture(&parsed, &imports).unwrap();
        let checked = crate::check::check(&project).unwrap();
        let native = checked.native().unwrap();
        let admitted = council::public::admit(&native).unwrap();
        let ir = shaper::Functions::lower(&admitted).unwrap();
        let verified = council::public::replay_program(admitted.subject()).unwrap();

        let (entry, modules, mut functions, refinements): (
            usize,
            Vec<Module>,
            Vec<Function>,
            Vec<NumRefinement>,
        ) = serde_json::from_slice(admitted.subject()).unwrap();
        let Exit::Join { joins, .. } = &mut functions[0].body.exit else {
            panic!("expected shared continuation");
        };
        joins[0].incoming.swap(0, 1);
        let forged = serde_json::to_vec(&(entry, modules, functions, refinements)).unwrap();
        assert!(council::public::replay_program(&forged).is_err());

        for windows in [false, true] {
            let compiled = ir.compile(windows).unwrap();
            verify_module(&compiled.code, windows, &verified, &compiled.functions).unwrap();
            let layout = compiled
                .functions
                .iter()
                .find(|f| f.id == verified.functions()[0].id)
                .unwrap();
            let start = layout.offset as usize;
            let function = &compiled.code[start..start + layout.size as usize];
            let mut jumps = Vec::new();
            let mut pc = 0;
            while pc < function.len() {
                let (inst, len) =
                    decode_inst(function, pc, layout.offset, compiled.code.len(), windows).unwrap();
                if let Inst::Jmp(target) = inst {
                    jumps.push((pc, target));
                }
                pc += len;
            }
            let [(first, destination), (_, second_destination), (_, epilogue)] = jumps.as_slice()
            else {
                panic!("expected two continuation edges and the return edge");
            };
            assert_eq!(destination, second_destination);
            let mut changed = compiled.code.clone();
            let displacement = u32::try_from(epilogue - (first + 5)).unwrap();
            changed[start + first + 1..start + first + 5]
                .copy_from_slice(&displacement.to_le_bytes());
            assert!(verify_module(&changed, windows, &verified, &compiled.functions).is_err());
        }
    }

    #[test]
    fn cl02_replay_checks_binding_versions_contracts_and_snapshot_storage() {
        use crate::check::native::BindingTransition::{Declare, Set};
        let ty = Signature::Num(NumFamily::Natural);
        let refinements = [NumRefinement {
            id: 1,
            module: 0,
            family: NumFamily::Natural,
            conditions: vec![(Comparison::LessEqual, 255), (Comparison::Unequal, 42)],
        }];
        let add = |a, b| Expr::Binary(Arithmetic::Add, Box::new(a), Box::new(b));
        let limit = Signature::Refined(NumFamily::Natural, 1);
        let mut functions = [
            Function {
                id: 10,
                module: 0,
                exported: false,
                parameters: vec![(11, limit)],
                result: ty,
                body: Block {
                    bindings: vec![
                        (12, Expr::Local(11)),
                        (13, Expr::Local(12)),
                        (14, add(Expr::Local(12), Expr::Constant(1))),
                    ],
                    transitions: [
                        (
                            12,
                            Declare {
                                writable: true,
                                annotation: Some(ty),
                            },
                        ),
                        (
                            14,
                            Set {
                                binding: 12,
                                previous: 12,
                            },
                        ),
                    ]
                    .into(),
                    exit: Exit::Return(add(Expr::Local(14), Expr::Local(13))),
                },
            },
            Function {
                id: 20,
                module: 0,
                exported: false,
                parameters: vec![],
                result: ty,
                body: Block {
                    bindings: vec![],
                    transitions: Default::default(),
                    exit: Exit::Return(Expr::Call(10, CallKind::Local, vec![Expr::Constant(0)])),
                },
            },
        ];
        let replay = |functions: &[Function]| {
            let bytes =
                serde_json::to_vec(&(20, [Module { imports: vec![] }], functions, &refinements))
                    .unwrap();
            council::public::replay_program(&bytes)
        };
        let verified = replay(&functions).unwrap();
        assert_eq!(verified.result().number().unwrap().0, 1);
        assert_eq!(verified.return_bounds()[&10], Bounds::new(1, 511).unwrap());
        let ir = shaper::Functions::lower_verified(&verified).unwrap();
        for windows in [false, true] {
            let compiled = ir.compile(windows).unwrap();
            verify_module(&compiled.code, windows, &verified, &compiled.functions).unwrap();
            let layout = &compiled.functions[1];
            let start = layout.offset as usize;
            let mut pc = start;
            let mut loads = Vec::new();
            while pc < start + layout.size as usize {
                let end = start + layout.size as usize;
                let (inst, len) = decode_inst(
                    &compiled.code[start..end],
                    pc - start,
                    layout.offset,
                    compiled.code.len(),
                    windows,
                )
                .unwrap();
                if let Inst::LoadRep(_, rep, displacement) = inst {
                    loads.push((pc, len, rep, displacement));
                }
                pc += len;
            }
            // Replace the snapshot byte load with an overlapping slot read.
            // Only the original program is ever eligible for execution.
            let &(pc, len, _, snapshot) = loads
                .iter()
                .rev()
                .find(|&&(_, _, rep, _)| rep == IntRep::U8)
                .unwrap();
            let &(_, _, _, next) = loads
                .iter()
                .find(|&&(_, _, rep, _)| rep == IntRep::U16)
                .unwrap();
            assert_ne!(snapshot, next);
            let mut changed = compiled.code.clone();
            assert_eq!(changed[pc + len - 1], snapshot as u8);
            changed[pc + len - 1] = next as u8;
            assert!(verify_module(&changed, windows, &verified, &compiled.functions).is_err());
        }

        functions[0].body.transitions.insert(
            12,
            Declare {
                writable: false,
                annotation: Some(ty),
            },
        );
        assert!(replay(&functions)
            .err()
            .unwrap()
            .contains("mutable binding"));
        functions[0].body.transitions.insert(
            12,
            Declare {
                writable: true,
                annotation: Some(limit),
            },
        );
        assert!(replay(&functions)
            .err()
            .unwrap()
            .contains("binding refinement"));
        functions[0].body.transitions.insert(
            12,
            Declare {
                writable: true,
                annotation: Some(ty),
            },
        );
        functions[0].body.exit = Exit::Return(add(Expr::Local(14), Expr::Local(12)));
        assert!(replay(&functions)
            .err()
            .unwrap()
            .contains("superseded public local"));

        let body = &mut functions[0].body;
        body.bindings.truncate(1);
        body.transitions.remove(&14);
        body.exit = Exit::If {
            local: 12,
            comparison: Comparison::Unequal,
            bound: 0,
            yes: Box::new(Block {
                bindings: vec![(14, Expr::Constant(0))],
                transitions: [(
                    14,
                    Set {
                        binding: 12,
                        previous: 12,
                    },
                )]
                .into(),
                exit: Exit::Return(Expr::Binary(
                    Arithmetic::Divide,
                    Box::new(Expr::Constant(100)),
                    Box::new(Expr::Local(14)),
                )),
            }),
            no: Box::new(Block {
                bindings: vec![],
                transitions: Default::default(),
                exit: Exit::Return(Expr::Constant(1)),
            }),
        };
        assert!(replay(&functions)
            .err()
            .unwrap()
            .contains("cannot prove public arithmetic"));
    }

    #[test]
    fn universal_correspondence_rejects_single_result_preserving_and_abi_mutations() {
        let refinements = vec![NumRefinement {
            id: 1,
            module: 0,
            family: NumFamily::Natural,
            conditions: vec![(Comparison::LessEqual, 65534)],
        }];
        let functions = vec![
            Function {
                id: 10,
                module: 0,
                exported: false,
                parameters: vec![(11, Signature::Refined(NumFamily::Natural, 1))],
                result: Signature::Num(NumFamily::Natural),
                body: Block {
                    transitions: Default::default(),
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
                result: Signature::Num(NumFamily::Natural),
                body: Block {
                    transitions: Default::default(),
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

            // 1. Single-result-preserving mutation: replace `increment(n)` with `MOV EAX, 42; RET`.
            let mut mutated_code = code[..layouts[1].offset as usize].to_vec();
            mutated_code.extend([0xb8, 42, 0, 0, 0, 0xc3]);
            let mut mutated_layouts = layouts.clone();
            mutated_layouts[1].size = 6;
            mutated_layouts[1].frame_size = 0;
            let err = verify_module(&mutated_code, windows, &verified, &mutated_layouts)
                .expect_err("must reject single-result-preserving constant replacement");
            assert!(err.contains("disagrees"), "unexpected error: {err}");

            // 2. Arithmetic operator mutation (ADD 48 01 C8 -> SUB 48 29 C8).
            let mut op_mut = code.clone();
            let pos = op_mut
                .windows(3)
                .position(|w| w == [0x48, 0x01, 0xc8])
                .expect("ADD64 instruction");
            op_mut[pos + 1] = 0x29;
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

            // 4. Cross-ABI check.
            assert!(verify_module(&code, !windows, &verified, &layouts).is_err());

            // 5. Trailing dead instruction.
            let mut trailing = code.clone();
            trailing.push(0xc3);
            assert!(verify_module(&trailing, windows, &verified, &layouts).is_err());

            // 6. Corrupted CALL target (self-recursion in main).
            let mut call_mut = code.clone();
            let call_pos = call_mut[..layouts[0].size as usize]
                .iter()
                .position(|&b| b == 0xe8)
                .expect("CALL rel32 in main");
            let self_rel = -((call_pos as i32) + 5);
            call_mut[call_pos + 1..call_pos + 5].copy_from_slice(&self_rel.to_le_bytes());
            assert!(verify_module(&call_mut, windows, &verified, &layouts).is_err());

            // 7. Fabricated insufficient parameter representation (U8 for 0..=65534).
            let mut bad_rep = layouts.clone();
            bad_rep[1].param_reps[0] = Some(IntRep::U8);
            assert!(verify_module(&code, windows, &verified, &bad_rep).is_err());
        }
    }

    #[test]
    fn validates_cl01_widening_signed_euclidean_and_seven_arg_stack_abi() {
        let make_program = || {
            let refinements = vec![
                NumRefinement {
                    id: 1,
                    module: 0,
                    family: NumFamily::Natural,
                    conditions: vec![(Comparison::LessEqual, 65535)], // Amount: U16
                },
                NumRefinement {
                    id: 2,
                    module: 0,
                    family: NumFamily::Integer,
                    conditions: vec![
                        (Comparison::GreaterEqual, -100),
                        (Comparison::LessEqual, 100),
                    ], // SignedDividend: I8
                },
                NumRefinement {
                    id: 3,
                    module: 0,
                    family: NumFamily::Integer,
                    conditions: vec![(Comparison::GreaterEqual, -10), (Comparison::LessEqual, -1)], // NegDivisor: I8
                },
                NumRefinement {
                    id: 4,
                    module: 0,
                    family: NumFamily::Natural,
                    conditions: vec![(Comparison::LessEqual, 1000)], // Small: U16
                },
            ];
            let sum7_expr = (41usize..=47)
                .map(Expr::Local)
                .reduce(|acc, e| Expr::Binary(Arithmetic::Add, Box::new(acc), Box::new(e)))
                .unwrap();
            let functions = vec![
                // average(a: Amount, b: Amount) -> Amount { return (a + b) / 2 }
                // Intermediate sum a+b reaches 131070 (U32), final result fits U16!
                Function {
                    id: 10,
                    module: 0,
                    exported: false,
                    parameters: vec![
                        (11, Signature::Refined(NumFamily::Natural, 1)),
                        (12, Signature::Refined(NumFamily::Natural, 1)),
                    ],
                    result: Signature::Refined(NumFamily::Natural, 1),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Binary(
                            Arithmetic::Divide,
                            Box::new(Expr::Binary(
                                Arithmetic::Add,
                                Box::new(Expr::Local(11)),
                                Box::new(Expr::Local(12)),
                            )),
                            Box::new(Expr::Constant(2)),
                        )),
                    },
                },
                // euclid_div(a: SignedDividend, b: NegDivisor) -> integer { return a / b }
                Function {
                    id: 20,
                    module: 0,
                    exported: false,
                    parameters: vec![
                        (21, Signature::Refined(NumFamily::Integer, 2)),
                        (22, Signature::Refined(NumFamily::Integer, 3)),
                    ],
                    result: Signature::Num(NumFamily::Integer),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Binary(
                            Arithmetic::Divide,
                            Box::new(Expr::Local(21)),
                            Box::new(Expr::Local(22)),
                        )),
                    },
                },
                // euclid_rem(a: SignedDividend, b: NegDivisor) -> integer { return a % b }
                Function {
                    id: 30,
                    module: 0,
                    exported: false,
                    parameters: vec![
                        (31, Signature::Refined(NumFamily::Integer, 2)),
                        (32, Signature::Refined(NumFamily::Integer, 3)),
                    ],
                    result: Signature::Num(NumFamily::Integer),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Binary(
                            Arithmetic::Remainder,
                            Box::new(Expr::Local(31)),
                            Box::new(Expr::Local(32)),
                        )),
                    },
                },
                // sum7(a..g: Small) -> natural
                Function {
                    id: 40,
                    module: 0,
                    exported: false,
                    parameters: (41..=47)
                        .map(|id| (id, Signature::Refined(NumFamily::Natural, 4)))
                        .collect(),
                    result: Signature::Num(NumFamily::Natural),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(sum7_expr),
                    },
                },
                // main() -> integer
                Function {
                    id: 50,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Num(NumFamily::Integer),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![
                            (
                                51,
                                Expr::Call(
                                    10,
                                    CallKind::Local,
                                    vec![Expr::Constant(65535), Expr::Constant(65535)],
                                ),
                            ),
                            (
                                52,
                                Expr::Call(
                                    40,
                                    CallKind::Local,
                                    (1..=7).map(Expr::Constant).collect(),
                                ),
                            ),
                            (
                                53,
                                Expr::Call(
                                    30,
                                    CallKind::Local,
                                    vec![Expr::Constant(-7), Expr::Constant(-3)],
                                ),
                            ),
                        ],
                        exit: Exit::Return(Expr::Binary(
                            Arithmetic::Add,
                            Box::new(Expr::Call(
                                20,
                                CallKind::Local,
                                vec![Expr::Constant(-7), Expr::Constant(-3)],
                            )),
                            Box::new(Expr::Local(53)),
                        )),
                    },
                },
            ];
            (50usize, functions, refinements)
        };

        for windows in [false, true] {
            let (entry, functions, refinements) = make_program();
            let (verified, ir, code, layouts) =
                compile_and_admit(entry, functions, refinements, windows);
            assert_eq!(layouts.len(), 5);
            verify_module(&code, windows, &verified, &layouts).unwrap();
            // (-7).div_euclid(-3) = 3, (-7).rem_euclid(-3) = 2 => 3 + 2 = 5!
            assert_eq!(ir.closed_result().unwrap(), Some(5));

            // Adversarial CL-01 mutation: replace MOVSX I8 (48 0F BE) with MOVZX U8 (0F B6)
            // inside `euclid_div` — Council MUST reject wrong sign extension!
            let div_start = layouts[2].offset as usize;
            let div_end = div_start + layouts[2].size as usize;
            let pos = code[div_start..div_end]
                .windows(3)
                .position(|w| w == [0x48, 0x0f, 0xbe])
                .expect("MOVSX I8 in euclid_div");
            let mut bad_ext = code.clone();
            // Replace `48 0f be` with `44 0f b6` or corrupt extension — even simpler:
            // change `0f be` (MOVSX) to `0f b6` (MOVZX) in-place? Note `48 0f b6` is unsupported,
            // so test replacing `48 0f be <modrm> 24 <d>` with `0f b6 <modrm> 24 <d>` (1 byte shorter).
            bad_ext.remove(div_start + pos);
            bad_ext[div_start + pos + 1] = 0xb6;
            let mut bad_layouts = layouts.clone();
            bad_layouts[2].size -= 1;
            for l in &mut bad_layouts[3..] {
                l.offset -= 1;
            }
            assert!(verify_module(&bad_ext, windows, &verified, &bad_layouts).is_err());
        }

        // Native execution differential test on host x86-64:
        #[cfg(all(target_arch = "x86_64", any(windows, target_os = "linux")))]
        {
            let (entry, functions, refinements) = make_program();
            let (verified, ir, code, layouts) =
                compile_and_admit(entry, functions, refinements, cfg!(windows));
            verify_module(&code, cfg!(windows), &verified, &layouts).unwrap();
            let exec = map_executable(&code);
            let func_offset = |idx: usize| -> usize { layouts[idx].offset as usize };

            // 1. Intermediate widening: average(65535, 65535) == 65535 (sum = 131070 > u16::MAX)
            let avg_fn: extern "C" fn(u64, u64) -> u64 =
                unsafe { std::mem::transmute(exec.ptr.add(func_offset(1))) };
            for (a, b) in [
                (0, 0),
                (1, 2),
                (65535, 65535),
                (65534, 65535),
                (40000, 50000),
            ] {
                assert_eq!(
                    i128::from(avg_fn(a, b)),
                    ir.eval(layouts[1].id, &[i128::from(a), i128::from(b)])
                        .unwrap()
                );
            }

            // 2. Exhaustive signed Euclidean div & rem across -100..=100 x -10..=-1!
            let div_fn: extern "C" fn(i64, i64) -> i64 =
                unsafe { std::mem::transmute(exec.ptr.add(func_offset(2))) };
            let rem_fn: extern "C" fn(i64, i64) -> i64 =
                unsafe { std::mem::transmute(exec.ptr.add(func_offset(3))) };
            for a in -100i64..=100 {
                for b in -10i64..=-1 {
                    let q = div_fn(a, b);
                    let r = rem_fn(a, b);
                    assert_eq!(q, a.div_euclid(b), "div_euclid({a}, {b})");
                    assert_eq!(r, a.rem_euclid(b), "rem_euclid({a}, {b})");
                    assert_eq!(b * q + r, a);
                    assert!(r >= 0 && r < b.abs());
                }
            }

            // 3. 7-argument stack ABI test
            let sum7_fn: extern "C" fn(u64, u64, u64, u64, u64, u64, u64) -> u64 =
                unsafe { std::mem::transmute(exec.ptr.add(func_offset(4))) };
            let got = sum7_fn(100, 200, 300, 400, 500, 600, 700);
            assert_eq!(got, 2800);
            drop(exec);
        }
    }

    #[test]
    fn mr029_byte_register_decoding_rejects_legacy_high_bytes_and_enforces_abi() {
        // Direct decoder tests for 8-bit stores `[RSP+8]` (ModRM = 0x44 | (reg<<3), SIB = 0x24, disp8 = 0x08).
        for windows in [false, true] {
            // Without REX (0x88): AL(0), CL(1), DL(2) succeed on both platforms.
            for (reg_bits, expected) in [(0, AbiReg::Rax), (1, AbiReg::Rcx), (2, AbiReg::Rdx)] {
                let bytes = [0x88, 0x44 | (reg_bits << 3), 0x24, 0x08];
                let (inst, len) = decode_inst(&bytes, 0, 0, bytes.len(), windows).unwrap();
                assert_eq!(len, 4);
                assert_eq!(inst, Inst::StoreRep(expected, Width::Byte, 8));
            }
            // Without REX (0x88): BL(3) and legacy high-byte AH(4), CH(5), DH(6), BH(7) MUST fail!
            for reg_bits in 3u8..=7 {
                let bytes = [0x88, 0x44 | (reg_bits << 3), 0x24, 0x08];
                let err = decode_inst(&bytes, 0, 0, bytes.len(), windows).unwrap_err();
                if reg_bits >= 4 {
                    assert!(
                        err.contains("high-byte"),
                        "expected high-byte rejection for reg_bits={reg_bits}: {err}"
                    );
                }
            }
            // With REX 0x40 (0x40 0x88): SIL(6) and DIL(7) succeed on Linux SysV, fail on Windows x64.
            for (reg_bits, expected) in [(6, AbiReg::Rsi), (7, AbiReg::Rdi)] {
                let bytes = [0x40, 0x88, 0x44 | (reg_bits << 3), 0x24, 0x08];
                let res = decode_inst(&bytes, 0, 0, bytes.len(), windows);
                if windows {
                    assert!(
                        res.is_err(),
                        "Windows must reject callee-saved {expected:?}"
                    );
                } else {
                    assert_eq!(res.unwrap(), (Inst::StoreRep(expected, Width::Byte, 8), 5));
                }
            }
            // With REX 0x40: BL(3), SPL(4), BPL(5) MUST fail on both platforms.
            for reg_bits in [3u8, 4, 5] {
                let bytes = [0x40, 0x88, 0x44 | (reg_bits << 3), 0x24, 0x08];
                assert!(decode_inst(&bytes, 0, 0, bytes.len(), windows).is_err());
            }
            // With REX.R 0x44 (0x44 0x88): R8B(0) and R9B(1) succeed on both; R10B..R15B fail.
            for (reg_bits, expected) in [(0, AbiReg::R8), (1, AbiReg::R9)] {
                let bytes = [0x44, 0x88, 0x44 | (reg_bits << 3), 0x24, 0x08];
                assert_eq!(
                    decode_inst(&bytes, 0, 0, bytes.len(), windows).unwrap(),
                    (Inst::StoreRep(expected, Width::Byte, 8), 5)
                );
            }
            for reg_bits in 2u8..=7 {
                let bytes = [0x44, 0x88, 0x44 | (reg_bits << 3), 0x24, 0x08];
                assert!(decode_inst(&bytes, 0, 0, bytes.len(), windows).is_err());
            }
        }

        // Translation-validation regression on Linux SysV: strip 0x40 REX from
        // `MOV [RSP+d], DIL` (turning it into `MOV [RSP+d], BH`) and verify Council rejects it.
        let refinements = vec![NumRefinement {
            id: 1,
            module: 0,
            family: NumFamily::Natural,
            conditions: vec![(Comparison::LessEqual, 100)], // U8 -> DIL/SIL on Linux
        }];
        let functions = vec![
            Function {
                id: 10,
                module: 0,
                exported: false,
                parameters: vec![
                    (11, Signature::Refined(NumFamily::Natural, 1)),
                    (12, Signature::Refined(NumFamily::Natural, 1)),
                ],
                result: Signature::Num(NumFamily::Natural),
                body: Block {
                    transitions: Default::default(),
                    bindings: vec![],
                    exit: Exit::Return(Expr::Binary(
                        Arithmetic::Add,
                        Box::new(Expr::Local(11)),
                        Box::new(Expr::Local(12)),
                    )),
                },
            },
            Function {
                id: 20,
                module: 0,
                exported: false,
                parameters: vec![],
                result: Signature::Num(NumFamily::Natural),
                body: Block {
                    transitions: Default::default(),
                    bindings: vec![],
                    exit: Exit::Return(Expr::Call(
                        10,
                        CallKind::Local,
                        vec![Expr::Constant(10), Expr::Constant(20)],
                    )),
                },
            },
        ];
        let (verified, _ir, code, layouts) = compile_and_admit(20, functions, refinements, false);
        assert!(verify_module(&code, false, &verified, &layouts).is_ok());

        // Locate `40 88 7c 24` (MOV [RSP+d], DIL) inside helper function (layouts[1]).
        let start = layouts[1].offset as usize;
        let end = start + layouts[1].size as usize;
        let rel_pos = code[start..end]
            .windows(4)
            .position(|w| w == [0x40, 0x88, 0x7c, 0x24])
            .expect("REX-prefixed DIL store on Linux SysV");
        let mut mutated = code.clone();
        mutated.remove(start + rel_pos); // Strip 0x40 -> `88 7c 24` (BH)!
        let mut bad_layouts = layouts.clone();
        bad_layouts[1].size -= 1;
        let err = verify_module(&mutated, false, &verified, &bad_layouts).unwrap_err();
        assert!(
            err.contains("high-byte"),
            "Council must reject stripped REX byte store as high-byte register: {err}"
        );
    }

    #[test]
    fn mr030_mr031_mr032_comparison_path_bounds_and_explicit_constants() {
        // 1. MR-031: Guarded division whose safety depends on branch-narrowed bounds
        //    (both direct `if d != 0` and aliased `bind alias to n; if alias != 0 { 100 / n }`)
        //    plus MR-030: unsigned `integer` [0, u64::MAX] compared with [0, 100],
        //    negative `integer` [-100, -1] compared with nonnegative `integer` [0, 1000] (U16),
        //    plus MR-032: boundary 64-bit constants (-1, i64::MIN, i64::MAX+1, u64::MAX).
        let make_program = || {
            let refinements = vec![
                NumRefinement {
                    id: 1,
                    module: 0,
                    family: NumFamily::Natural,
                    conditions: vec![(Comparison::LessEqual, 65535)], // Word (includes 0)
                },
                NumRefinement {
                    id: 2,
                    module: 0,
                    family: NumFamily::Integer,
                    conditions: vec![
                        (Comparison::GreaterEqual, -100),
                        (Comparison::LessEqual, 100),
                    ], // SignedRange (includes 0)
                },
                NumRefinement {
                    id: 3,
                    module: 0,
                    family: NumFamily::Integer,
                    conditions: vec![
                        (Comparison::GreaterEqual, 0),
                        (Comparison::LessEqual, i128::from(u64::MAX)),
                    ], // BigInt (nonnegative integer stored as U64)
                },
                NumRefinement {
                    id: 4,
                    module: 0,
                    family: NumFamily::Integer,
                    conditions: vec![(Comparison::GreaterEqual, 0), (Comparison::LessEqual, 1000)], // SmallNonNegInt (stored as U16, fits I64)
                },
            ];
            let functions = vec![
                // MR-031: safe_div(n: Word) -> natural { bind d to n; if d != 0 { return 100 / d } else { return 0 } }
                Function {
                    id: 10,
                    module: 0,
                    exported: false,
                    parameters: vec![(11, Signature::Refined(NumFamily::Natural, 1))],
                    result: Signature::Num(NumFamily::Natural),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![(12, Expr::Local(11))],
                        exit: Exit::If {
                            local: 12,
                            comparison: Comparison::Unequal,
                            bound: 0,
                            yes: Box::new(Block {
                                transitions: Default::default(),
                                bindings: vec![],
                                exit: Exit::Return(Expr::Binary(
                                    Arithmetic::Divide,
                                    Box::new(Expr::Constant(100)),
                                    Box::new(Expr::Local(12)),
                                )),
                            }),
                            no: Box::new(Block {
                                transitions: Default::default(),
                                bindings: vec![],
                                exit: Exit::Return(Expr::Constant(0)),
                            }),
                        },
                    },
                },
                // MR-031: safe_sdiv(x: SignedRange) -> integer { if x >= 1 { return -100 / x } else { if x <= -1 { return -100 / x } else { return 0 } } }
                Function {
                    id: 20,
                    module: 0,
                    exported: false,
                    parameters: vec![(21, Signature::Refined(NumFamily::Integer, 2))],
                    result: Signature::Num(NumFamily::Integer),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::If {
                            local: 21,
                            comparison: Comparison::GreaterEqual,
                            bound: 1,
                            yes: Box::new(Block {
                                transitions: Default::default(),
                                bindings: vec![],
                                exit: Exit::Return(Expr::Binary(
                                    Arithmetic::Divide,
                                    Box::new(Expr::Constant(-100)),
                                    Box::new(Expr::Local(21)),
                                )),
                            }),
                            no: Box::new(Block {
                                transitions: Default::default(),
                                bindings: vec![],
                                exit: Exit::If {
                                    local: 21,
                                    comparison: Comparison::LessEqual,
                                    bound: -1,
                                    yes: Box::new(Block {
                                        transitions: Default::default(),
                                        bindings: vec![],
                                        exit: Exit::Return(Expr::Binary(
                                            Arithmetic::Divide,
                                            Box::new(Expr::Constant(-100)),
                                            Box::new(Expr::Local(21)),
                                        )),
                                    }),
                                    no: Box::new(Block {
                                        transitions: Default::default(),
                                        bindings: vec![],
                                        exit: Exit::Return(Expr::Constant(0)),
                                    }),
                                },
                            }),
                        },
                    },
                },
                // MR-030 + MR-032: cmp_big(a: BigInt) -> bool { return a >= 9223372036854775808 }
                Function {
                    id: 30,
                    module: 0,
                    exported: false,
                    parameters: vec![(31, Signature::Refined(NumFamily::Integer, 3))],
                    result: Signature::Bool,
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Compare(
                            Comparison::GreaterEqual,
                            Box::new(Expr::Local(31)),
                            Box::new(Expr::Constant(i128::from(i64::MAX) + 1)),
                        )),
                    },
                },
                // MR-030: cmp_mixed_storage(a: SignedRange, b: SmallNonNegInt) -> bool { return a < b }
                Function {
                    id: 40,
                    module: 0,
                    exported: false,
                    parameters: vec![
                        (41, Signature::Refined(NumFamily::Integer, 2)),
                        (42, Signature::Refined(NumFamily::Integer, 4)),
                    ],
                    result: Signature::Bool,
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Compare(
                            Comparison::Less,
                            Box::new(Expr::Local(41)),
                            Box::new(Expr::Local(42)),
                        )),
                    },
                },
                // MR-032: exact boundary constants in the same module without cross-contamination:
                // ret_u64_max() -> natural { return u64::MAX }
                Function {
                    id: 50,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Num(NumFamily::Natural),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Constant(i128::from(u64::MAX))),
                    },
                },
                // ret_i64_min() -> integer { return i64::MIN }
                Function {
                    id: 60,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Num(NumFamily::Integer),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Constant(i128::from(i64::MIN))),
                    },
                },
                // main() -> natural { bind _a to safe_div(5); bind _b to safe_sdiv(-7); ... return 1 }
                Function {
                    id: 70,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Num(NumFamily::Natural),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![
                            (71, Expr::Call(10, CallKind::Local, vec![Expr::Constant(5)])),
                            (
                                72,
                                Expr::Call(20, CallKind::Local, vec![Expr::Constant(-7)]),
                            ),
                            (
                                73,
                                Expr::Call(
                                    30,
                                    CallKind::Local,
                                    vec![Expr::Constant(i128::from(u64::MAX))],
                                ),
                            ),
                            (
                                74,
                                Expr::Call(
                                    40,
                                    CallKind::Local,
                                    vec![Expr::Constant(-1), Expr::Constant(5)],
                                ),
                            ),
                            (75, Expr::Call(50, CallKind::Local, vec![])),
                            (76, Expr::Call(60, CallKind::Local, vec![])),
                        ],
                        exit: Exit::Return(Expr::Local(71)),
                    },
                },
            ];
            (70usize, functions, refinements)
        };

        for windows in [false, true] {
            let (entry, functions, refinements) = make_program();
            let (verified, _ir, code, layouts) =
                compile_and_admit(entry, functions, refinements, windows);
            assert_eq!(verified.result().number().unwrap().0, 20);
            assert!(
                verify_module(&code, windows, &verified, &layouts).is_ok(),
                "MR-030/031/032 positive validation failed on windows={windows}"
            );

            // MR-030 negative: flipping unsigned SETAE (0x93) -> signed SETGE (0x9d)
            // in cmp_big (which compares against 2^63 > i64::MAX) MUST be rejected!
            let cmp_big_layout = layouts.iter().find(|l| l.id == 30).unwrap();
            let s = cmp_big_layout.offset as usize;
            let e = s + cmp_big_layout.size as usize;
            let pos = code[s..e]
                .windows(5)
                .position(|w| w == [0x48, 0x39, 0xc8, 0x0f, 0x93])
                .expect("unsigned CMP+SETAE in cmp_big");
            let mut bad_cc = code.clone();
            bad_cc[s + pos + 4] = 0x9d; // SETGE (signed)
            assert!(verify_module(&bad_cc, windows, &verified, &layouts).is_err());

            // MR-030 negative: flipping signed SETL (0x9c) -> unsigned SETB (0x92)
            // in cmp_mixed_storage (which compares [-100,100] < [0,1000]) MUST be rejected!
            let cmp_mix_layout = layouts.iter().find(|l| l.id == 40).unwrap();
            let s = cmp_mix_layout.offset as usize;
            let e = s + cmp_mix_layout.size as usize;
            let pos = code[s..e]
                .windows(5)
                .position(|w| w == [0x48, 0x39, 0xc8, 0x0f, 0x9c])
                .expect("signed CMP+SETL in cmp_mixed_storage");
            let mut bad_mix = code.clone();
            bad_mix[s + pos + 4] = 0x92; // SETB (unsigned)
            assert!(verify_module(&bad_mix, windows, &verified, &layouts).is_err());

            // MR-032 negative: changing ret_u64_max's return_rep from U64 to I64 MUST fail.
            let mut bad_layouts = layouts.clone();
            let u64_idx = bad_layouts.iter().position(|l| l.id == 50).unwrap();
            bad_layouts[u64_idx].return_rep = Some(IntRep::I64);
            assert!(verify_module(&code, windows, &verified, &bad_layouts).is_err());
        }

        // MR-030 negative: cross-sign equality/inequality/ordering between [-10, -1]
        // and [0, u64::MAX] must be rejected in BOTH Expr::Compare and Exit::If!
        for cmp in [
            Comparison::Equal,
            Comparison::Unequal,
            Comparison::Less,
            Comparison::LessEqual,
            Comparison::Greater,
            Comparison::GreaterEqual,
        ] {
            let refinements = vec![
                NumRefinement {
                    id: 1,
                    module: 0,
                    family: NumFamily::Integer,
                    conditions: vec![(Comparison::GreaterEqual, -10), (Comparison::LessEqual, -1)],
                },
                NumRefinement {
                    id: 2,
                    module: 0,
                    family: NumFamily::Integer,
                    conditions: vec![
                        (Comparison::GreaterEqual, 0),
                        (Comparison::LessEqual, i128::from(u64::MAX)),
                    ],
                },
            ];
            let functions = vec![
                Function {
                    id: 10,
                    module: 0,
                    exported: false,
                    parameters: vec![
                        (11, Signature::Refined(NumFamily::Integer, 1)),
                        (12, Signature::Refined(NumFamily::Integer, 2)),
                    ],
                    result: Signature::Bool,
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Compare(
                            cmp,
                            Box::new(Expr::Local(11)),
                            Box::new(Expr::Local(12)),
                        )),
                    },
                },
                Function {
                    id: 20,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Num(NumFamily::Natural),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Constant(0)),
                    },
                },
            ];
            let bytes = crate::council::public::encode(
                20,
                &[Module { imports: vec![] }],
                &functions,
                &refinements,
            )
            .unwrap();
            let err = crate::council::public::replay(&bytes)
                .expect_err("cross-sign comparison must be rejected");
            assert!(
                err.contains("common 64-bit"),
                "unexpected error for {cmp:?}: {err}"
            );

            // Also test specialized direct guard Exit::If (e.g. `if big == -1 { ... }`).
            let guard_functions = vec![
                Function {
                    id: 10,
                    module: 0,
                    exported: false,
                    parameters: vec![(11, Signature::Refined(NumFamily::Integer, 2))],
                    result: Signature::Num(NumFamily::Natural),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::If {
                            local: 11,
                            comparison: cmp,
                            bound: -1,
                            yes: Box::new(Block {
                                transitions: Default::default(),
                                bindings: vec![],
                                exit: Exit::Return(Expr::Constant(1)),
                            }),
                            no: Box::new(Block {
                                transitions: Default::default(),
                                bindings: vec![],
                                exit: Exit::Return(Expr::Constant(0)),
                            }),
                        },
                    },
                },
                Function {
                    id: 20,
                    module: 0,
                    exported: false,
                    parameters: vec![],
                    result: Signature::Num(NumFamily::Natural),
                    body: Block {
                        transitions: Default::default(),
                        bindings: vec![],
                        exit: Exit::Return(Expr::Constant(0)),
                    },
                },
            ];
            let guard_bytes = crate::council::public::encode(
                20,
                &[Module { imports: vec![] }],
                &guard_functions,
                &refinements,
            )
            .unwrap();
            let guard_err = crate::council::public::replay(&guard_bytes)
                .expect_err("cross-sign Exit::If guard must be rejected");
            assert!(
                guard_err.contains("common 64-bit"),
                "unexpected guard error for {cmp:?}: {guard_err}"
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
