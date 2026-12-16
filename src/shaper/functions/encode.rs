//! Compile each verified public function into its own ABI-compliant x86-64
//! native function with real CALL/RET instructions, compact inferred 1/2/4/8-byte
//! local storage, 64-bit intermediate widening, and Euclidean division/remainder.
//!
//! Supported targets:
//! - Windows x64 (Microsoft x64 ABI): params in RCX, RDX, R8, R9, then stack
//!   above 32-byte shadow space; RSP 16-byte aligned before CALL.
//! - Linux x86-64 (System V AMD64 ABI): params in RDI, RSI, RDX, RCX, R8, R9,
//!   then stack; RSP 16-byte aligned before CALL.
use super::*;
use std::collections::{BTreeSet, HashMap};

pub(crate) const MAX_CODE_SIZE: usize = 4096;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct FunctionLayout {
    pub(crate) id: usize,
    pub(crate) offset: u32,
    pub(crate) size: u32,
    pub(crate) frame_size: u32,
    pub(crate) param_reps: Vec<Option<IntRep>>,
    pub(crate) return_rep: Option<IntRep>,
}

pub(crate) struct CompiledModule {
    pub(crate) code: Vec<u8>,
    pub(crate) functions: Vec<FunctionLayout>,
}

#[derive(Debug)]
pub(crate) enum EncodeError {
    Capacity(String),
    #[allow(dead_code)]
    Unsupported(&'static str),
    Invalid(String),
}

impl EncodeError {
    fn invalid(reason: &str) -> Self {
        Self::Invalid(reason.into())
    }

    fn code_capacity() -> Self {
        Self::Capacity("public function code exceeds its encoding budget".into())
    }
}

/// Physical 64-bit register encoding (ModRM reg bits + optional REX.R).
#[derive(Clone, Copy)]
struct ParamReg {
    rex_r: bool,
    reg_bits: u8,
}

const REG_RAX: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 0,
};
const REG_RCX: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 1,
};
const REG_RDX: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 2,
};
const REG_RSI: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 6,
};
const REG_RDI: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 7,
};
const REG_R8: ParamReg = ParamReg {
    rex_r: true,
    reg_bits: 0,
};
const REG_R9: ParamReg = ParamReg {
    rex_r: true,
    reg_bits: 1,
};

fn abi_param_regs(abi: TargetAbi) -> &'static [ParamReg] {
    match abi {
        TargetAbi::WindowsX64 => &[REG_RCX, REG_RDX, REG_R8, REG_R9],
        TargetAbi::SystemVAmd64 => &[REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9],
    }
}

impl Function {
    fn max_call_args(&self, abi: TargetAbi) -> Option<usize> {
        let mut max: Option<usize> = None;
        for b in &self.blocks {
            for (_, op) in &b.instructions {
                if let Op::Receive(args, index) = op {
                    let cells = (*args).max(abi.register_param_count()) + index + 1;
                    max = Some(max.unwrap_or_default().max(cells));
                }
                if let Op::Call(_, args) = op {
                    let physical = args
                        .iter()
                        .filter(|r| self.reg_info[r.0].ty != ValueType::Unit)
                        .count();
                    max = Some(max.map_or(physical, |m| m.max(physical)));
                }
            }
        }
        max
    }
}

impl Functions {
    pub(crate) fn compile(&self, windows: bool) -> Result<CompiledModule, EncodeError> {
        self.validate().map_err(EncodeError::Invalid)?;
        let abi = TargetAbi::for_platform(windows);
        let mut code = Vec::new();
        let mut layouts = Vec::with_capacity(self.order.len());
        let mut offsets: HashMap<usize, u32> = HashMap::new();
        let mut call_patches: Vec<(usize, usize)> = Vec::new();

        for &id in &self.order {
            let f = self
                .functions
                .get(&id)
                .ok_or_else(|| EncodeError::invalid("missing function during encoding"))?;
            let Parameters::Public(params) = &f.parameters else {
                return Err(EncodeError::invalid(
                    "non-public function reached public encoding",
                ));
            };
            let start = code.len();
            let layout = FrameLayout::compute(abi, &f.reg_info, f.max_call_args(abi))
                .map_err(EncodeError::Capacity)?;
            let frame_size = layout.frame_size;
            let mut emitter = FunctionEmitter {
                code: &mut code,
                layout,
                epilogue_jumps: Vec::new(),
                call_patches: &mut call_patches,
                budget: 4096,
                block_offsets: HashMap::new(),
                pending: BTreeSet::new(),
                join_patches: Vec::new(),
            };
            emitter.emit_function(f, params)?;
            let size = code.len() - start;
            let offset_u32 = u32::try_from(start)
                .map_err(|_| EncodeError::invalid("invalid function offset"))?;
            let size_u32 =
                u32::try_from(size).map_err(|_| EncodeError::invalid("invalid function size"))?;
            offsets.insert(id, offset_u32);
            layouts.push(FunctionLayout {
                id,
                offset: offset_u32,
                size: size_u32,
                frame_size,
                param_reps: params.iter().map(|&(_, _, r)| r).collect(),
                return_rep: f.result_type.int_rep(),
            });
        }

        // Patch all CALL rel32 sites to their resolved callee entry offsets.
        for (patch_at, callee_id) in call_patches {
            let target = i64::from(
                *offsets
                    .get(&callee_id)
                    .ok_or_else(|| EncodeError::invalid("missing CALL patch target"))?,
            );
            let next_ip = (patch_at + 4) as i64;
            let rel = i32::try_from(target - next_ip)
                .map_err(|_| EncodeError::invalid("invalid CALL displacement"))?;
            code.get_mut(patch_at..patch_at + 4)
                .ok_or_else(|| EncodeError::invalid("invalid CALL patch site"))?
                .copy_from_slice(&rel.to_le_bytes());
        }

        if code.len() < 6 {
            return Err(EncodeError::invalid("truncated encoded public module"));
        }
        Ok(CompiledModule {
            code,
            functions: layouts,
        })
    }
}

struct FunctionEmitter<'a> {
    code: &'a mut Vec<u8>,
    layout: FrameLayout,
    epilogue_jumps: Vec<usize>,
    call_patches: &'a mut Vec<(usize, usize)>,
    budget: usize,
    block_offsets: HashMap<usize, usize>,
    pending: BTreeSet<usize>,
    join_patches: Vec<(usize, usize)>,
}

impl FunctionEmitter<'_> {
    fn emit_function(
        &mut self,
        f: &Function,
        params: &[(usize, Signature, Option<IntRep>)],
    ) -> Result<(), EncodeError> {
        if self.layout.frame_size > 0 {
            self.emit_sub_rsp(self.layout.frame_size);
            self.code.extend([0xc6, 0x04, 0x24, 0x00]); // ProbeFrame
        }
        let param_regs = abi_param_regs(self.layout.abi);
        let value_params = params
            .iter()
            .enumerate()
            .filter(|(_, (_, sig, _))| *sig != Signature::Unit);
        for (physical, (slot, _)) in value_params.enumerate() {
            let dst = self.local_offset(Reg(slot))?;
            let rep = self.local_rep(Reg(slot))?;
            if let Some(&reg) = param_regs.get(physical) {
                self.emit_store_rep(reg, rep, dst);
            } else {
                let src = self
                    .layout
                    .stack_param_offset(physical)
                    .ok_or_else(|| EncodeError::invalid("missing ABI stack parameter slot"))?;
                self.emit_load_rep(REG_RAX, IntRep::U64, src);
                self.emit_store_rep(REG_RAX, rep, dst);
            }
        }
        // Emit CFG starting at entry block.
        self.emit_block(f, f.entry, 0)?;
        while let Some(block) = self.pending.pop_last() {
            self.emit_block(f, block, 0)?;
        }
        for (patch, block) in self.join_patches.drain(..) {
            let target = self
                .block_offsets
                .get(&block)
                .copied()
                .ok_or_else(|| EncodeError::invalid("missing emitted continuation"))?;
            let dist = target
                .checked_sub(patch + 4)
                .and_then(|distance| i32::try_from(distance).ok())
                .ok_or_else(|| EncodeError::invalid("invalid continuation branch patch"))?;
            self.code[patch..patch + 4].copy_from_slice(&dist.to_le_bytes());
        }
        if self.epilogue_jumps.is_empty() {
            if self.code.len() > MAX_CODE_SIZE {
                return Err(EncodeError::code_capacity());
            }
            return Ok(());
        }
        // Patch all returns to the shared epilogue.
        let epilogue = self.code.len();
        for patch_at in std::mem::take(&mut self.epilogue_jumps) {
            let dist = epilogue
                .checked_sub(patch_at + 4)
                .and_then(|distance| u32::try_from(distance).ok())
                .ok_or_else(|| EncodeError::invalid("invalid epilogue patch"))?;
            self.code[patch_at..patch_at + 4].copy_from_slice(&dist.to_le_bytes());
        }
        if self.layout.frame_size > 0 {
            self.emit_add_rsp(self.layout.frame_size);
        }
        self.code.push(0xc3); // RET
        if self.code.len() > MAX_CODE_SIZE {
            return Err(EncodeError::code_capacity());
        }
        Ok(())
    }

    fn local_offset(&self, reg: Reg) -> Result<u32, EncodeError> {
        self.layout
            .local_offset(reg.0)
            .ok_or_else(|| EncodeError::invalid("missing validated machine local slot"))
    }

    fn local_rep(&self, reg: Reg) -> Result<IntRep, EncodeError> {
        self.layout
            .local_rep(reg.0)
            .ok_or_else(|| EncodeError::invalid("missing validated machine local representation"))
    }

    fn emit_block(
        &mut self,
        f: &Function,
        block_idx: usize,
        depth: usize,
    ) -> Result<(), EncodeError> {
        if self
            .block_offsets
            .insert(block_idx, self.code.len())
            .is_some()
        {
            return Err(EncodeError::invalid("duplicate native basic block"));
        }
        self.budget = self
            .budget
            .checked_sub(1)
            .ok_or_else(EncodeError::code_capacity)?;
        if depth > 96 || self.code.len() > MAX_CODE_SIZE {
            return Err(EncodeError::code_capacity());
        }
        let b = f
            .blocks
            .get(block_idx)
            .ok_or_else(|| EncodeError::invalid("missing validated machine block"))?;
        for (dest, op) in &b.instructions {
            self.budget = self
                .budget
                .checked_sub(1)
                .ok_or_else(EncodeError::code_capacity)?;
            if self.code.len() > MAX_CODE_SIZE {
                return Err(EncodeError::code_capacity());
            }
            match op {
                Op::Unit => continue,
                Op::Copy(source) => {
                    if f.reg_info[source.0].ty == ValueType::Unit {
                        continue;
                    }
                    self.emit_load_rep(
                        REG_RAX,
                        self.local_rep(*source)?,
                        self.local_offset(*source)?,
                    );
                }
                Op::Constant(imm) => {
                    let v = imm.value();
                    if v >= 0 && v <= i128::from(u32::MAX) {
                        self.code.push(0xb8); // MOV EAX, imm32 (zero-extends to RAX)
                        self.code.extend((v as u32).to_le_bytes());
                    } else {
                        let bits = if v < 0 { (v as i64) as u64 } else { v as u64 };
                        self.code.extend([0x48, 0xb8]); // MOVABS RAX, imm64
                        self.code.extend(bits.to_le_bytes());
                    }
                }
                Op::Negate(a) => {
                    self.emit_load_rep(REG_RAX, self.local_rep(*a)?, self.local_offset(*a)?);
                    self.code.extend([0x48, 0xf7, 0xd8]); // NEG RAX
                }
                Op::Binary(ar, a, b, _) => {
                    let ra = self.local_rep(*a)?;
                    let rb = self.local_rep(*b)?;
                    self.emit_load_rep(REG_RAX, ra, self.local_offset(*a)?);
                    self.emit_load_rep(REG_RCX, rb, self.local_offset(*b)?);
                    let signed_div = ra.signed() || rb.signed();
                    match ar {
                        Arithmetic::Add => self.code.extend([0x48, 0x01, 0xc8]),
                        Arithmetic::Subtract => self.code.extend([0x48, 0x29, 0xc8]),
                        Arithmetic::Multiply => self.code.extend([0x48, 0x0f, 0xaf, 0xc1]),
                        Arithmetic::Divide if !signed_div => {
                            // XOR EDX, EDX; DIV RCX
                            self.code.extend([0x31, 0xd2, 0x48, 0xf7, 0xf1]);
                        }
                        Arithmetic::Remainder if !signed_div => {
                            // XOR EDX, EDX; DIV RCX; MOV RAX, RDX
                            self.code
                                .extend([0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x48, 0x89, 0xd0]);
                        }
                        Arithmetic::Divide => {
                            // Euclidean signed division:
                            // cqo; idiv rcx; test rdx,rdx; jns +13; test rcx,rcx; js +5;
                            // dec rax; jmp +3; inc rax
                            self.code.extend([
                                0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x85, 0xd2, 0x79, 0x0d, 0x48,
                                0x85, 0xc9, 0x78, 0x05, 0x48, 0xff, 0xc8, 0xeb, 0x03, 0x48, 0xff,
                                0xc0,
                            ]);
                        }
                        Arithmetic::Remainder => {
                            // Euclidean signed remainder:
                            // cqo; idiv rcx; test rdx,rdx; jns +13; test rcx,rcx; js +5;
                            // add rdx,rcx; jmp +3; sub rdx,rcx; mov rax,rdx
                            self.code.extend([
                                0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x85, 0xd2, 0x79, 0x0d, 0x48,
                                0x85, 0xc9, 0x78, 0x05, 0x48, 0x01, 0xca, 0xeb, 0x03, 0x48, 0x29,
                                0xca, 0x48, 0x89, 0xd0,
                            ]);
                        }
                    }
                }
                Op::Compare(cmp, a, b) => {
                    let ra = self.local_rep(*a)?;
                    let rb = self.local_rep(*b)?;
                    self.emit_load_rep(REG_RAX, ra, self.local_offset(*a)?);
                    self.emit_load_rep(REG_RCX, rb, self.local_offset(*b)?);
                    let signed = match (f.reg_info[a.0].ty, f.reg_info[b.0].ty) {
                        (ValueType::Bool, ValueType::Bool) => false,
                        (ValueType::Int(_), ValueType::Int(_)) => {
                            let (Some(ba), Some(bb)) =
                                (f.reg_info[a.0].bounds, f.reg_info[b.0].bounds)
                            else {
                                return Err(EncodeError::invalid(
                                    "missing bounds for machine comparison",
                                ));
                            };
                            match crate::check::native::compare_strategy(ba, bb) {
                                Some(crate::check::native::CompareStrategy::Unsigned64) => false,
                                Some(crate::check::native::CompareStrategy::Signed64) => true,
                                None => {
                                    return Err(EncodeError::invalid(
                                        "comparison operands exceed common 64-bit signed or unsigned range",
                                    ));
                                }
                            }
                        }
                        _ => {
                            return Err(EncodeError::invalid(
                                "incompatible machine comparison operand types",
                            ))
                        }
                    };
                    let cc = match (cmp, signed) {
                        (Comparison::Equal, _) => 0x94,
                        (Comparison::Unequal, _) => 0x95,
                        (Comparison::Less, false) => 0x92,
                        (Comparison::LessEqual, false) => 0x96,
                        (Comparison::Greater, false) => 0x97,
                        (Comparison::GreaterEqual, false) => 0x93,
                        (Comparison::Less, true) => 0x9c,
                        (Comparison::LessEqual, true) => 0x9e,
                        (Comparison::Greater, true) => 0x9f,
                        (Comparison::GreaterEqual, true) => 0x9d,
                    };
                    // CMP RAX, RCX; SETcc AL; MOVZX EAX, AL
                    self.code
                        .extend([0x48, 0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
                }
                Op::Receive(args, index) => {
                    let cell = (*args).max(self.layout.abi.register_param_count()) + index;
                    let off = self
                        .layout
                        .outgoing_arg_offset(cell)
                        .ok_or_else(|| EncodeError::invalid("missing aggregate storage"))?;
                    self.emit_load_rep(REG_RAX, self.local_rep(*dest)?, off);
                }
                Op::Publish(src, index, rep, _) => {
                    let Parameters::Public(params) = &f.parameters else {
                        return Err(EncodeError::invalid("invalid aggregate signature"));
                    };
                    let args = params
                        .iter()
                        .filter(|(_, sig, _)| *sig != Signature::Unit)
                        .count();
                    let cell = args.max(self.layout.abi.register_param_count()) + index;
                    let off = self
                        .layout
                        .stack_param_offset(cell)
                        .ok_or_else(|| EncodeError::invalid("invalid aggregate offset"))?;
                    self.emit_load_rep(REG_RAX, self.local_rep(*src)?, self.local_offset(*src)?);
                    self.emit_store_rep(REG_RAX, *rep, off);
                }
                Op::Call(callee_id, args) => {
                    let args: Vec<Reg> = args
                        .iter()
                        .copied()
                        .filter(|r| f.reg_info[r.0].ty != ValueType::Unit)
                        .collect();
                    let param_regs = abi_param_regs(self.layout.abi);
                    // First store stack arguments (using EAX as scratch before loading reg args).
                    for (i, arg) in args.iter().enumerate().skip(param_regs.len()) {
                        let src = self.local_offset(*arg)?;
                        let rep = self.local_rep(*arg)?;
                        let dst = self.layout.outgoing_arg_offset(i).ok_or_else(|| {
                            EncodeError::invalid("missing validated outgoing call slot")
                        })?;
                        self.emit_load_rep(REG_RAX, rep, src);
                        self.emit_store_rep(REG_RAX, IntRep::U64, dst);
                    }
                    // Then load register arguments directly from local slots.
                    for (i, arg) in args.iter().enumerate().take(param_regs.len()) {
                        let src = self.local_offset(*arg)?;
                        let rep = self.local_rep(*arg)?;
                        self.emit_load_rep(param_regs[i], rep, src);
                    }
                    // Emit CALL rel32 and record patch site.
                    self.code.push(0xe8);
                    let patch_at = self.code.len();
                    self.code.extend([0; 4]);
                    self.call_patches.push((patch_at, *callee_id));
                }
            }
            if f.reg_info[dest.0].ty != ValueType::Unit {
                let dst = self.local_offset(*dest)?;
                let rep = self.local_rep(*dest)?;
                self.emit_store_rep(REG_RAX, rep, dst);
            }
        }
        match b.end {
            End::Enter(header) => {
                self.code.extend([0xe9, 0, 0, 0, 0]);
                self.emit_block(f, header, depth + 1)?;
            }
            End::Backedge(header, ref copies, transfer) => {
                for &(dest, source) in copies {
                    self.emit_load_rep(
                        REG_RAX,
                        self.local_rep(source)?,
                        self.local_offset(source)?,
                    );
                    self.emit_store_rep(REG_RAX, self.local_rep(dest)?, self.local_offset(dest)?);
                }
                if let Some(after) = transfer {
                    self.code.push(0xe9);
                    self.join_patches.push((self.code.len(), after));
                    self.code.extend([0; 4]);
                    return Ok(());
                }
                let target = *self
                    .block_offsets
                    .get(&header)
                    .ok_or_else(|| EncodeError::invalid("missing loop header"))?;
                let displacement = i32::try_from(target as i64 - self.code.len() as i64 - 5)
                    .map_err(|_| EncodeError::invalid("invalid loop displacement"))?;
                self.code.push(0xe9);
                self.code.extend(displacement.to_le_bytes());
            }
            End::Repeat => {
                // Enter the header once. The backedge changes only RIP.
                self.code
                    .extend([0xe9, 0, 0, 0, 0, 0xe9, 0xfb, 0xff, 0xff, 0xff]);
            }
            End::Jump(target) => {
                self.code.push(0xe9);
                let patch = self.code.len();
                self.code.extend([0; 4]);
                self.pending.insert(target);
                self.join_patches.push((patch, target));
            }
            End::DestroyInputAndReturn(_) => {
                return Err(EncodeError::invalid(
                    "protected terminator reached public encoding",
                ))
            }
            End::Return(r) => {
                if f.result_type != ValueType::Unit {
                    self.emit_load_rep(REG_RAX, self.local_rep(r)?, self.local_offset(r)?);
                }
                self.code.push(0xe9);
                let at = self.code.len();
                self.code.extend([0; 4]);
                self.epilogue_jumps.push(at);
            }
            End::Branch(cond, yes, no) => {
                self.emit_load_rep(REG_RAX, self.local_rep(cond)?, self.local_offset(cond)?);
                self.code.extend([0x85, 0xc0, 0x0f, 0x84]); // TEST EAX, EAX; JZ rel32
                let no_patch = self.code.len();
                self.code.extend([0; 4]);
                self.emit_block(f, yes, depth + 1)?;
                // A loop body may contain pending joins whose successors
                // break to this header's false arm. Emit those before the
                // exit so only genuine latch edges jump backwards. The
                // builder allocates body continuations after their header.
                if f.blocks
                    .iter()
                    .any(|b| matches!(b.end,End::Backedge(h,..) if h==block_idx))
                {
                    while self.pending.last().is_some_and(|&id| id > block_idx) {
                        let join = self.pending.pop_last().unwrap();
                        self.emit_block(f, join, depth + 1)?;
                    }
                }
                let no_target = self.code.len();
                let dist = no_target
                    .checked_sub(no_patch + 4)
                    .and_then(|distance| u32::try_from(distance).ok())
                    .ok_or_else(|| EncodeError::invalid("invalid conditional branch patch"))?;
                self.code[no_patch..no_patch + 4].copy_from_slice(&dist.to_le_bytes());
                self.emit_block(f, no, depth + 1)?;
            }
        }
        Ok(())
    }

    fn emit_sub_rsp(&mut self, amount: u32) {
        if amount <= 127 {
            self.code.extend([0x48, 0x83, 0xec, amount as u8]);
        } else {
            self.code.extend([0x48, 0x81, 0xec]);
            self.code.extend(amount.to_le_bytes());
        }
    }

    fn emit_add_rsp(&mut self, amount: u32) {
        if amount <= 127 {
            self.code.extend([0x48, 0x83, 0xc4, amount as u8]);
        } else {
            self.code.extend([0x48, 0x81, 0xc4]);
            self.code.extend(amount.to_le_bytes());
        }
    }

    fn emit_rsp_modrm(&mut self, reg_bits: u8, disp: u32) {
        if disp <= 127 {
            self.code.push(0x44 | (reg_bits << 3));
            self.code.push(0x24);
            self.code.push(disp as u8);
        } else {
            self.code.push(0x84 | (reg_bits << 3));
            self.code.push(0x24);
            self.code.extend(disp.to_le_bytes());
        }
    }

    /// Load a compact local slot into a 64-bit register with exact zero/sign extension.
    fn emit_load_rep(&mut self, reg: ParamReg, rep: IntRep, disp: u32) {
        let rex_r = if reg.rex_r { 0x04 } else { 0x00 };
        match rep {
            IntRep::U8 => {
                if rex_r != 0 {
                    self.code.push(0x40 | rex_r);
                }
                self.code.extend([0x0f, 0xb6]);
            }
            IntRep::I8 => {
                self.code.push(0x48 | rex_r);
                self.code.extend([0x0f, 0xbe]);
            }
            IntRep::U16 => {
                if rex_r != 0 {
                    self.code.push(0x40 | rex_r);
                }
                self.code.extend([0x0f, 0xb7]);
            }
            IntRep::I16 => {
                self.code.push(0x48 | rex_r);
                self.code.extend([0x0f, 0xbf]);
            }
            IntRep::U32 => {
                if rex_r != 0 {
                    self.code.push(0x40 | rex_r);
                }
                self.code.push(0x8b);
            }
            IntRep::I32 => {
                self.code.push(0x48 | rex_r);
                self.code.push(0x63);
            }
            IntRep::U64 | IntRep::I64 => {
                self.code.push(0x48 | rex_r);
                self.code.push(0x8b);
            }
        }
        self.emit_rsp_modrm(reg.reg_bits, disp);
    }

    /// Store a 64-bit register into a compact 1/2/4/8-byte local slot.
    fn emit_store_rep(&mut self, reg: ParamReg, rep: IntRep, disp: u32) {
        let rex_r = if reg.rex_r { 0x04 } else { 0x00 };
        match rep {
            IntRep::U8 | IntRep::I8 => {
                // SIL (6) and DIL (7) require a REX prefix (0x40) in x86-64.
                if rex_r != 0 || reg.reg_bits >= 4 {
                    self.code.push(0x40 | rex_r);
                }
                self.code.push(0x88);
            }
            IntRep::U16 | IntRep::I16 => {
                self.code.push(0x66);
                if rex_r != 0 {
                    self.code.push(0x40 | rex_r);
                }
                self.code.push(0x89);
            }
            IntRep::U32 | IntRep::I32 => {
                if rex_r != 0 {
                    self.code.push(0x40 | rex_r);
                }
                self.code.push(0x89);
            }
            IntRep::U64 | IntRep::I64 => {
                self.code.push(0x48 | rex_r);
                self.code.push(0x89);
            }
        }
        self.emit_rsp_modrm(reg.reg_bits, disp);
    }
}
