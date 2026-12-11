//! Compile each verified public function into its own ABI-compliant x86-64
//! native function with real CALL/RET instructions and bounded stack frames.
//!
//! Supported targets:
//! - Windows x64 (Microsoft x64 ABI): params in ECX, EDX, R8D, R9D, then stack
//!   above 32-byte shadow space; RSP 16-byte aligned before CALL.
//! - Linux x86-64 (System V AMD64 ABI): params in EDI, ESI, EDX, ECX, R8D, R9D,
//!   then stack; RSP 16-byte aligned before CALL.
//!
//! No callee-saved registers are modified; live values reside in non-overlapping
//! local stack slots inside each function's frame so they survive nested CALLs.
use super::*;

pub(crate) const MAX_CODE_SIZE: usize = 4096;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct FunctionLayout {
    pub(crate) id: usize,
    pub(crate) offset: u32,
    pub(crate) size: u32,
    pub(crate) frame_size: u32,
}

pub(crate) struct CompiledModule {
    pub(crate) code: Vec<u8>,
    pub(crate) functions: Vec<FunctionLayout>,
}

#[derive(Debug)]
pub(crate) enum EncodeError {
    Capacity(String),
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

/// Physical 32-bit parameter register encoding (ModRM reg bits + optional REX.R).
#[derive(Clone, Copy)]
struct ParamReg {
    rex_r: bool,
    reg_bits: u8,
}

const REG_ECX: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 1,
};
const REG_EDX: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 2,
};
const REG_ESI: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 6,
};
const REG_EDI: ParamReg = ParamReg {
    rex_r: false,
    reg_bits: 7,
};
const REG_R8D: ParamReg = ParamReg {
    rex_r: true,
    reg_bits: 0,
};
const REG_R9D: ParamReg = ParamReg {
    rex_r: true,
    reg_bits: 1,
};

fn abi_param_regs(abi: TargetAbi) -> &'static [ParamReg] {
    match abi {
        TargetAbi::WindowsX64 => &[REG_ECX, REG_EDX, REG_R8D, REG_R9D],
        TargetAbi::SystemVAmd64 => &[REG_EDI, REG_ESI, REG_EDX, REG_ECX, REG_R8D, REG_R9D],
    }
}

impl Function {
    fn max_call_args(&self) -> Option<usize> {
        let mut max: Option<usize> = None;
        for b in &self.blocks {
            for (_, op) in &b.instructions {
                if let Op::Call(_, args) = op {
                    max = Some(max.map_or(args.len(), |m| m.max(args.len())));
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
            let layout = FrameLayout::compute(abi, f.reg_info.len(), f.max_call_args())
                .map_err(EncodeError::Capacity)?;
            let mut emitter = FunctionEmitter {
                code: &mut code,
                layout,
                epilogue_jumps: Vec::new(),
                call_patches: &mut call_patches,
                budget: 4096,
            };
            emitter.emit_function(f, params.len())?;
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
                frame_size: layout.frame_size,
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
}

impl FunctionEmitter<'_> {
    fn emit_function(&mut self, f: &Function, param_count: usize) -> Result<(), EncodeError> {
        // Prologue: allocate bounded stack frame if needed.
        if self.layout.frame_size > 0 {
            self.emit_sub_rsp(self.layout.frame_size);
            // Touch the new frame bottom before any deeper stack access.
            self.code.extend([0xc6, 0x04, 0x24, 0x00]);
        }
        // Save incoming ABI parameters into their local stack slots.
        let param_regs = abi_param_regs(self.layout.abi);
        for i in 0..param_count {
            let dst = self.local_offset(Reg(i))?;
            if let Some(&reg) = param_regs.get(i) {
                self.emit_store_param_reg(reg, dst);
            } else {
                let src = self
                    .layout
                    .stack_param_offset(i)
                    .ok_or_else(|| EncodeError::invalid("missing ABI stack parameter slot"))?;
                self.emit_load_eax(src);
                self.emit_store_eax(dst);
            }
        }
        // Emit CFG starting at entry block.
        self.emit_block(f, f.entry, 0)?;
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

    fn emit_block(
        &mut self,
        f: &Function,
        block_idx: usize,
        depth: usize,
    ) -> Result<(), EncodeError> {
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
                Op::Constant(imm) => {
                    let val = u32::try_from(imm.value()).map_err(|_| {
                        EncodeError::Unsupported(
                            "public guard needs an immediate wider than 32 bits",
                        )
                    })?;
                    self.code.push(0xb8); // MOV EAX, imm32
                    self.code.extend(val.to_le_bytes());
                }
                Op::Binary(ar, a, b) => {
                    self.emit_load_eax(self.local_offset(*a)?);
                    self.emit_load_ecx(self.local_offset(*b)?);
                    self.code.extend_from_slice(match ar {
                        Arithmetic::Add => &[0x01, 0xc8],
                        Arithmetic::Subtract => &[0x29, 0xc8],
                        Arithmetic::Multiply => &[0x0f, 0xaf, 0xc1],
                        Arithmetic::Divide => &[0x31, 0xd2, 0xf7, 0xf1],
                        Arithmetic::Remainder => &[0x31, 0xd2, 0xf7, 0xf1, 0x89, 0xd0],
                    });
                }
                Op::Compare(cmp, a, b) => {
                    self.emit_load_eax(self.local_offset(*a)?);
                    self.emit_load_ecx(self.local_offset(*b)?);
                    let cc = match cmp {
                        Comparison::Equal => 0x94,
                        Comparison::Unequal => 0x95,
                        Comparison::Less => 0x92,
                        Comparison::LessEqual => 0x96,
                        Comparison::Greater => 0x97,
                        Comparison::GreaterEqual => 0x93,
                    };
                    self.code
                        .extend([0x39, 0xc8, 0x0f, cc, 0xc0, 0x0f, 0xb6, 0xc0]);
                }
                Op::Call(callee_id, args) => {
                    let param_regs = abi_param_regs(self.layout.abi);
                    // First store stack arguments (using EAX as scratch before loading reg args).
                    for (i, arg) in args.iter().enumerate().skip(param_regs.len()) {
                        let src = self.local_offset(*arg)?;
                        let dst = self.layout.outgoing_arg_offset(i).ok_or_else(|| {
                            EncodeError::invalid("missing validated outgoing call slot")
                        })?;
                        self.emit_load_eax(src);
                        self.emit_store_rax_64(dst);
                    }
                    // Then load register arguments directly from local slots.
                    for (i, arg) in args.iter().enumerate().take(param_regs.len()) {
                        let src = self.local_offset(*arg)?;
                        self.emit_load_param_reg(param_regs[i], src);
                    }
                    // Emit CALL rel32 and record patch site.
                    self.code.push(0xe8);
                    let patch_at = self.code.len();
                    self.code.extend([0; 4]);
                    self.call_patches.push((patch_at, *callee_id));
                }
            }
            let dst = self.local_offset(*dest)?;
            self.emit_store_eax(dst);
        }
        match b.end {
            End::DestroyInputAndReturn(_) => {
                return Err(EncodeError::invalid(
                    "protected terminator reached public encoding",
                ))
            }
            End::Return(r) => {
                self.emit_load_eax(self.local_offset(r)?);
                self.code.push(0xe9); // JMP rel32 to shared epilogue
                let at = self.code.len();
                self.code.extend([0; 4]);
                self.epilogue_jumps.push(at);
            }
            End::Branch(cond, yes, no) => {
                self.emit_load_eax(self.local_offset(cond)?);
                self.code.extend([0x85, 0xc0, 0x0f, 0x84]); // TEST EAX, EAX; JZ rel32
                let no_patch = self.code.len();
                self.code.extend([0; 4]);
                self.emit_block(f, yes, depth + 1)?;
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

    fn emit_rsp_mem(&mut self, rex: Option<u8>, opcode: u8, reg_bits: u8, disp: u32) {
        if let Some(r) = rex {
            self.code.push(r);
        }
        self.code.push(opcode);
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

    fn emit_load_eax(&mut self, disp: u32) {
        self.emit_rsp_mem(None, 0x8b, 0, disp);
    }

    fn emit_load_ecx(&mut self, disp: u32) {
        self.emit_rsp_mem(None, 0x8b, 1, disp);
    }

    fn emit_store_eax(&mut self, disp: u32) {
        self.emit_rsp_mem(None, 0x89, 0, disp);
    }

    fn emit_store_rax_64(&mut self, disp: u32) {
        self.emit_rsp_mem(Some(0x48), 0x89, 0, disp);
    }

    fn emit_store_param_reg(&mut self, reg: ParamReg, disp: u32) {
        self.emit_rsp_mem(reg.rex_r.then_some(0x44), 0x89, reg.reg_bits, disp);
    }

    fn emit_load_param_reg(&mut self, reg: ParamReg, disp: u32) {
        self.emit_rsp_mem(reg.rex_r.then_some(0x44), 0x8b, reg.reg_bits, disp);
    }
}
