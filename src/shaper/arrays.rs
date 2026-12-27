//! Native x86-64 code generation for verified fixed-length arrays and nominal aggregates.
//! Supports both Windows x64 (Microsoft ABI) and Linux x86-64 (System V AMD64 ABI)
//! through a single shared backend parameterized by calling convention.
use crate::check::native::{
    arrays::{
        ArrayBlock, ArrayExit, ArrayExpr, ArrayFunction, ArrayNativeProgram, ArrayPathStep,
        ArrayStmt, NativeType, MAX_FRAME_BYTES,
    },
    Arithmetic, Comparison, IntRep, NumFamily,
};
use crate::shaper::{EncodeError, FunctionLayout, MAX_CODE_SIZE};
use std::collections::HashMap;

const MAX_CUMULATIVE_STACK: u32 = 262_232;

#[derive(Clone, Copy, PartialEq, Eq)]
struct PhysReg {
    rex_r: bool,
    bits: u8,
}

const REG_RAX: PhysReg = PhysReg {
    rex_r: false,
    bits: 0,
};
const REG_RCX: PhysReg = PhysReg {
    rex_r: false,
    bits: 1,
};
const REG_RDX: PhysReg = PhysReg {
    rex_r: false,
    bits: 2,
};
const REG_RSI: PhysReg = PhysReg {
    rex_r: false,
    bits: 6,
};
const REG_RDI: PhysReg = PhysReg {
    rex_r: false,
    bits: 7,
};
const REG_R8: PhysReg = PhysReg {
    rex_r: true,
    bits: 0,
};
const REG_R9: PhysReg = PhysReg {
    rex_r: true,
    bits: 1,
};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Abi {
    windows: bool,
}

impl Abi {
    const fn shadow_space(self) -> u32 {
        if self.windows {
            32
        } else {
            0
        }
    }

    const fn param_regs(self) -> &'static [PhysReg] {
        if self.windows {
            &[REG_RCX, REG_RDX, REG_R8, REG_R9]
        } else {
            &[REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9]
        }
    }

    const fn entry_stub_stack(self) -> u32 {
        if self.windows {
            88
        } else {
            96
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum SlotLoc {
    ZeroSized,
    Scalar { offset: u32, rep: IntRep },
    LocalRegion { offset: u32, size: u32 },
    ParamPtr { offset: u32, size: u32 },
}

pub(crate) struct CompiledArrayModule {
    pub(crate) code: Vec<u8>,
    pub(crate) functions: Vec<FunctionLayout>,
}

/// Compile a verified `ArrayNativeProgram` to x86-64 machine code for Windows or Linux.
pub(crate) fn compile(
    program: &ArrayNativeProgram,
    windows: bool,
) -> Result<CompiledArrayModule, EncodeError> {
    let abi = Abi { windows };
    let mut fn_sigs: HashMap<usize, &ArrayFunction> = HashMap::new();
    for f in &program.functions {
        if fn_sigs.insert(f.id, f).is_some() {
            return Err(EncodeError::Invalid(
                "duplicate function id in array program".into(),
            ));
        }
    }

    let mut code = Vec::new();
    let mut layouts = Vec::with_capacity(program.functions.len());
    let mut fn_offsets: HashMap<usize, usize> = HashMap::new();
    let mut call_patches: Vec<(usize, usize)> = Vec::new();
    let mut frame_sizes: HashMap<usize, u32> = HashMap::new();
    let mut call_edges: HashMap<usize, Vec<usize>> = HashMap::new();

    for f in &program.functions {
        let start = code.len();
        fn_offsets.insert(f.id, start);
        let mut encoder = FnEncoder::plan(f, abi, &fn_sigs)?;
        frame_sizes.insert(f.id, encoder.frame_size);
        let callees = encoder.encode_function(f, &mut code, &mut call_patches, &fn_sigs)?;
        call_edges.insert(f.id, callees);
        let end = code.len();
        if end > MAX_CODE_SIZE {
            return Err(EncodeError::Capacity(
                "native array code exceeds 4096-byte code section limit".into(),
            ));
        }
        let param_reps: Vec<Option<IntRep>> = f
            .parameters
            .iter()
            .map(|p| {
                let l = p.ty.layout().ok()?;
                if l.size == 0 {
                    None
                } else if let Some(rep) = p.ty.scalar_rep() {
                    Some(rep)
                } else {
                    Some(IntRep::U64)
                }
            })
            .collect();
        let return_rep = if f.result.is_scalar() {
            f.result.scalar_rep()
        } else {
            None
        };
        layouts.push(FunctionLayout {
            id: f.id,
            offset: start as u32,
            size: (end - start) as u32,
            frame_size: encoder.frame_size,
            param_reps,
            return_rep,
        });
    }

    let mut active = std::collections::HashSet::new();
    let mut memo = HashMap::new();
    let (entry_stack, entry_frames) = max_stack(
        program.entry,
        &frame_sizes,
        &call_edges,
        &mut active,
        &mut memo,
    )?;
    if entry_frames > 64 {
        return Err(EncodeError::Capacity("call depth exceeds 64 frames".into()));
    }
    for f in &program.functions {
        let (_, frames) = max_stack(f.id, &frame_sizes, &call_edges, &mut active, &mut memo)?;
        if frames > 64 {
            return Err(EncodeError::Capacity("call depth exceeds 64 frames".into()));
        }
    }
    let total_stack = entry_stack
        .checked_add(abi.entry_stub_stack() + 8)
        .ok_or_else(|| EncodeError::Capacity("cumulative stack consumption overflow".into()))?;
    if total_stack > MAX_CUMULATIVE_STACK {
        return Err(EncodeError::Capacity(
            "cumulative call-chain stack exceeds 262232-byte budget".into(),
        ));
    }

    for (patch_pos, callee_id) in call_patches {
        let target = *fn_offsets
            .get(&callee_id)
            .ok_or_else(|| EncodeError::Invalid("missing callee offset".into()))?;
        let next_ip = patch_pos + 4;
        let rel = (target as isize) - (next_ip as isize);
        let rel32 = i32::try_from(rel)
            .map_err(|_| EncodeError::Capacity("call target out of rel32 range".into()))?;
        code[patch_pos..patch_pos + 4].copy_from_slice(&rel32.to_le_bytes());
    }

    Ok(CompiledArrayModule {
        code,
        functions: layouts,
    })
}

/// Compute `(max_cumulative_stack_bytes, max_call_chain_frames)` for `id`,
/// counting `id` itself as 1 frame. Memoizing both values ensures a shared callee
/// reached via a shorter path never masks a deeper call chain.
fn max_stack(
    id: usize,
    frames: &HashMap<usize, u32>,
    edges: &HashMap<usize, Vec<usize>>,
    active: &mut std::collections::HashSet<usize>,
    memo: &mut HashMap<usize, (u32, usize)>,
) -> Result<(u32, usize), EncodeError> {
    if !active.insert(id) {
        return Err(EncodeError::Invalid("cyclic native call graph".into()));
    }
    if let Some(&v) = memo.get(&id) {
        active.remove(&id);
        return Ok(v);
    }
    let own = *frames
        .get(&id)
        .ok_or_else(|| EncodeError::Invalid("missing frame size".into()))?;
    let mut child_max_bytes = 0u32;
    let mut child_max_frames = 0usize;
    if let Some(callees) = edges.get(&id) {
        for &c in callees {
            let (sub_bytes, sub_frames) = max_stack(c, frames, edges, active, memo)?;
            let with_ret = sub_bytes
                .checked_add(8)
                .ok_or_else(|| EncodeError::Capacity("stack size overflow".into()))?;
            child_max_bytes = child_max_bytes.max(with_ret);
            child_max_frames = child_max_frames.max(sub_frames);
        }
    }
    active.remove(&id);
    let total_bytes = own
        .checked_add(child_max_bytes)
        .ok_or_else(|| EncodeError::Capacity("stack size overflow".into()))?;
    let total_frames = child_max_frames
        .checked_add(1)
        .ok_or_else(|| EncodeError::Capacity("call depth overflow".into()))?;
    if total_frames > 64 {
        return Err(EncodeError::Capacity("call depth exceeds 64 frames".into()));
    }
    memo.insert(id, (total_bytes, total_frames));
    Ok((total_bytes, total_frames))
}

struct LoopCtx {
    header: usize,
    breaks: Vec<usize>,
}

struct FnEncoder {
    abi: Abi,
    frame_size: u32,
    sret_slot: Option<u32>,
    slots: HashMap<usize, SlotLoc>,
    temp_base: u32,
    temp_cursor: u32,
    temp_max: u32,
    epilogue_patches: Vec<usize>,
    loops: Vec<LoopCtx>,
}

fn alloc_aligned(cursor: &mut u32, size: u32, align: u32) -> Result<u32, EncodeError> {
    let off = cursor
        .checked_next_multiple_of(align.max(1))
        .ok_or_else(|| EncodeError::Capacity("stack frame alignment overflow".into()))?;
    let end = off
        .checked_add(size)
        .ok_or_else(|| EncodeError::Capacity("stack frame size overflow".into()))?;
    if end > MAX_FRAME_BYTES {
        return Err(EncodeError::Capacity(
            "function stack frame exceeds 4088-byte bound".into(),
        ));
    }
    *cursor = end;
    Ok(off)
}

fn align_frame_size(used: u32) -> Result<u32, EncodeError> {
    if used == 0 {
        return Ok(0);
    }
    let min = used.max(8);
    let rem = min % 16;
    let aligned = if rem <= 8 {
        min + (8 - rem)
    } else {
        min + (24 - rem)
    };
    if aligned > MAX_FRAME_BYTES {
        return Err(EncodeError::Capacity(
            "function stack frame exceeds 4088-byte bound".into(),
        ));
    }
    Ok(aligned)
}

impl FnEncoder {
    fn plan(
        f: &ArrayFunction,
        abi: Abi,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<Self, EncodeError> {
        let mut max_stack_args = 0u32;
        let mut has_call = false;
        scan_calls_block(&f.body, abi, fn_sigs, &mut has_call, &mut max_stack_args)?;
        let outgoing_area = if has_call {
            abi.shadow_space()
                .checked_add(max_stack_args.checked_mul(8).ok_or_else(|| {
                    EncodeError::Capacity("outgoing argument area overflow".into())
                })?)
                .ok_or_else(|| EncodeError::Capacity("outgoing argument area overflow".into()))?
        } else {
            0
        };
        if outgoing_area > MAX_FRAME_BYTES {
            return Err(EncodeError::Capacity(
                "outgoing argument area exceeds stack frame limit".into(),
            ));
        }

        let mut cursor = outgoing_area;
        let mut slots = HashMap::new();

        // Hidden sret pointer slot for nonzero-sized aggregate returns.
        let res_layout = f.result.layout().map_err(EncodeError::Capacity)?;
        let sret_slot = if f.result.is_aggregate() && res_layout.size > 0 {
            Some(alloc_aligned(&mut cursor, 8, 8)?)
        } else {
            None
        };

        for p in &f.parameters {
            let l = p.ty.layout().map_err(EncodeError::Capacity)?;
            let loc = if l.size == 0 {
                SlotLoc::ZeroSized
            } else if let Some(rep) = p.ty.scalar_rep() {
                let off = alloc_aligned(&mut cursor, rep.bytes(), rep.bytes())?;
                SlotLoc::Scalar { offset: off, rep }
            } else {
                let off = alloc_aligned(&mut cursor, 8, 8)?;
                SlotLoc::ParamPtr {
                    offset: off,
                    size: l.size,
                }
            };
            slots.insert(p.id, loc);
        }

        // Every binding receives a dedicated non-overlapping region so snapshots
        // remain isolated from subsequent mutations.
        alloc_block_bindings(&f.body, &mut cursor, &mut slots)?;

        let temp_base = cursor;
        let mut temp_max = temp_base;
        measure_block_temps(&f.body, temp_base, &mut temp_max)?;

        // Any function that executes CALL must allocate at least an 8-byte aligned frame
        // so RSP is 16-byte aligned before CALL on both Microsoft x64 and System V AMD64.
        let required_bytes = if has_call { temp_max.max(8) } else { temp_max };
        let frame_size = align_frame_size(required_bytes)?;
        Ok(Self {
            abi,
            frame_size,
            sret_slot,
            slots,
            temp_base,
            temp_cursor: temp_base,
            temp_max,
            epilogue_patches: Vec::new(),
            loops: Vec::new(),
        })
    }

    fn alloc_temp(&mut self, size: u32, align: u32) -> Result<u32, EncodeError> {
        let off = alloc_aligned(&mut self.temp_cursor, size, align)?;
        if self.temp_cursor > self.temp_max {
            return Err(EncodeError::Invalid(
                "temporary allocation exceeded planned frame watermark".into(),
            ));
        }
        Ok(off)
    }

    fn encode_function(
        &mut self,
        f: &ArrayFunction,
        code: &mut Vec<u8>,
        call_patches: &mut Vec<(usize, usize)>,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<Vec<usize>, EncodeError> {
        let mut callees = Vec::new();
        // Prologue: allocate frame and probe guard page.
        if self.frame_size > 0 {
            emit_sub_rsp(code, self.frame_size);
            // Mandatory guard-page probe: MOV byte [RSP], 0
            code.extend_from_slice(&[0xc6, 0x04, 0x24, 0x00]);
        }

        let mut abi_idx = 0usize;
        if let Some(sret_off) = self.sret_slot {
            self.save_abi_arg(code, abi_idx, sret_off, IntRep::U64)?;
            abi_idx += 1;
        }
        for p in &f.parameters {
            match self.slots[&p.id] {
                SlotLoc::ZeroSized => {}
                SlotLoc::Scalar { offset, rep } => {
                    self.save_abi_arg(code, abi_idx, offset, rep)?;
                    abi_idx += 1;
                }
                SlotLoc::ParamPtr { offset, .. } => {
                    self.save_abi_arg(code, abi_idx, offset, IntRep::U64)?;
                    abi_idx += 1;
                }
                SlotLoc::LocalRegion { .. } => unreachable!(),
            }
        }

        self.encode_block(&f.body, code, call_patches, &mut callees, fn_sigs)?;

        let epilogue = code.len();
        for patch in self.epilogue_patches.drain(..) {
            patch_rel32(code, patch, epilogue)?;
        }
        if self.frame_size > 0 {
            emit_add_rsp(code, self.frame_size);
        }
        code.push(0xc3); // RET
        Ok(callees)
    }

    fn save_abi_arg(
        &self,
        code: &mut Vec<u8>,
        abi_idx: usize,
        dst_off: u32,
        rep: IntRep,
    ) -> Result<(), EncodeError> {
        let regs = self.abi.param_regs();
        if abi_idx < regs.len() {
            emit_store_rsp_rep(code, dst_off, regs[abi_idx], rep);
        } else {
            let stack_idx = (abi_idx - regs.len()) as u32;
            let src_off = self.frame_size + 8 + self.abi.shadow_space() + stack_idx * 8;
            emit_load_rsp_rep(code, src_off, REG_RAX, rep);
            emit_store_rsp_rep(code, dst_off, REG_RAX, rep);
        }
        Ok(())
    }

    fn encode_block(
        &mut self,
        block: &ArrayBlock,
        code: &mut Vec<u8>,
        call_patches: &mut Vec<(usize, usize)>,
        callees: &mut Vec<usize>,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<(), EncodeError> {
        for stmt in &block.stmts {
            self.temp_cursor = self.temp_base;
            match stmt {
                ArrayStmt::Bind {
                    binding, ty, value, ..
                } => {
                    let loc = self.slots[binding];
                    self.eval_into_slot(value, ty, loc, code, call_patches, callees, fn_sigs)?;
                }
                ArrayStmt::SetWhole {
                    binding, ty, value, ..
                } => {
                    let loc = self.slots[binding];
                    match loc {
                        SlotLoc::LocalRegion {
                            offset: dst_off,
                            size,
                        } => {
                            if let ArrayExpr::Local { binding: src_b, .. } = value {
                                // Elide self-replacement (`set a to a`); copying from another
                                // binding reads a disjoint region.
                                if src_b == binding {
                                    continue;
                                }
                                self.eval_into_slot(
                                    value,
                                    ty,
                                    loc,
                                    code,
                                    call_patches,
                                    callees,
                                    fn_sigs,
                                )?;
                            } else {
                                // Stage non-trivial aggregate replacements into a disjoint
                                // temporary so the entire RHS observes the preceding state of
                                // `binding` before any destination byte is overwritten.
                                let layout = ty.layout().map_err(EncodeError::Capacity)?;
                                let tmp_off = self.alloc_temp(layout.size, layout.align)?;
                                let tmp_loc = SlotLoc::LocalRegion {
                                    offset: tmp_off,
                                    size,
                                };
                                self.eval_into_slot(
                                    value,
                                    ty,
                                    tmp_loc,
                                    code,
                                    call_patches,
                                    callees,
                                    fn_sigs,
                                )?;
                                emit_lea_r10_rsp(code, dst_off);
                                emit_lea_r11_rsp(code, tmp_off);
                                emit_copy_r10_r11(code, size);
                            }
                        }
                        _ => {
                            self.eval_into_slot(
                                value,
                                ty,
                                loc,
                                code,
                                call_patches,
                                callees,
                                fn_sigs,
                            )?;
                        }
                    }
                }
                ArrayStmt::SetPath {
                    binding,
                    owner_ty,
                    steps,
                    value_ty,
                    value,
                    ..
                } => {
                    let owner_loc = self.slots[binding];
                    // Evaluate indices in source order, then the replacement value,
                    // before overwriting the destination.
                    let mut idx_temps = Vec::new();
                    for step in steps {
                        if let ArrayPathStep::Index {
                            index, index_rep, ..
                        } = step
                        {
                            self.eval_scalar(index, code, call_patches, callees, fn_sigs)?;
                            let t = self.alloc_temp(index_rep.bytes(), index_rep.bytes())?;
                            emit_store_rsp_rep(code, t, REG_RAX, *index_rep);
                            idx_temps.push((t, *index_rep));
                        }
                    }
                    let val_layout = value_ty.layout().map_err(EncodeError::Capacity)?;
                    if val_layout.size == 0 {
                        // Evaluate subexpressions for calls and indices without emitting a store.
                        self.eval_into_slot(
                            value,
                            value_ty,
                            SlotLoc::ZeroSized,
                            code,
                            call_patches,
                            callees,
                            fn_sigs,
                        )?;
                        continue;
                    }
                    if let Some(vrep) = value_ty.scalar_rep() {
                        self.eval_scalar(value, code, call_patches, callees, fn_sigs)?;
                        let vt = self.alloc_temp(vrep.bytes(), vrep.bytes())?;
                        emit_store_rsp_rep(code, vt, REG_RAX, vrep);
                        self.emit_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps, code)?;
                        emit_load_rsp_rep(code, vt, REG_RAX, vrep);
                        emit_store_r10_rep(code, vrep);
                    } else {
                        // Stage aggregate replacements into a disjoint temporary so overlapping
                        // transfers such as `set rows[i] to rows[j]` are well-defined.
                        let tmp_off = self.alloc_temp(val_layout.size, val_layout.align)?;
                        let tmp_loc = SlotLoc::LocalRegion {
                            offset: tmp_off,
                            size: val_layout.size,
                        };
                        self.eval_into_slot(
                            value,
                            value_ty,
                            tmp_loc,
                            code,
                            call_patches,
                            callees,
                            fn_sigs,
                        )?;
                        self.emit_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps, code)?;
                        emit_lea_r11_rsp(code, tmp_off);
                        emit_copy_r10_r11(code, val_layout.size);
                    }
                }
                ArrayStmt::Branch {
                    condition, yes, no, ..
                } => {
                    self.eval_scalar(condition, code, call_patches, callees, fn_sigs)?;
                    // TEST EAX, EAX; JZ else_label
                    code.extend_from_slice(&[0x85, 0xc0, 0x0f, 0x84, 0, 0, 0, 0]);
                    let jz_patch = code.len() - 4;
                    self.encode_block(yes, code, call_patches, callees, fn_sigs)?;
                    let jmp_after = if matches!(yes.exit, ArrayExit::Resume) {
                        code.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
                        Some(code.len() - 4)
                    } else {
                        None
                    };
                    let else_pos = code.len();
                    patch_rel32(code, jz_patch, else_pos)?;
                    self.encode_block(no, code, call_patches, callees, fn_sigs)?;
                    if let Some(patch) = jmp_after {
                        let after_pos = code.len();
                        patch_rel32(code, patch, after_pos)?;
                    }
                }
                ArrayStmt::Loop {
                    condition, body, ..
                } => {
                    let header = code.len();
                    self.eval_scalar(condition, code, call_patches, callees, fn_sigs)?;
                    // TEST EAX, EAX; JZ exit_label
                    code.extend_from_slice(&[0x85, 0xc0, 0x0f, 0x84, 0, 0, 0, 0]);
                    let jz_exit = code.len() - 4;
                    self.loops.push(LoopCtx {
                        header,
                        breaks: vec![jz_exit],
                    });
                    self.encode_block(body, code, call_patches, callees, fn_sigs)?;
                    if matches!(body.exit, ArrayExit::Resume) {
                        // Backedge JMP header
                        code.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
                        let back_patch = code.len() - 4;
                        patch_rel32(code, back_patch, header)?;
                    }
                    let ctx = self.loops.pop().unwrap();
                    let exit_pos = code.len();
                    for bpatch in ctx.breaks {
                        patch_rel32(code, bpatch, exit_pos)?;
                    }
                }
            }
            if code.len() > MAX_CODE_SIZE {
                return Err(EncodeError::Capacity(
                    "native array code exceeds 4096-byte code section limit".into(),
                ));
            }
        }

        self.temp_cursor = self.temp_base;
        match &block.exit {
            ArrayExit::Return(expr) => {
                let rty = expr.ty();
                let rlayout = rty.layout().map_err(EncodeError::Capacity)?;
                if rty.is_scalar() {
                    self.eval_scalar(expr, code, call_patches, callees, fn_sigs)?;
                } else if rlayout.size > 0 {
                    let sret_off = self.sret_slot.ok_or_else(|| {
                        EncodeError::Invalid("missing sret slot for aggregate return".into())
                    })?;
                    let tmp_off = self.alloc_temp(rlayout.size, rlayout.align)?;
                    let tmp_loc = SlotLoc::LocalRegion {
                        offset: tmp_off,
                        size: rlayout.size,
                    };
                    self.eval_into_slot(expr, &rty, tmp_loc, code, call_patches, callees, fn_sigs)?;
                    emit_load_r10_rsp(code, sret_off);
                    emit_lea_r11_rsp(code, tmp_off);
                    emit_copy_r10_r11(code, rlayout.size);
                } else {
                    self.eval_into_slot(
                        expr,
                        &rty,
                        SlotLoc::ZeroSized,
                        code,
                        call_patches,
                        callees,
                        fn_sigs,
                    )?;
                }
                code.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
                self.epilogue_patches.push(code.len() - 4);
            }
            ArrayExit::Break(_) => {
                let ctx = self
                    .loops
                    .last_mut()
                    .ok_or_else(|| EncodeError::Invalid("break outside loop".into()))?;
                code.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
                ctx.breaks.push(code.len() - 4);
            }
            ArrayExit::Continue(_) => {
                let header = self
                    .loops
                    .last()
                    .ok_or_else(|| EncodeError::Invalid("continue outside loop".into()))?
                    .header;
                code.extend_from_slice(&[0xe9, 0, 0, 0, 0]);
                let patch = code.len() - 4;
                patch_rel32(code, patch, header)?;
            }
            ArrayExit::Resume => {}
            ArrayExit::Unreachable => {
                // Checked self-jump for unreachable continuation.
                code.extend_from_slice(&[0xeb, 0xfe]);
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_into_slot(
        &mut self,
        expr: &ArrayExpr,
        ty: &NativeType,
        dst: SlotLoc,
        code: &mut Vec<u8>,
        call_patches: &mut Vec<(usize, usize)>,
        callees: &mut Vec<usize>,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<(), EncodeError> {
        match dst {
            SlotLoc::Scalar { offset, rep } => {
                self.eval_scalar(expr, code, call_patches, callees, fn_sigs)?;
                emit_store_rsp_rep(code, offset, REG_RAX, rep);
                Ok(())
            }
            SlotLoc::ZeroSized => {
                // Still evaluate subexpressions in order if needed (e.g. calls or index exprs).
                self.eval_zero_sized(expr, code, call_patches, callees, fn_sigs)
            }
            SlotLoc::LocalRegion {
                offset: dst_off,
                size,
            } => self.eval_aggregate_into(
                expr,
                ty,
                dst_off,
                size,
                code,
                call_patches,
                callees,
                fn_sigs,
            ),
            SlotLoc::ParamPtr { .. } => Err(EncodeError::Invalid(
                "cannot write to immutable parameter pointer".into(),
            )),
        }
    }

    fn eval_zero_sized(
        &mut self,
        expr: &ArrayExpr,
        code: &mut Vec<u8>,
        call_patches: &mut Vec<(usize, usize)>,
        callees: &mut Vec<usize>,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<(), EncodeError> {
        match expr {
            ArrayExpr::ArrayLit { items, .. } => {
                for item in items {
                    self.eval_zero_sized(item, code, call_patches, callees, fn_sigs)?;
                }
            }
            ArrayExpr::Build { fields, .. } => {
                for (_, val) in fields {
                    self.eval_zero_sized(val, code, call_patches, callees, fn_sigs)?;
                }
            }
            ArrayExpr::ReadPath { steps, .. } => {
                for s in steps {
                    if let ArrayPathStep::Index { index, .. } = s {
                        self.eval_scalar(index, code, call_patches, callees, fn_sigs)?;
                    }
                }
            }
            ArrayExpr::Call { callee, args, .. } => {
                self.emit_call(*callee, args, None, code, call_patches, callees, fn_sigs)?;
            }
            ArrayExpr::Local { .. } => {}
            _ => {}
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_aggregate_into(
        &mut self,
        expr: &ArrayExpr,
        ty: &NativeType,
        dst_off: u32,
        dst_size: u32,
        code: &mut Vec<u8>,
        call_patches: &mut Vec<(usize, usize)>,
        callees: &mut Vec<usize>,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<(), EncodeError> {
        match expr {
            ArrayExpr::Local { binding, .. } => {
                let src_loc = self.slots[binding];
                match src_loc {
                    SlotLoc::LocalRegion {
                        offset: src_off,
                        size,
                    } => {
                        if size != dst_size {
                            return Err(EncodeError::Invalid(
                                "aggregate copy size mismatch".into(),
                            ));
                        }
                        if src_off != dst_off && size > 0 {
                            emit_lea_r10_rsp(code, dst_off);
                            emit_lea_r11_rsp(code, src_off);
                            emit_copy_r10_r11(code, size);
                        }
                    }
                    SlotLoc::ParamPtr {
                        offset: ptr_off,
                        size,
                    } => {
                        if size != dst_size {
                            return Err(EncodeError::Invalid(
                                "param aggregate copy size mismatch".into(),
                            ));
                        }
                        if size > 0 {
                            emit_lea_r10_rsp(code, dst_off);
                            emit_load_r11_rsp(code, ptr_off);
                            emit_copy_r10_r11(code, size);
                        }
                    }
                    SlotLoc::ZeroSized => {}
                    SlotLoc::Scalar { .. } => {
                        return Err(EncodeError::Invalid("expected aggregate local".into()))
                    }
                }
            }
            ArrayExpr::ArrayLit { items, .. } => {
                let NativeType::Array { element, .. } = ty else {
                    return Err(EncodeError::Invalid("expected array type".into()));
                };
                let elem_layout = element.layout().map_err(EncodeError::Capacity)?;
                let stride = elem_layout.size;
                for (i, item) in items.iter().enumerate() {
                    let elem_off = dst_off + (i as u32) * stride;
                    if elem_layout.size == 0 {
                        self.eval_zero_sized(item, code, call_patches, callees, fn_sigs)?;
                    } else if let Some(rep) = element.scalar_rep() {
                        self.eval_scalar(item, code, call_patches, callees, fn_sigs)?;
                        emit_store_rsp_rep(code, elem_off, REG_RAX, rep);
                    } else {
                        self.eval_aggregate_into(
                            item,
                            element,
                            elem_off,
                            elem_layout.size,
                            code,
                            call_patches,
                            callees,
                            fn_sigs,
                        )?;
                    }
                }
            }
            ArrayExpr::Build {
                variant, fields, ..
            } => {
                let layout = ty.layout().map_err(EncodeError::Capacity)?;
                if let Some(v_idx) = variant {
                    let tag_rep = layout.tag_rep.ok_or_else(|| {
                        EncodeError::Invalid("missing Either tag representation".into())
                    })?;
                    emit_mov_imm64(code, *v_idx as i128, tag_rep);
                    emit_store_rsp_rep(code, dst_off, REG_RAX, tag_rep);
                }
                // Preserve written field evaluation order.
                for (fid, val) in fields {
                    let foff = layout
                        .field_offset(*variant, *fid)
                        .ok_or_else(|| EncodeError::Invalid("missing field offset".into()))?;
                    let fty = match (ty, variant) {
                        (NativeType::Bundle { fields, .. }, None) => {
                            fields.iter().find(|(id, _)| id == fid).map(|(_, t)| t)
                        }
                        (NativeType::Either { variants, .. }, Some(vi)) => variants
                            .iter()
                            .find(|(idx, _)| idx == vi)
                            .and_then(|(_, fs)| fs.iter().find(|(id, _)| id == fid))
                            .map(|(_, t)| t),
                        _ => None,
                    }
                    .ok_or_else(|| EncodeError::Invalid("missing field type".into()))?;
                    let fl = fty.layout().map_err(EncodeError::Capacity)?;
                    let abs_off = dst_off + foff;
                    if fl.size == 0 {
                        self.eval_zero_sized(val, code, call_patches, callees, fn_sigs)?;
                    } else if let Some(rep) = fty.scalar_rep() {
                        self.eval_scalar(val, code, call_patches, callees, fn_sigs)?;
                        emit_store_rsp_rep(code, abs_off, REG_RAX, rep);
                    } else {
                        self.eval_aggregate_into(
                            val,
                            fty,
                            abs_off,
                            fl.size,
                            code,
                            call_patches,
                            callees,
                            fn_sigs,
                        )?;
                    }
                }
            }
            ArrayExpr::ReadPath {
                binding,
                owner_ty,
                steps,
                ..
            } => {
                let owner_loc = self.slots[binding];
                let mut idx_temps = Vec::new();
                for step in steps {
                    if let ArrayPathStep::Index {
                        index, index_rep, ..
                    } = step
                    {
                        self.eval_scalar(index, code, call_patches, callees, fn_sigs)?;
                        let t = self.alloc_temp(index_rep.bytes(), index_rep.bytes())?;
                        emit_store_rsp_rep(code, t, REG_RAX, *index_rep);
                        idx_temps.push((t, *index_rep));
                    }
                }
                self.emit_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps, code)?;
                code.extend_from_slice(&[0x4d, 0x89, 0xd3]); // MOV R11, R10
                emit_lea_r10_rsp(code, dst_off);
                emit_copy_r10_r11(code, dst_size);
            }
            ArrayExpr::Call { callee, args, .. } => {
                self.emit_call(
                    *callee,
                    args,
                    Some(dst_off),
                    code,
                    call_patches,
                    callees,
                    fn_sigs,
                )?;
            }
            _ => {
                return Err(EncodeError::Invalid(
                    "unexpected scalar expression in aggregate context".into(),
                ))
            }
        }
        Ok(())
    }

    fn eval_scalar(
        &mut self,
        expr: &ArrayExpr,
        code: &mut Vec<u8>,
        call_patches: &mut Vec<(usize, usize)>,
        callees: &mut Vec<usize>,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<(), EncodeError> {
        match expr {
            ArrayExpr::Constant { value, rep, .. } => {
                emit_mov_imm64(code, *value, *rep);
            }
            ArrayExpr::Bool(b) => {
                emit_mov_imm64(code, i128::from(*b), IntRep::U8);
            }
            ArrayExpr::Local { binding, .. } => match self.slots[binding] {
                SlotLoc::Scalar { offset, rep } => {
                    emit_load_rsp_rep(code, offset, REG_RAX, rep);
                }
                _ => {
                    return Err(EncodeError::Invalid(
                        "expected scalar local in scalar expression".into(),
                    ))
                }
            },
            ArrayExpr::Negate { operand, .. } => {
                self.eval_scalar(operand, code, call_patches, callees, fn_sigs)?;
                code.extend_from_slice(&[0x48, 0xf7, 0xd8]); // NEG RAX
            }
            ArrayExpr::Binary {
                op,
                family,
                left,
                right,
                ..
            } => {
                self.eval_scalar(left, code, call_patches, callees, fn_sigs)?;
                let lt = self.alloc_temp(8, 8)?;
                emit_store_rsp_rep(code, lt, REG_RAX, IntRep::U64);
                self.eval_scalar(right, code, call_patches, callees, fn_sigs)?;
                code.extend_from_slice(&[0x48, 0x89, 0xc1]); // MOV RCX, RAX
                emit_load_rsp_rep(code, lt, REG_RAX, IntRep::U64);
                match op {
                    Arithmetic::Add => code.extend_from_slice(&[0x48, 0x01, 0xc8]),
                    Arithmetic::Subtract => code.extend_from_slice(&[0x48, 0x29, 0xc8]),
                    Arithmetic::Multiply => code.extend_from_slice(&[0x48, 0x0f, 0xaf, 0xc1]),
                    Arithmetic::Divide => match family {
                        NumFamily::Natural => {
                            code.extend_from_slice(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]);
                        }
                        NumFamily::Integer => {
                            // Euclidean signed division: q = a / b, if r < 0 then q += (b < 0 ? 1 : -1)
                            code.extend_from_slice(&[
                                0x48, 0x99, // CQO
                                0x48, 0xf7, 0xf9, // IDIV RCX
                                0x48, 0x85, 0xd2, // TEST RDX, RDX
                                0x79, 0x0d, // JNS +13
                                0x48, 0x85, 0xc9, // TEST RCX, RCX
                                0x78, 0x05, // JS +5
                                0x48, 0xff, 0xc8, // DEC RAX
                                0xeb, 0x03, // JMP +3
                                0x48, 0xff, 0xc0, // INC RAX
                            ]);
                        }
                    },
                    Arithmetic::Remainder => match family {
                        NumFamily::Natural => {
                            code.extend_from_slice(&[
                                0x31, 0xd2, // XOR EDX, EDX
                                0x48, 0xf7, 0xf1, // DIV RCX
                                0x48, 0x89, 0xd0, // MOV RAX, RDX
                            ]);
                        }
                        NumFamily::Integer => {
                            // Euclidean signed remainder: 0 <= r < |b|
                            code.extend_from_slice(&[
                                0x48, 0x99, // CQO
                                0x48, 0xf7, 0xf9, // IDIV RCX
                                0x48, 0x85, 0xd2, // TEST RDX, RDX
                                0x79, 0x0d, // JNS +13
                                0x48, 0x85, 0xc9, // TEST RCX, RCX
                                0x78, 0x05, // JS +5
                                0x48, 0x01, 0xca, // ADD RDX, RCX
                                0xeb, 0x03, // JMP +3
                                0x48, 0x29, 0xca, // SUB RDX, RCX
                                0x48, 0x89, 0xd0, // MOV RAX, RDX
                            ]);
                        }
                    },
                }
            }
            ArrayExpr::Compare {
                op,
                signed,
                left,
                right,
            } => {
                self.eval_scalar(left, code, call_patches, callees, fn_sigs)?;
                let lt = self.alloc_temp(8, 8)?;
                emit_store_rsp_rep(code, lt, REG_RAX, IntRep::U64);
                self.eval_scalar(right, code, call_patches, callees, fn_sigs)?;
                code.extend_from_slice(&[0x48, 0x89, 0xc1]); // MOV RCX, RAX
                emit_load_rsp_rep(code, lt, REG_RAX, IntRep::U64);
                emit_cmp_setcc(code, *op, *signed);
            }
            ArrayExpr::Call { callee, args, .. } => {
                self.emit_call(*callee, args, None, code, call_patches, callees, fn_sigs)?;
            }
            ArrayExpr::ReadPath {
                binding,
                owner_ty,
                steps,
                result_ty,
                ..
            } => {
                let rep = result_ty
                    .scalar_rep()
                    .ok_or_else(|| EncodeError::Invalid("expected scalar path result".into()))?;
                let owner_loc = self.slots[binding];
                let mut idx_temps = Vec::new();
                for step in steps {
                    if let ArrayPathStep::Index {
                        index, index_rep, ..
                    } = step
                    {
                        self.eval_scalar(index, code, call_patches, callees, fn_sigs)?;
                        let t = self.alloc_temp(index_rep.bytes(), index_rep.bytes())?;
                        emit_store_rsp_rep(code, t, REG_RAX, *index_rep);
                        idx_temps.push((t, *index_rep));
                    }
                }
                self.emit_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps, code)?;
                emit_load_r10_rep(code, rep);
            }
            ArrayExpr::PathLength {
                indices,
                count,
                rep,
            } => {
                for idx in indices {
                    self.eval_scalar(idx, code, call_patches, callees, fn_sigs)?;
                }
                emit_mov_imm64(code, *count as i128, *rep);
            }
            ArrayExpr::TestVariant {
                input,
                input_ty,
                variant,
                equal,
            } => {
                let layout = input_ty.layout().map_err(EncodeError::Capacity)?;
                let tag_rep = layout.tag_rep.ok_or_else(|| {
                    EncodeError::Invalid("TestVariant requires Either input".into())
                })?;
                // Compute the tag address directly for places; materialize rvalues into a temp.
                match input.as_ref() {
                    ArrayExpr::Local { binding, .. } => {
                        self.emit_base_addr_r10(self.slots[binding], code)?;
                    }
                    ArrayExpr::ReadPath {
                        binding,
                        owner_ty,
                        steps,
                        ..
                    } => {
                        let mut idx_temps = Vec::new();
                        for step in steps {
                            if let ArrayPathStep::Index {
                                index, index_rep, ..
                            } = step
                            {
                                self.eval_scalar(index, code, call_patches, callees, fn_sigs)?;
                                let t = self.alloc_temp(index_rep.bytes(), index_rep.bytes())?;
                                emit_store_rsp_rep(code, t, REG_RAX, *index_rep);
                                idx_temps.push((t, *index_rep));
                            }
                        }
                        self.emit_path_addr_r10(
                            self.slots[binding],
                            owner_ty,
                            steps,
                            &idx_temps,
                            code,
                        )?;
                    }
                    other => {
                        let tmp_off = self.alloc_temp(layout.size, layout.align)?;
                        self.eval_aggregate_into(
                            other,
                            input_ty,
                            tmp_off,
                            layout.size,
                            code,
                            call_patches,
                            callees,
                            fn_sigs,
                        )?;
                        emit_lea_r10_rsp(code, tmp_off);
                    }
                }
                emit_load_r10_rep(code, tag_rep);
                emit_mov_ecx_imm32(code, *variant as u32);
                emit_cmp_setcc(
                    code,
                    if *equal {
                        Comparison::Equal
                    } else {
                        Comparison::Unequal
                    },
                    false,
                );
            }
            ArrayExpr::ArrayLit { .. } | ArrayExpr::Build { .. } => {
                return Err(EncodeError::Invalid(
                    "aggregate literal in scalar expression".into(),
                ))
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_call(
        &mut self,
        callee_id: usize,
        args: &[ArrayExpr],
        sret_dst: Option<u32>,
        code: &mut Vec<u8>,
        call_patches: &mut Vec<(usize, usize)>,
        callees: &mut Vec<usize>,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
    ) -> Result<(), EncodeError> {
        let callee = *fn_sigs
            .get(&callee_id)
            .ok_or_else(|| EncodeError::Invalid("unknown callee in array call".into()))?;
        callees.push(callee_id);

        // Stage all arguments in source order into disjoint caller temporaries
        // so aggregate arguments cannot alias sret or mutate caller bindings.
        enum StagedArg {
            Scalar { offset: u32, rep: IntRep },
            AggregateAddr { offset: u32 },
        }
        let mut staged = Vec::new();
        if let Some(sret_off) = sret_dst {
            staged.push(StagedArg::AggregateAddr { offset: sret_off });
        }
        for (arg, param) in args.iter().zip(&callee.parameters) {
            let layout = param.ty.layout().map_err(EncodeError::Capacity)?;
            if layout.size == 0 {
                self.eval_zero_sized(arg, code, call_patches, callees, fn_sigs)?;
            } else if let Some(rep) = param.ty.scalar_rep() {
                self.eval_scalar(arg, code, call_patches, callees, fn_sigs)?;
                let t = self.alloc_temp(rep.bytes(), rep.bytes())?;
                emit_store_rsp_rep(code, t, REG_RAX, rep);
                staged.push(StagedArg::Scalar { offset: t, rep });
            } else {
                let t = self.alloc_temp(layout.size, layout.align)?;
                self.eval_aggregate_into(
                    arg,
                    &param.ty,
                    t,
                    layout.size,
                    code,
                    call_patches,
                    callees,
                    fn_sigs,
                )?;
                staged.push(StagedArg::AggregateAddr { offset: t });
            }
        }

        // Populate stack arguments before register arguments because stack writes use RAX.
        let regs = self.abi.param_regs();
        for (i, item) in staged.iter().enumerate().skip(regs.len()) {
            let stack_off = self.abi.shadow_space() + ((i - regs.len()) as u32) * 8;
            match *item {
                StagedArg::Scalar { offset, rep } => {
                    emit_load_rsp_rep(code, offset, REG_RAX, rep);
                    emit_store_rsp_rep(code, stack_off, REG_RAX, IntRep::U64);
                }
                StagedArg::AggregateAddr { offset } => {
                    emit_lea_reg_rsp(code, REG_RAX, offset);
                    emit_store_rsp_rep(code, stack_off, REG_RAX, IntRep::U64);
                }
            }
        }
        for (i, item) in staged.iter().enumerate().take(regs.len()) {
            match *item {
                StagedArg::Scalar { offset, rep } => {
                    emit_load_rsp_rep(code, offset, regs[i], rep);
                }
                StagedArg::AggregateAddr { offset } => {
                    emit_lea_reg_rsp(code, regs[i], offset);
                }
            }
        }

        code.extend_from_slice(&[0xe8, 0, 0, 0, 0]);
        call_patches.push((code.len() - 4, callee_id));
        Ok(())
    }

    fn emit_base_addr_r10(&self, loc: SlotLoc, code: &mut Vec<u8>) -> Result<(), EncodeError> {
        match loc {
            SlotLoc::LocalRegion { offset, .. } => {
                emit_lea_r10_rsp(code, offset);
                Ok(())
            }
            SlotLoc::ParamPtr { offset, .. } => {
                emit_load_r10_rsp(code, offset);
                Ok(())
            }
            _ => Err(EncodeError::Invalid(
                "expected aggregate region for base address".into(),
            )),
        }
    }

    fn emit_path_addr_r10(
        &self,
        owner_loc: SlotLoc,
        owner_ty: &NativeType,
        steps: &[ArrayPathStep],
        idx_temps: &[(u32, IntRep)],
        code: &mut Vec<u8>,
    ) -> Result<(), EncodeError> {
        self.emit_base_addr_r10(owner_loc, code)?;
        let mut cur_ty = owner_ty;
        let mut idx_pos = 0usize;
        for step in steps {
            match step {
                ArrayPathStep::Index { element_ty, .. } => {
                    let elem_layout = element_ty.layout().map_err(EncodeError::Capacity)?;
                    let (t_off, t_rep) = idx_temps[idx_pos];
                    idx_pos += 1;
                    if elem_layout.size > 0 {
                        emit_load_rsp_rep(code, t_off, REG_RAX, t_rep);
                        if elem_layout.size > 1 {
                            emit_mov_ecx_imm32(code, elem_layout.size);
                            code.extend_from_slice(&[0x48, 0x0f, 0xaf, 0xc1]); // IMUL RAX, RCX
                        }
                        code.extend_from_slice(&[0x49, 0x01, 0xc2]); // ADD R10, RAX
                    }
                    cur_ty = element_ty;
                }
                ArrayPathStep::Field {
                    variant,
                    field,
                    field_ty,
                    ..
                } => {
                    let cur_layout = cur_ty.layout().map_err(EncodeError::Capacity)?;
                    let foff = cur_layout.field_offset(*variant, *field).ok_or_else(|| {
                        EncodeError::Invalid("missing field offset in path address".into())
                    })?;
                    if foff > 0 {
                        emit_add_r10_imm32(code, foff);
                    }
                    cur_ty = field_ty;
                }
            }
        }
        Ok(())
    }
}

fn scan_calls_block(
    block: &ArrayBlock,
    abi: Abi,
    fn_sigs: &HashMap<usize, &ArrayFunction>,
    has_call: &mut bool,
    max_stack_args: &mut u32,
) -> Result<(), EncodeError> {
    for stmt in &block.stmts {
        match stmt {
            ArrayStmt::Bind { value, .. } | ArrayStmt::SetWhole { value, .. } => {
                scan_calls_expr(value, abi, fn_sigs, has_call, max_stack_args)?;
            }
            ArrayStmt::SetPath { steps, value, .. } => {
                for s in steps {
                    if let ArrayPathStep::Index { index, .. } = s {
                        scan_calls_expr(index, abi, fn_sigs, has_call, max_stack_args)?;
                    }
                }
                scan_calls_expr(value, abi, fn_sigs, has_call, max_stack_args)?;
            }
            ArrayStmt::Branch {
                condition, yes, no, ..
            } => {
                scan_calls_expr(condition, abi, fn_sigs, has_call, max_stack_args)?;
                scan_calls_block(yes, abi, fn_sigs, has_call, max_stack_args)?;
                scan_calls_block(no, abi, fn_sigs, has_call, max_stack_args)?;
            }
            ArrayStmt::Loop {
                condition, body, ..
            } => {
                scan_calls_expr(condition, abi, fn_sigs, has_call, max_stack_args)?;
                scan_calls_block(body, abi, fn_sigs, has_call, max_stack_args)?;
            }
        }
    }
    if let ArrayExit::Return(e) = &block.exit {
        scan_calls_expr(e, abi, fn_sigs, has_call, max_stack_args)?;
    }
    Ok(())
}

fn scan_calls_expr(
    expr: &ArrayExpr,
    abi: Abi,
    fn_sigs: &HashMap<usize, &ArrayFunction>,
    has_call: &mut bool,
    max_stack_args: &mut u32,
) -> Result<(), EncodeError> {
    match expr {
        ArrayExpr::Negate { operand, .. } => {
            scan_calls_expr(operand, abi, fn_sigs, has_call, max_stack_args)?;
        }
        ArrayExpr::Binary { left, right, .. } | ArrayExpr::Compare { left, right, .. } => {
            scan_calls_expr(left, abi, fn_sigs, has_call, max_stack_args)?;
            scan_calls_expr(right, abi, fn_sigs, has_call, max_stack_args)?;
        }
        ArrayExpr::Call { callee, args, .. } => {
            *has_call = true;
            let sig = *fn_sigs
                .get(callee)
                .ok_or_else(|| EncodeError::Invalid("unknown callee".into()))?;
            let res_l = sig.result.layout().map_err(EncodeError::Capacity)?;
            let mut total_abi = usize::from(sig.result.is_aggregate() && res_l.size > 0);
            for p in &sig.parameters {
                if p.ty.layout().map_err(EncodeError::Capacity)?.size > 0 {
                    total_abi += 1;
                }
            }
            let stack_args = total_abi.saturating_sub(abi.param_regs().len()) as u32;
            *max_stack_args = (*max_stack_args).max(stack_args);
            for a in args {
                scan_calls_expr(a, abi, fn_sigs, has_call, max_stack_args)?;
            }
        }
        ArrayExpr::ArrayLit { items, .. } => {
            for item in items {
                scan_calls_expr(item, abi, fn_sigs, has_call, max_stack_args)?;
            }
        }
        ArrayExpr::Build { fields, .. } => {
            for (_, v) in fields {
                scan_calls_expr(v, abi, fn_sigs, has_call, max_stack_args)?;
            }
        }
        ArrayExpr::ReadPath { steps, .. } => {
            for s in steps {
                if let ArrayPathStep::Index { index, .. } = s {
                    scan_calls_expr(index, abi, fn_sigs, has_call, max_stack_args)?;
                }
            }
        }
        ArrayExpr::PathLength { indices, .. } => {
            for idx in indices {
                scan_calls_expr(idx, abi, fn_sigs, has_call, max_stack_args)?;
            }
        }
        ArrayExpr::TestVariant { input, .. } => {
            scan_calls_expr(input, abi, fn_sigs, has_call, max_stack_args)?;
        }
        ArrayExpr::Constant { .. } | ArrayExpr::Bool(_) | ArrayExpr::Local { .. } => {}
    }
    Ok(())
}

fn alloc_block_bindings(
    block: &ArrayBlock,
    cursor: &mut u32,
    slots: &mut HashMap<usize, SlotLoc>,
) -> Result<(), EncodeError> {
    for stmt in &block.stmts {
        match stmt {
            ArrayStmt::Bind { binding, ty, .. } => {
                let l = ty.layout().map_err(EncodeError::Capacity)?;
                let loc = if l.size == 0 {
                    SlotLoc::ZeroSized
                } else if let Some(rep) = ty.scalar_rep() {
                    let off = alloc_aligned(cursor, rep.bytes(), rep.bytes())?;
                    SlotLoc::Scalar { offset: off, rep }
                } else {
                    let off = alloc_aligned(cursor, l.size, l.align)?;
                    SlotLoc::LocalRegion {
                        offset: off,
                        size: l.size,
                    }
                };
                slots.insert(*binding, loc);
            }
            ArrayStmt::Branch { yes, no, .. } => {
                alloc_block_bindings(yes, cursor, slots)?;
                alloc_block_bindings(no, cursor, slots)?;
            }
            ArrayStmt::Loop { body, .. } => {
                alloc_block_bindings(body, cursor, slots)?;
            }
            ArrayStmt::SetWhole { .. } | ArrayStmt::SetPath { .. } => {}
        }
    }
    Ok(())
}

fn measure_block_temps(
    block: &ArrayBlock,
    base: u32,
    max_end: &mut u32,
) -> Result<(), EncodeError> {
    for stmt in &block.stmts {
        let mut cur = base;
        match stmt {
            ArrayStmt::Bind { value, .. } => {
                measure_expr_temps(value, &mut cur, max_end)?;
            }
            ArrayStmt::SetWhole { ty, value, .. } => {
                let vl = ty.layout().map_err(EncodeError::Capacity)?;
                if ty.is_aggregate() && vl.size > 0 && !matches!(value, ArrayExpr::Local { .. }) {
                    alloc_aligned(&mut cur, vl.size, vl.align)?;
                }
                measure_expr_temps(value, &mut cur, max_end)?;
            }
            ArrayStmt::SetPath {
                steps,
                value_ty,
                value,
                ..
            } => {
                for step in steps {
                    if let ArrayPathStep::Index {
                        index, index_rep, ..
                    } = step
                    {
                        measure_expr_temps(index, &mut cur, max_end)?;
                        alloc_aligned(&mut cur, index_rep.bytes(), index_rep.bytes())?;
                    }
                }
                let vl = value_ty.layout().map_err(EncodeError::Capacity)?;
                if vl.size > 0 {
                    if let Some(rep) = value_ty.scalar_rep() {
                        measure_expr_temps(value, &mut cur, max_end)?;
                        alloc_aligned(&mut cur, rep.bytes(), rep.bytes())?;
                    } else {
                        alloc_aligned(&mut cur, vl.size, vl.align)?;
                        measure_expr_temps(value, &mut cur, max_end)?;
                    }
                } else {
                    measure_expr_temps(value, &mut cur, max_end)?;
                }
            }
            ArrayStmt::Branch {
                condition, yes, no, ..
            } => {
                measure_expr_temps(condition, &mut cur, max_end)?;
                *max_end = (*max_end).max(cur);
                measure_block_temps(yes, base, max_end)?;
                measure_block_temps(no, base, max_end)?;
            }
            ArrayStmt::Loop {
                condition, body, ..
            } => {
                measure_expr_temps(condition, &mut cur, max_end)?;
                *max_end = (*max_end).max(cur);
                measure_block_temps(body, base, max_end)?;
            }
        }
        *max_end = (*max_end).max(cur);
    }
    if let ArrayExit::Return(expr) = &block.exit {
        let mut cur = base;
        let rty = expr.ty();
        let rl = rty.layout().map_err(EncodeError::Capacity)?;
        if rty.is_aggregate() && rl.size > 0 {
            alloc_aligned(&mut cur, rl.size, rl.align)?;
        }
        measure_expr_temps(expr, &mut cur, max_end)?;
        *max_end = (*max_end).max(cur);
    }
    Ok(())
}

fn measure_expr_temps(
    expr: &ArrayExpr,
    cur: &mut u32,
    max_end: &mut u32,
) -> Result<(), EncodeError> {
    match expr {
        ArrayExpr::Negate { operand, .. } => measure_expr_temps(operand, cur, max_end)?,
        ArrayExpr::Binary { left, right, .. } | ArrayExpr::Compare { left, right, .. } => {
            measure_expr_temps(left, cur, max_end)?;
            alloc_aligned(cur, 8, 8)?;
            measure_expr_temps(right, cur, max_end)?;
        }
        ArrayExpr::Call { args, .. } => {
            for a in args {
                let aty = a.ty();
                let al = aty.layout().map_err(EncodeError::Capacity)?;
                if al.size == 0 {
                    measure_expr_temps(a, cur, max_end)?;
                } else if let Some(rep) = aty.scalar_rep() {
                    measure_expr_temps(a, cur, max_end)?;
                    alloc_aligned(cur, rep.bytes(), rep.bytes())?;
                } else {
                    alloc_aligned(cur, al.size, al.align)?;
                    measure_expr_temps(a, cur, max_end)?;
                }
            }
        }
        ArrayExpr::ArrayLit { items, .. } => {
            for item in items {
                measure_expr_temps(item, cur, max_end)?;
            }
        }
        ArrayExpr::Build { fields, .. } => {
            for (_, v) in fields {
                measure_expr_temps(v, cur, max_end)?;
            }
        }
        ArrayExpr::ReadPath { steps, .. } => {
            for s in steps {
                if let ArrayPathStep::Index {
                    index, index_rep, ..
                } = s
                {
                    measure_expr_temps(index, cur, max_end)?;
                    alloc_aligned(cur, index_rep.bytes(), index_rep.bytes())?;
                }
            }
        }
        ArrayExpr::PathLength { indices, .. } => {
            for idx in indices {
                measure_expr_temps(idx, cur, max_end)?;
            }
        }
        ArrayExpr::TestVariant {
            input, input_ty, ..
        } => match input.as_ref() {
            ArrayExpr::Local { .. } => {}
            ArrayExpr::ReadPath { steps, .. } => {
                for s in steps {
                    if let ArrayPathStep::Index {
                        index, index_rep, ..
                    } = s
                    {
                        measure_expr_temps(index, cur, max_end)?;
                        alloc_aligned(cur, index_rep.bytes(), index_rep.bytes())?;
                    }
                }
            }
            other => {
                let l = input_ty.layout().map_err(EncodeError::Capacity)?;
                if l.size > 0 {
                    alloc_aligned(cur, l.size, l.align)?;
                }
                measure_expr_temps(other, cur, max_end)?;
            }
        },
        ArrayExpr::Constant { .. } | ArrayExpr::Bool(_) | ArrayExpr::Local { .. } => {}
    }
    *max_end = (*max_end).max(*cur);
    Ok(())
}

fn patch_rel32(code: &mut [u8], patch_pos: usize, target: usize) -> Result<(), EncodeError> {
    let next_ip = patch_pos + 4;
    let rel = (target as isize) - (next_ip as isize);
    let rel32 = i32::try_from(rel)
        .map_err(|_| EncodeError::Capacity("branch target out of rel32 range".into()))?;
    code[patch_pos..patch_pos + 4].copy_from_slice(&rel32.to_le_bytes());
    Ok(())
}

fn emit_sub_rsp(code: &mut Vec<u8>, amount: u32) {
    if amount <= 127 {
        code.extend_from_slice(&[0x48, 0x83, 0xec, amount as u8]);
    } else {
        code.extend_from_slice(&[0x48, 0x81, 0xec]);
        code.extend_from_slice(&amount.to_le_bytes());
    }
}

fn emit_add_rsp(code: &mut Vec<u8>, amount: u32) {
    if amount <= 127 {
        code.extend_from_slice(&[0x48, 0x83, 0xc4, amount as u8]);
    } else {
        code.extend_from_slice(&[0x48, 0x81, 0xc4]);
        code.extend_from_slice(&amount.to_le_bytes());
    }
}

fn emit_rsp_modrm(code: &mut Vec<u8>, reg_bits: u8, disp: u32) {
    if disp == 0 {
        code.extend_from_slice(&[reg_bits << 3 | 0x04, 0x24]);
    } else if disp <= 127 {
        code.extend_from_slice(&[0x44 | (reg_bits << 3), 0x24, disp as u8]);
    } else {
        code.extend_from_slice(&[0x84 | (reg_bits << 3), 0x24]);
        code.extend_from_slice(&disp.to_le_bytes());
    }
}

fn emit_mov_imm64(code: &mut Vec<u8>, value: i128, rep: IntRep) {
    if value >= 0 && value <= i128::from(u32::MAX) {
        code.push(0xb8);
        code.extend_from_slice(&(value as u32).to_le_bytes());
    } else {
        let bits: u64 = if rep.signed() {
            (value as i64) as u64
        } else {
            value as u64
        };
        code.extend_from_slice(&[0x48, 0xb8]);
        code.extend_from_slice(&bits.to_le_bytes());
    }
}

fn emit_mov_ecx_imm32(code: &mut Vec<u8>, imm: u32) {
    code.push(0xb9);
    code.extend_from_slice(&imm.to_le_bytes());
}

fn emit_load_rsp_rep(code: &mut Vec<u8>, disp: u32, reg: PhysReg, rep: IntRep) {
    let rex_r = u8::from(reg.rex_r) << 2;
    match rep {
        IntRep::U8 => {
            if rex_r != 0 {
                code.push(0x40 | rex_r);
            }
            code.extend_from_slice(&[0x0f, 0xb6]);
        }
        IntRep::I8 => {
            code.extend_from_slice(&[0x48 | rex_r, 0x0f, 0xbe]);
        }
        IntRep::U16 => {
            if rex_r != 0 {
                code.push(0x40 | rex_r);
            }
            code.extend_from_slice(&[0x0f, 0xb7]);
        }
        IntRep::I16 => {
            code.extend_from_slice(&[0x48 | rex_r, 0x0f, 0xbf]);
        }
        IntRep::U32 => {
            if rex_r != 0 {
                code.push(0x40 | rex_r);
            }
            code.push(0x8b);
        }
        IntRep::I32 => {
            code.extend_from_slice(&[0x48 | rex_r, 0x63]);
        }
        IntRep::U64 | IntRep::I64 => {
            code.extend_from_slice(&[0x48 | rex_r, 0x8b]);
        }
    }
    emit_rsp_modrm(code, reg.bits, disp);
}

fn emit_store_rsp_rep(code: &mut Vec<u8>, disp: u32, reg: PhysReg, rep: IntRep) {
    let rex_r = u8::from(reg.rex_r) << 2;
    match rep {
        IntRep::U8 | IntRep::I8 => {
            // REX prefix required for SIL/DIL (bits >= 4) or R8-R15 (rex_r != 0).
            if rex_r != 0 || reg.bits >= 4 {
                code.push(0x40 | rex_r);
            }
            code.push(0x88);
        }
        IntRep::U16 | IntRep::I16 => {
            code.push(0x66);
            if rex_r != 0 {
                code.push(0x40 | rex_r);
            }
            code.push(0x89);
        }
        IntRep::U32 | IntRep::I32 => {
            if rex_r != 0 {
                code.push(0x40 | rex_r);
            }
            code.push(0x89);
        }
        IntRep::U64 | IntRep::I64 => {
            code.extend_from_slice(&[0x48 | rex_r, 0x89]);
        }
    }
    emit_rsp_modrm(code, reg.bits, disp);
}

fn emit_lea_reg_rsp(code: &mut Vec<u8>, reg: PhysReg, disp: u32) {
    let rex_r = u8::from(reg.rex_r) << 2;
    code.extend_from_slice(&[0x48 | rex_r, 0x8d]);
    emit_rsp_modrm(code, reg.bits, disp);
}

fn emit_lea_r10_rsp(code: &mut Vec<u8>, disp: u32) {
    code.extend_from_slice(&[0x4c, 0x8d]);
    emit_rsp_modrm(code, 2, disp); // R10 = reg_bits 2 with REX.R=1
}

fn emit_lea_r11_rsp(code: &mut Vec<u8>, disp: u32) {
    code.extend_from_slice(&[0x4c, 0x8d]);
    emit_rsp_modrm(code, 3, disp); // R11 = reg_bits 3 with REX.R=1
}

fn emit_load_r10_rsp(code: &mut Vec<u8>, disp: u32) {
    code.extend_from_slice(&[0x4c, 0x8b]);
    emit_rsp_modrm(code, 2, disp);
}

fn emit_load_r11_rsp(code: &mut Vec<u8>, disp: u32) {
    code.extend_from_slice(&[0x4c, 0x8b]);
    emit_rsp_modrm(code, 3, disp);
}

fn emit_add_r10_imm32(code: &mut Vec<u8>, imm: u32) {
    code.extend_from_slice(&[0x49, 0x81, 0xc2]);
    code.extend_from_slice(&imm.to_le_bytes());
}

fn emit_load_r10_rep(code: &mut Vec<u8>, rep: IntRep) {
    match rep {
        IntRep::U8 => code.extend_from_slice(&[0x41, 0x0f, 0xb6, 0x02]),
        IntRep::I8 => code.extend_from_slice(&[0x49, 0x0f, 0xbe, 0x02]),
        IntRep::U16 => code.extend_from_slice(&[0x41, 0x0f, 0xb7, 0x02]),
        IntRep::I16 => code.extend_from_slice(&[0x49, 0x0f, 0xbf, 0x02]),
        IntRep::U32 => code.extend_from_slice(&[0x41, 0x8b, 0x02]),
        IntRep::I32 => code.extend_from_slice(&[0x49, 0x63, 0x02]),
        IntRep::U64 | IntRep::I64 => code.extend_from_slice(&[0x49, 0x8b, 0x02]),
    }
}

fn emit_store_r10_rep(code: &mut Vec<u8>, rep: IntRep) {
    match rep {
        IntRep::U8 | IntRep::I8 => code.extend_from_slice(&[0x41, 0x88, 0x02]),
        IntRep::U16 | IntRep::I16 => code.extend_from_slice(&[0x66, 0x41, 0x89, 0x02]),
        IntRep::U32 | IntRep::I32 => code.extend_from_slice(&[0x41, 0x89, 0x02]),
        IntRep::U64 | IntRep::I64 => code.extend_from_slice(&[0x49, 0x89, 0x02]),
    }
}

/// Bounded byte copy loop: copies `len` bytes from `[R11]` to `[R10]`.
/// Uses only R10, R11, RCX, RAX (caller-saved on both Windows x64 and System V AMD64).
fn emit_copy_r10_r11(code: &mut Vec<u8>, len: u32) {
    if len == 0 {
        return;
    }
    emit_mov_ecx_imm32(code, len);
    code.extend_from_slice(&[
        0x41, 0x0f, 0xb6, 0x03, // MOVZX EAX, byte [R11]
        0x41, 0x88, 0x02, // MOV byte [R10], AL
        0x49, 0xff, 0xc3, // INC R11
        0x49, 0xff, 0xc2, // INC R10
        0x48, 0xff, 0xc9, // DEC RCX
        0x75, 0xee, // JNZ -18
    ]);
}

fn emit_cmp_setcc(code: &mut Vec<u8>, op: Comparison, signed: bool) {
    code.extend_from_slice(&[0x48, 0x39, 0xc8]); // CMP RAX, RCX
    let cc = match (op, signed) {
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
    code.extend_from_slice(&[0x0f, cc, 0xc0]); // SETcc AL
    code.extend_from_slice(&[0x0f, 0xb6, 0xc0]); // MOVZX EAX, AL
}
