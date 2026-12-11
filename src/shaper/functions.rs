//! Function-local virtual registers, typed security classifications, ABI frame
//! layouts, and explicit control-flow successors.
//! All scalar registers in this IR are public. An owned protected page has
//! a separate consuming operand type and cannot enter a scalar register.
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Scalar, Signature};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Reg(usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueType {
    Word,
    Bool,
    GuardBound,
}

impl ValueType {
    fn from_scalar(s: Scalar) -> Self {
        match s {
            Scalar::Word => Self::Word,
            Scalar::Bool => Self::Bool,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Classification {
    Public,
    #[allow(dead_code)]
    // Reserved for future secret-bearing storage; live secret ops remain gated.
    Protected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegInfo {
    pub(crate) ty: ValueType,
    pub(crate) class: Classification,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TargetAbi {
    WindowsX64,
    SystemVAmd64,
}

impl TargetAbi {
    pub(crate) fn for_platform(windows: bool) -> Self {
        if windows {
            Self::WindowsX64
        } else {
            Self::SystemVAmd64
        }
    }

    pub(crate) fn register_param_count(self) -> usize {
        match self {
            Self::WindowsX64 => 4,
            Self::SystemVAmd64 => 6,
        }
    }

    pub(crate) fn shadow_space(self) -> u32 {
        match self {
            Self::WindowsX64 => 32,
            Self::SystemVAmd64 => 0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FrameLayout {
    pub(crate) abi: TargetAbi,
    pub(crate) has_calls: bool,
    pub(crate) outgoing_area: u32,
    pub(crate) local_base: u32,
    pub(crate) local_slots: usize,
    pub(crate) frame_size: u32,
}

impl FrameLayout {
    pub(crate) fn compute(
        abi: TargetAbi,
        local_slots: usize,
        max_call_args: Option<usize>,
    ) -> Result<Self, String> {
        let has_calls = max_call_args.is_some();
        let outgoing_area = match max_call_args {
            None => 0,
            Some(args) => {
                let stack_args = args.saturating_sub(abi.register_param_count());
                stack_args
                    .checked_mul(8)
                    .and_then(|n| u32::try_from(n).ok())
                    .and_then(|n| n.checked_add(abi.shadow_space()))
                    .ok_or("outgoing call area overflow")?
            }
        };
        let local_base = outgoing_area;
        let local_bytes = local_slots
            .checked_mul(4)
            .and_then(|n| u32::try_from(n).ok())
            .ok_or("local frame overflow")?;
        let raw = local_base
            .checked_add(local_bytes)
            .ok_or("stack frame overflow")?;
        let frame_size = if !has_calls && local_slots == 0 {
            0
        } else {
            // CALL pushed an 8-byte return address, so frame_size % 16 == 8
            // restores 16-byte stack alignment before any nested CALL.
            let min = raw.max(8);
            let rem = min % 16;
            if rem <= 8 {
                min + (8 - rem)
            } else {
                min + (24 - rem)
            }
        };
        if frame_size > 4096 {
            return Err("function stack frame exceeds 4096-byte bound".into());
        }
        Ok(Self {
            abi,
            has_calls,
            outgoing_area,
            local_base,
            local_slots,
            frame_size,
        })
    }

    pub(crate) fn local_offset(self, slot: usize) -> Option<u32> {
        (slot < self.local_slots).then(|| self.local_base + (slot as u32) * 4)
    }

    pub(crate) fn stack_param_offset(self, param_index: usize) -> Option<u32> {
        let reg_params = self.abi.register_param_count();
        if param_index < reg_params {
            return None;
        }
        let stack_index = (param_index - reg_params) as u32;
        Some(self.frame_size + 8 + self.abi.shadow_space() + stack_index * 8)
    }

    pub(crate) fn outgoing_arg_offset(self, arg_index: usize) -> Option<u32> {
        let reg_params = self.abi.register_param_count();
        if arg_index < reg_params {
            return None;
        }
        let stack_index = (arg_index - reg_params) as u32;
        let offset = self.abi.shadow_space() + stack_index * 8;
        (offset + 8 <= self.outgoing_area).then_some(offset)
    }
}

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
    fn ty(&self) -> ValueType {
        match *self {
            Self::Word(_) => ValueType::Word,
            Self::Bool(_) => ValueType::Bool,
            Self::GuardBound(_) => ValueType::GuardBound,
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
    id: usize,
    parameters: Parameters,
    result: Signature,
    reg_info: Vec<RegInfo>,
    entry: usize,
    blocks: Vec<BasicBlock>,
}
pub(crate) struct Functions {
    entry: usize,
    order: Vec<usize>,
    functions: HashMap<usize, Function>,
}
type Locals = HashMap<usize, Reg>;
impl Function {
    fn emit(&mut self, ops: &mut Vec<(Reg, Op)>, op: Op, ty: ValueType) -> Reg {
        let reg = Reg(self.reg_info.len());
        self.reg_info.push(RegInfo {
            ty,
            class: Classification::Public,
        });
        ops.push((reg, op));
        reg
    }

    fn expr(
        &mut self,
        e: &Expr,
        ops: &mut Vec<(Reg, Op)>,
        locals: &Locals,
        signatures: &HashMap<usize, Signature>,
    ) -> Result<Reg, String> {
        let (op, ty) = match e {
            Expr::Local(id) => {
                return locals
                    .get(id)
                    .copied()
                    .ok_or_else(|| "unbound machine operand".into())
            }
            Expr::Constant(v) => (Op::Constant(Immediate::Word(*v)), ValueType::Word),
            Expr::Bool(v) => (Op::Constant(Immediate::Bool(*v)), ValueType::Bool),
            Expr::Binary(op, a, b) => (
                Op::Binary(
                    *op,
                    self.expr(a, ops, locals, signatures)?,
                    self.expr(b, ops, locals, signatures)?,
                ),
                ValueType::Word,
            ),
            Expr::Compare(op, a, b) => (
                Op::Compare(
                    *op,
                    self.expr(a, ops, locals, signatures)?,
                    self.expr(b, ops, locals, signatures)?,
                ),
                ValueType::Bool,
            ),
            Expr::Call(id, _, args) => {
                let res_ty = signatures
                    .get(id)
                    .ok_or("unknown machine call target")?
                    .scalar();
                let arg_regs = args
                    .iter()
                    .map(|arg| self.expr(arg, ops, locals, signatures))
                    .collect::<Result<_, _>>()?;
                (Op::Call(*id, arg_regs), ValueType::from_scalar(res_ty))
            }
        };
        Ok(self.emit(ops, op, ty))
    }

    fn block(
        &mut self,
        b: &Block,
        locals: &mut Locals,
        signatures: &HashMap<usize, Signature>,
    ) -> Result<usize, String> {
        let mut instructions = Vec::new();
        let mut bound = Vec::new();
        for (id, e) in &b.bindings {
            let r = self.expr(e, &mut instructions, locals, signatures)?;
            locals.insert(*id, r);
            bound.push(*id);
        }
        let end = match &b.exit {
            Exit::Return(e) => End::Return(self.expr(e, &mut instructions, locals, signatures)?),
            exit => {
                let (r, yes, no) = match exit {
                    Exit::When { condition, yes, no } => (
                        self.expr(condition, &mut instructions, locals, signatures)?,
                        yes,
                        no,
                    ),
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
                            ValueType::GuardBound,
                        );
                        (
                            self.emit(
                                &mut instructions,
                                Op::Compare(*comparison, lhs, rhs),
                                ValueType::Bool,
                            ),
                            yes,
                            no,
                        )
                    }
                    Exit::Return(_) => unreachable!(),
                };
                End::Branch(
                    r,
                    self.block(yes, locals, signatures)?,
                    self.block(no, locals, signatures)?,
                )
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
        Self::lower_parts(p.entry(), p.functions())
    }

    #[cfg(test)]
    pub(crate) fn lower_verified(
        verified: &crate::council::public::VerifiedPublicProgram,
    ) -> Result<Self, String> {
        Self::lower_parts(verified.entry(), verified.functions())
    }

    fn lower_parts(
        entry: usize,
        source_functions: &[crate::check::native::Function],
    ) -> Result<Self, String> {
        let signatures: HashMap<usize, Signature> =
            source_functions.iter().map(|f| (f.id, f.result)).collect();
        let mut functions = HashMap::new();
        let mut order = Vec::with_capacity(source_functions.len());
        order.push(entry);
        let mut others: Vec<usize> = source_functions
            .iter()
            .map(|f| f.id)
            .filter(|&id| id != entry)
            .collect();
        others.sort_unstable();
        order.extend(others);

        for source in source_functions {
            let reg_info = source
                .parameters
                .iter()
                .map(|(_, sig)| RegInfo {
                    ty: ValueType::from_scalar(sig.scalar()),
                    class: Classification::Public,
                })
                .collect();
            let mut f = Function {
                id: source.id,
                parameters: Parameters::Public(source.parameters.clone()),
                result: source.result,
                reg_info,
                entry: 0,
                blocks: vec![],
            };
            let mut locals = source
                .parameters
                .iter()
                .enumerate()
                .map(|(i, (id, _))| (*id, Reg(i)))
                .collect();
            f.entry = f.block(&source.body, &mut locals, &signatures)?;
            functions.insert(source.id, f);
        }
        let ir = Self {
            entry,
            order,
            functions,
        };
        ir.validate()?;
        Ok(ir)
    }

    /// Independently check structural, type, initialization, classification,
    /// control-flow and call-graph invariants of the Machine IR.
    pub(crate) fn validate(&self) -> Result<(), String> {
        if self.order.first() != Some(&self.entry) || self.order.len() != self.functions.len() {
            return Err("invalid machine function ordering".into());
        }
        let mut seen = HashSet::new();
        for &id in &self.order {
            if !seen.insert(id) || !self.functions.contains_key(&id) {
                return Err("duplicate or missing machine function".into());
            }
        }
        let mut edges: HashMap<usize, Vec<usize>> = HashMap::new();
        for &id in &self.order {
            let f = &self.functions[&id];
            if f.id != id {
                return Err("machine function identity mismatch".into());
            }
            let Parameters::Public(params) = &f.parameters else {
                return Err("protected function cannot enter public machine IR".into());
            };
            if f.reg_info.len() < params.len() || f.entry >= f.blocks.len() {
                return Err("invalid machine function header".into());
            }
            if f.reg_info
                .iter()
                .any(|info| info.class != Classification::Public)
            {
                return Err("protected classification disallowed in public machine IR".into());
            }
            for (i, (_, sig)) in params.iter().enumerate() {
                if f.reg_info[i].ty != ValueType::from_scalar(sig.scalar()) {
                    return Err("machine parameter register type mismatch".into());
                }
            }
            let mut callees = Vec::new();
            let mut visiting = HashSet::new();
            let mut init: HashSet<usize> = (0..params.len()).collect();
            self.validate_block(f, f.entry, &mut init, &mut visiting, &mut callees)?;
            edges.insert(id, callees);
        }
        // Verify acyclicity and max static call depth 64.
        let mut depth_memo = HashMap::new();
        for &id in &self.order {
            Self::check_call_depth(id, &edges, &mut depth_memo, &mut HashSet::new())?;
        }
        Ok(())
    }

    fn validate_block(
        &self,
        f: &Function,
        block_idx: usize,
        defined: &mut HashSet<usize>,
        visiting: &mut HashSet<usize>,
        callees: &mut Vec<usize>,
    ) -> Result<(), String> {
        if block_idx >= f.blocks.len() || !visiting.insert(block_idx) {
            return Err("invalid or cyclic machine basic block".into());
        }
        let block = &f.blocks[block_idx];
        let mut added = Vec::new();
        let reg_ty = |r: Reg, defined: &HashSet<usize>| -> Result<ValueType, String> {
            if !defined.contains(&r.0) {
                return Err("uninitialized machine register".into());
            }
            f.reg_info
                .get(r.0)
                .map(|i| i.ty)
                .ok_or_else(|| "out-of-bounds machine register".into())
        };
        for (dest, op) in &block.instructions {
            let expected_dest_ty = f
                .reg_info
                .get(dest.0)
                .map(|i| i.ty)
                .ok_or("out-of-bounds destination register")?;
            let actual_ty = match op {
                Op::Constant(imm) => imm.ty(),
                Op::Binary(_, a, b) => {
                    if reg_ty(*a, defined)? != ValueType::Word
                        || reg_ty(*b, defined)? != ValueType::Word
                    {
                        return Err("machine arithmetic requires public words".into());
                    }
                    ValueType::Word
                }
                Op::Compare(cmp, a, b) => {
                    let ta = reg_ty(*a, defined)?;
                    let tb = reg_ty(*b, defined)?;
                    let valid = match (ta, tb) {
                        (ValueType::Word, ValueType::Word | ValueType::GuardBound)
                        | (ValueType::GuardBound, ValueType::Word) => true,
                        (ValueType::Bool, ValueType::Bool) => {
                            matches!(cmp, Comparison::Equal | Comparison::Unequal)
                        }
                        _ => false,
                    };
                    if !valid {
                        return Err("invalid machine comparison operand types".into());
                    }
                    ValueType::Bool
                }
                Op::Call(callee_id, args) => {
                    let callee = self
                        .functions
                        .get(callee_id)
                        .ok_or("unknown machine call target")?;
                    let Parameters::Public(cparams) = &callee.parameters else {
                        return Err("cannot call protected function from public IR".into());
                    };
                    if args.len() != cparams.len() {
                        return Err("machine call arity mismatch".into());
                    }
                    for (arg, (_, sig)) in args.iter().zip(cparams) {
                        if reg_ty(*arg, defined)? != ValueType::from_scalar(sig.scalar()) {
                            return Err("machine call argument type mismatch".into());
                        }
                    }
                    callees.push(*callee_id);
                    ValueType::from_scalar(callee.result.scalar())
                }
            };
            if actual_ty != expected_dest_ty {
                return Err("machine instruction result type mismatch".into());
            }
            if !defined.insert(dest.0) {
                return Err("duplicate machine virtual register definition".into());
            }
            added.push(dest.0);
        }
        match block.end {
            End::DestroyInputAndReturn(_) => {
                return Err("protected return in public machine block".into())
            }
            End::Return(r) => {
                if reg_ty(r, defined)? != ValueType::from_scalar(f.result.scalar()) {
                    return Err("machine return type mismatch".into());
                }
            }
            End::Branch(cond, yes, no) => {
                if reg_ty(cond, defined)? != ValueType::Bool {
                    return Err("machine branch requires public bool".into());
                }
                self.validate_block(f, yes, defined, visiting, callees)?;
                self.validate_block(f, no, defined, visiting, callees)?;
            }
        }
        for r in added {
            defined.remove(&r);
        }
        visiting.remove(&block_idx);
        Ok(())
    }

    fn check_call_depth(
        id: usize,
        edges: &HashMap<usize, Vec<usize>>,
        memo: &mut HashMap<usize, usize>,
        active: &mut HashSet<usize>,
    ) -> Result<usize, String> {
        if let Some(&d) = memo.get(&id) {
            return Ok(d);
        }
        if active.len() >= 64 || !active.insert(id) {
            return Err("cyclic or excessively deep machine call graph".into());
        }
        let mut depth = 1;
        for &callee in &edges[&id] {
            depth = depth.max(1 + Self::check_call_depth(callee, edges, memo, active)?);
        }
        if depth > 64 {
            return Err("machine call depth exceeds 64 frames".into());
        }
        active.remove(&id);
        memo.insert(id, depth);
        Ok(depth)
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

    #[cfg(test)]
    pub(crate) fn eval(&self, id: usize, args: &[u64]) -> Result<u64, String> {
        let mut fuel = 1_000_000;
        self.call(id, args, &mut fuel, 0)
    }
}
mod encode;
pub(crate) use encode::{EncodeError, FunctionLayout, MAX_CODE_SIZE};

/// The same function and block representation carries the owned input and
/// its mandatory terminal operation. Only the hosted encoder can consume it.
pub(super) fn hosted(
    plan: &crate::check::native::CredentialEntry,
    windows: bool,
) -> Result<(Vec<u8>, [u8; 4]), String> {
    let f = Function {
        id: 0,
        parameters: Parameters::ProtectedPage(super::machine::LockedPage::parameter(windows)),
        result: Signature::Word,
        reg_info: vec![],
        entry: 0,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_layout_enforces_abi_alignment_and_bounds() {
        for abi in [TargetAbi::WindowsX64, TargetAbi::SystemVAmd64] {
            let leaf = FrameLayout::compute(abi, 0, None).unwrap();
            assert_eq!(leaf.frame_size, 0);

            for slots in [1, 2, 5, 16, 40] {
                for calls in [None, Some(0), Some(4), Some(7)] {
                    let layout = FrameLayout::compute(abi, slots, calls).unwrap();
                    assert_eq!(layout.frame_size % 16, 8);
                    assert!(layout.frame_size <= 4096);
                    if calls.is_some() {
                        assert!(layout.local_base >= abi.shadow_space());
                    }
                }
            }
            // Excessively large frame fails closed.
            assert!(FrameLayout::compute(abi, 2000, Some(2)).is_err());
        }
        // Windows 5th param (index 4) is above 32-byte shadow space; Linux 7th param (index 6) has no shadow space.
        let win = FrameLayout::compute(TargetAbi::WindowsX64, 8, Some(7)).unwrap();
        assert_eq!(win.stack_param_offset(3), None);
        assert_eq!(win.stack_param_offset(4), Some(win.frame_size + 8 + 32));
        assert_eq!(win.outgoing_arg_offset(4), Some(32));

        let lin = FrameLayout::compute(TargetAbi::SystemVAmd64, 8, Some(7)).unwrap();
        assert_eq!(lin.stack_param_offset(5), None);
        assert_eq!(lin.stack_param_offset(6), Some(lin.frame_size + 8));
        assert_eq!(lin.outgoing_arg_offset(6), Some(0));
    }

    #[test]
    fn machine_ir_validator_rejects_malformed_and_protected_mutations() {
        let base_func = |id: usize, blocks: Vec<BasicBlock>, reg_info: Vec<RegInfo>| Function {
            id,
            parameters: Parameters::Public(vec![]),
            result: Signature::Word,
            reg_info,
            entry: 0,
            blocks,
        };
        // Valid minimal function.
        let valid = Functions {
            entry: 1,
            order: vec![1],
            functions: HashMap::from([(
                1,
                base_func(
                    1,
                    vec![BasicBlock {
                        instructions: vec![(Reg(0), Op::Constant(Immediate::Word(7)))],
                        end: End::Return(Reg(0)),
                    }],
                    vec![RegInfo {
                        ty: ValueType::Word,
                        class: Classification::Public,
                    }],
                ),
            )]),
        };
        assert!(valid.validate().is_ok());

        // Protected classification in public scalar IR must fail closed.
        let mut protected_reg = Functions {
            entry: 1,
            order: vec![1],
            functions: HashMap::from([(
                1,
                base_func(
                    1,
                    vec![BasicBlock {
                        instructions: vec![(Reg(0), Op::Constant(Immediate::Word(7)))],
                        end: End::Return(Reg(0)),
                    }],
                    vec![RegInfo {
                        ty: ValueType::Word,
                        class: Classification::Protected,
                    }],
                ),
            )]),
        };
        assert!(protected_reg.validate().is_err());
        assert!(matches!(
            protected_reg.compile(true),
            Err(EncodeError::Invalid(_))
        ));

        // Uninitialized register read must fail closed.
        protected_reg.functions.get_mut(&1).unwrap().reg_info[0].class = Classification::Public;
        protected_reg.functions.get_mut(&1).unwrap().blocks[0]
            .instructions
            .clear();
        assert!(protected_reg.validate().is_err());
        assert!(matches!(
            protected_reg.compile(false),
            Err(EncodeError::Invalid(_))
        ));

        // Type mismatch (Bool returned from Word function) must fail closed.
        let bad_type = Functions {
            entry: 1,
            order: vec![1],
            functions: HashMap::from([(
                1,
                base_func(
                    1,
                    vec![BasicBlock {
                        instructions: vec![(Reg(0), Op::Constant(Immediate::Bool(true)))],
                        end: End::Return(Reg(0)),
                    }],
                    vec![RegInfo {
                        ty: ValueType::Bool,
                        class: Classification::Public,
                    }],
                ),
            )]),
        };
        assert!(bad_type.validate().is_err());

        // Cyclic call graph must fail closed.
        let cyclic = Functions {
            entry: 1,
            order: vec![1],
            functions: HashMap::from([(
                1,
                base_func(
                    1,
                    vec![BasicBlock {
                        instructions: vec![(Reg(0), Op::Call(1, vec![]))],
                        end: End::Return(Reg(0)),
                    }],
                    vec![RegInfo {
                        ty: ValueType::Word,
                        class: Classification::Public,
                    }],
                ),
            )]),
        };
        assert!(cyclic.validate().is_err());
    }
}
