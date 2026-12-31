//! Function-local virtual registers, inferred native integer representations
//! (u8/u16/u32/u64/i8/i16/i32/i64), typed security classifications, compact
//! ABI frame layouts, and explicit control-flow successors.
//! All scalar registers in this IR are public. An owned protected page has
//! a separate consuming operand type and cannot enter a scalar register.
use crate::{
    check::native::{
        eval_arithmetic, eval_negate, Arithmetic, Block, Bounds, Comparison, Exit, Expr, IntRep,
        NumFamily, Signature,
    },
    council::interval::Range,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Reg(usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueType {
    Never,
    Int(IntRep),
    Bool,
    Unit,
}

impl ValueType {
    pub(crate) fn storage_rep(self) -> Option<IntRep> {
        match self {
            Self::Int(rep) => Some(rep),
            Self::Bool => Some(IntRep::U8),
            Self::Never | Self::Unit => None,
        }
    }

    pub(crate) fn int_rep(self) -> Option<IntRep> {
        match self {
            Self::Int(rep) => Some(rep),
            Self::Bool | Self::Never | Self::Unit => None,
        }
    }

    fn same_kind(self, other: Self) -> bool {
        self == other || (self.int_rep().is_some() && other.int_rep().is_some())
    }

    fn for_signature(sig: Signature, rep: Option<IntRep>) -> Result<Self, String> {
        match (sig, rep) {
            (Signature::Num(_) | Signature::Refined(..), Some(rep)) => Ok(Self::Int(rep)),
            (Signature::Bool, None) => Ok(Self::Bool),
            (Signature::Unit, None) => Ok(Self::Unit),
            _ => Err("value type disagrees with ABI representation".into()),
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
    pub(crate) bounds: Option<Bounds>,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FrameLayout {
    pub(crate) abi: TargetAbi,
    pub(crate) has_calls: bool,
    pub(crate) outgoing_area: u32,
    pub(crate) local_base: u32,
    local_slots: Vec<Option<(u32, IntRep)>>,
    pub(crate) frame_size: u32,
}

impl FrameLayout {
    pub(crate) fn compute(
        abi: TargetAbi,
        reg_info: &[RegInfo],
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
        let mut cursor = local_base;
        let mut local_slots = Vec::with_capacity(reg_info.len());
        for info in reg_info {
            let Some(rep) = info.ty.storage_rep() else {
                local_slots.push(None);
                continue;
            };
            let width = rep.bytes();
            let aligned = cursor
                .checked_next_multiple_of(width)
                .ok_or("local frame overflow")?;
            local_slots.push(Some((aligned, rep)));
            cursor = aligned.checked_add(width).ok_or("local frame overflow")?;
        }
        let frame_size = if !has_calls && cursor == 0 {
            0
        } else {
            let min = cursor.max(8);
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

    pub(crate) fn local_offset(&self, slot: usize) -> Option<u32> {
        self.local_slots
            .get(slot)
            .copied()
            .flatten()
            .map(|(offset, _)| offset)
    }

    pub(crate) fn local_rep(&self, slot: usize) -> Option<IntRep> {
        self.local_slots
            .get(slot)
            .copied()
            .flatten()
            .map(|(_, rep)| rep)
    }

    pub(crate) fn stack_param_offset(&self, param_index: usize) -> Option<u32> {
        let reg_params = self.abi.register_param_count();
        if param_index < reg_params {
            return None;
        }
        let stack_index = (param_index - reg_params) as u32;
        Some(self.frame_size + 8 + self.abi.shadow_space() + stack_index * 8)
    }

    pub(crate) fn outgoing_arg_offset(&self, arg_index: usize) -> Option<u32> {
        let reg_params = self.abi.register_param_count();
        if arg_index < reg_params {
            return None;
        }
        let stack_index = (arg_index - reg_params) as u32;
        let offset = self.abi.shadow_space() + stack_index * 8;
        (offset + 8 <= self.outgoing_area).then_some(offset)
    }
}

#[derive(Clone, Copy)]
enum Immediate {
    Int(i128, IntRep),
    Bool(bool),
}
impl Immediate {
    fn value(&self) -> i128 {
        match *self {
            Self::Int(n, _) => n,
            Self::Bool(b) => i128::from(b),
        }
    }
    fn ty(&self) -> ValueType {
        match *self {
            Self::Int(_, rep) => ValueType::Int(rep),
            Self::Bool(_) => ValueType::Bool,
        }
    }
}
enum Op {
    Constant(Immediate),
    Unit,
    Copy(Reg),
    Negate(Reg),
    Binary(Arithmetic, Reg, Reg, NumFamily),
    Compare(Comparison, Reg, Reg),
    Call(usize, Vec<Reg>),
    Receive(usize, usize),
    Publish(Reg, usize, IntRep, Option<Bounds>),
}
struct LoopTarget {
    header: usize,
    after: usize,
    cells: Vec<(usize, Reg)>,
}
enum End {
    Enter(usize),
    Backedge(usize, Vec<(Reg, Reg)>, Option<usize>),
    Repeat,
    DestroyInputAndReturn(u16),
    Return(Reg),
    Branch(Reg, usize, usize),
    Jump(usize),
}
struct BasicBlock {
    instructions: Vec<(Reg, Op)>,
    end: End,
}
enum Parameters {
    Public(Vec<(usize, Signature, Option<IntRep>)>),
    ProtectedPage(super::machine::LockedPage),
}
struct Function {
    id: usize,
    parameters: Parameters,
    result_type: ValueType,
    reg_info: Vec<RegInfo>,
    entry: usize,
    blocks: Vec<BasicBlock>,
}
pub(crate) struct Functions {
    entry: usize,
    order: Vec<usize>,
    functions: HashMap<usize, Function>,
}
type Locals = crate::council::interval::ValueFacts<(Reg, Option<(NumFamily, Range)>)>;

struct LowerContext<'a> {
    operations: &'a HashMap<Expr, Bounds>,
    products: &'a crate::council::interface::Products,
    targets: std::cell::RefCell<Vec<LoopTarget>>,
    functions: &'a HashMap<usize, &'a crate::check::native::Function>,
    return_bounds: &'a HashMap<usize, Bounds>,
    binding_types: &'a HashMap<usize, Signature>,
    joined_bounds: &'a HashMap<usize, Bounds>,
    loop_exits: &'a HashMap<(usize, usize), crate::council::interval::LoopDomain>,
}

struct Resume {
    inline: bool,
    target: usize,
    copies: Vec<(Reg, usize)>,
}

impl Function {
    fn emit(
        &mut self,
        ops: &mut Vec<(Reg, Op)>,
        op: Op,
        ty: ValueType,
        bounds: Option<Bounds>,
    ) -> Reg {
        let reg = Reg(self.reg_info.len());
        self.reg_info.push(RegInfo {
            ty,
            bounds,
            class: Classification::Public,
        });
        ops.push((reg, op));
        reg
    }

    fn hint(&self, e: &Expr, locals: &Locals, ctx: &LowerContext<'_>) -> Option<NumFamily> {
        match e {
            Expr::Constant(n) if *n < 0 => Some(NumFamily::Integer),
            Expr::Constant(_) | Expr::Bool(_) | Expr::Unit | Expr::Compare(..) => None,
            Expr::Negate(_) => Some(NumFamily::Integer),
            Expr::Local(id) => locals.get(id).and_then(|(_, r)| r.map(|(f, _)| f)),
            Expr::Call(id, _, _) => ctx.functions.get(id).and_then(|f| f.result.family()),
            Expr::Binary(_, a, b) => self
                .hint(a, locals, ctx)
                .or_else(|| self.hint(b, locals, ctx)),
        }
    }

    fn expr(
        &mut self,
        e: &Expr,
        ops: &mut Vec<(Reg, Op)>,
        locals: &Locals,
        ctx: &LowerContext<'_>,
        expected: Option<NumFamily>,
    ) -> Result<(Reg, Option<(NumFamily, Range)>), String> {
        match e {
            Expr::Unit => Ok((self.emit(ops, Op::Unit, ValueType::Unit, None), None)),
            Expr::Local(id) => locals
                .get(id)
                .copied()
                .ok_or_else(|| "unbound machine operand".into()),
            Expr::Constant(v) => {
                let family = if *v < 0 {
                    NumFamily::Integer
                } else {
                    expected.unwrap_or(NumFamily::Natural)
                };
                let b = Bounds::singleton(*v);
                let rep = IntRep::for_bounds(b).ok_or("machine constant exceeds 64-bit range")?;
                let r = self.emit(
                    ops,
                    Op::Constant(Immediate::Int(*v, rep)),
                    ValueType::Int(rep),
                    Some(b),
                );
                Ok((r, Some((family, Range::literal(*v)))))
            }
            Expr::Bool(v) => {
                let r = self.emit(
                    ops,
                    Op::Constant(Immediate::Bool(*v)),
                    ValueType::Bool,
                    None,
                );
                Ok((r, None))
            }
            Expr::Negate(inner) => {
                let (ir, info) = self.expr(inner, ops, locals, ctx, Some(NumFamily::Integer))?;
                let (family, range) = info.ok_or("negation requires whole-number operand")?;
                if family != NumFamily::Integer {
                    return Err("negation requires integer family".into());
                }
                let res_range = range.negate().ok_or("negation exceeds 64-bit range")?;
                let b = res_range.bounds();
                let rep = IntRep::for_bounds(b).ok_or("negation exceeds 64-bit range")?;
                let r = self.emit(ops, Op::Negate(ir), ValueType::Int(rep), Some(b));
                Ok((r, Some((NumFamily::Integer, res_range))))
            }
            Expr::Binary(op, a, b) => {
                let hint = expected
                    .or_else(|| self.hint(a, locals, ctx))
                    .or_else(|| self.hint(b, locals, ctx));
                let (ar, ainfo) = self.expr(a, ops, locals, ctx, hint)?;
                let (br, binfo) = self.expr(b, ops, locals, ctx, hint)?;
                let (fa, ra) = ainfo.ok_or("arithmetic requires whole-number operand")?;
                let (fb, rb) = binfo.ok_or("arithmetic requires whole-number operand")?;
                if fa != fb {
                    return Err("mixed numerical families in machine arithmetic".into());
                }
                let res_range = ra
                    .arithmetic(*op, rb, fa)
                    .or_else(|| ctx.operations.get(e).copied().map(Range::from_bounds))
                    .ok_or("intermediate arithmetic exceeds 64-bit representation")?;
                let b = res_range.bounds();
                let rep =
                    IntRep::for_bounds(b).ok_or("intermediate arithmetic exceeds 64-bit range")?;
                let r = self.emit(
                    ops,
                    Op::Binary(*op, ar, br, fa),
                    ValueType::Int(rep),
                    Some(b),
                );
                Ok((r, Some((fa, res_range))))
            }
            Expr::Compare(op, a, b) => {
                let hint = self
                    .hint(a, locals, ctx)
                    .or_else(|| self.hint(b, locals, ctx));
                let (ar, _) = self.expr(a, ops, locals, ctx, hint)?;
                let (br, _) = self.expr(b, ops, locals, ctx, hint)?;
                let r = self.emit(ops, Op::Compare(*op, ar, br), ValueType::Bool, None);
                Ok((r, None))
            }
            Expr::Call(id, _, args) => {
                let callee = ctx.functions.get(id).ok_or("unknown machine call target")?;
                let arg_regs = args
                    .iter()
                    .zip(&callee.parameters)
                    .map(|(arg, (_, ty))| Ok(self.expr(arg, ops, locals, ctx, ty.family())?.0))
                    .collect::<Result<Vec<_>, String>>()?;
                let (ty, bounds, info) = match callee.result.family() {
                    Some(family) => {
                        let b = *ctx
                            .return_bounds
                            .get(id)
                            .ok_or("callee missing verified return bounds")?;
                        let rep = IntRep::for_bounds(b)
                            .ok_or("callee return exceeds 64-bit representation")?;
                        (
                            ValueType::Int(rep),
                            Some(b),
                            Some((family, Range::from_bounds(b))),
                        )
                    }
                    None => (ValueType::for_signature(callee.result, None)?, None, None),
                };
                let op = if let Some(&(args, index)) = ctx.products.reads.get(id) {
                    Op::Receive(args, index)
                } else {
                    Op::Call(*id, arg_regs)
                };
                let r = self.emit(ops, op, ty, bounds);
                Ok((r, info))
            }
        }
    }

    fn block(
        &mut self,
        b: &Block,
        locals: &mut Locals,
        ctx: &LowerContext<'_>,
        ret_family: Option<NumFamily>,
    ) -> Result<usize, String> {
        self.region(b, locals, ctx, ret_family, None, None)
            .map(|(entry, _)| entry)
    }

    fn region(
        &mut self,
        b: &Block,
        locals: &mut Locals,
        ctx: &LowerContext<'_>,
        ret_family: Option<NumFamily>,
        resume: Option<&Resume>,
        reserve: Option<usize>,
    ) -> Result<(usize, bool), String> {
        let mut instructions = Vec::new();
        for (id, e) in &b.bindings {
            let r = self.expr(
                e,
                &mut instructions,
                locals,
                ctx,
                ctx.binding_types[id].family(),
            )?;
            let source = if let Expr::Local(source) = e {
                Some(*source)
            } else {
                None
            };
            locals.define(*id, source, r);
        }
        let mut reaches_resume = false;
        let end = match &b.exit {
            Exit::Loop {
                site,
                proof: _,
                carried,
                condition,
                body,
                next,
            } => {
                let mut header_locals = locals.clone();
                let mut copies = Vec::new();
                let mut incoming = Vec::new();
                for edge in carried {
                    let (source, info) = *locals.get(&edge.input).ok_or("missing carried input")?;
                    let (ty, bounds, header_info, exit_info) = if let Some((family, _)) = info {
                        let d = ctx
                            .loop_exits
                            .get(&(*site, edge.output))
                            .ok_or("missing loop domain")?;
                        (
                            ValueType::Int(
                                IntRep::for_bounds(d.header).ok_or("missing cell width")?,
                            ),
                            Some(d.header),
                            Some((family, Range::from_bounds(d.header))),
                            Some((family, Range::from_bounds(d.exit))),
                        )
                    } else {
                        (ValueType::Bool, None, None, None)
                    };
                    let dest = self.emit(&mut instructions, Op::Copy(source), ty, bounds);
                    let value = (dest, header_info);
                    header_locals.define(edge.output, None, value);
                    if let Some(d) = ctx.loop_exits.get(&(*site, edge.output)) {
                        header_locals.header(
                            edge.input,
                            value,
                            *site,
                            Range::from_bounds(d.header),
                            *d,
                        );
                    } else {
                        header_locals.define(edge.input, Some(edge.output), value);
                    }
                    locals.define(edge.output, None, (dest, exit_info));
                    // Stage all incoming values before writing any header cell.
                    let temp = Reg(self.reg_info.len());
                    self.reg_info.push(RegInfo {
                        ty,
                        bounds,
                        class: Classification::Public,
                    });
                    copies.push((dest, temp));
                    incoming.push((temp, edge.output));
                }
                let mut test = Vec::new();
                let guard = self
                    .expr(condition, &mut test, &header_locals, ctx, None)?
                    .0;
                for edge in carried {
                    let (_, Some((_, range))) = header_locals
                        .get_mut(&edge.input)
                        .ok_or("missing operand")?
                    else {
                        continue;
                    };
                    *range = Range::from_bounds(ctx.loop_exits[&(*site, edge.output)].iteration);
                }
                let (after, continues) =
                    self.region(next, locals, ctx, ret_family, resume, None)?;
                reaches_resume = continues;
                let latch = self.blocks.len();
                self.blocks.push(BasicBlock {
                    instructions: Vec::new(),
                    end: End::Repeat,
                });
                let link = Resume {
                    inline: true,
                    target: latch,
                    copies: incoming,
                };
                let header = self.blocks.len();
                self.blocks.push(BasicBlock {
                    instructions: test,
                    end: End::Repeat,
                });
                ctx.targets.borrow_mut().push(LoopTarget {
                    header,
                    after,
                    cells: carried
                        .iter()
                        .zip(&copies)
                        .map(|(e, (reg, _))| (e.binding, *reg))
                        .collect(),
                });
                let (first, continues) = self.region(
                    body,
                    &mut header_locals.clone(),
                    ctx,
                    ret_family,
                    Some(&link),
                    None,
                )?;
                if !continues {
                    return Err("missing backedge".into());
                }
                ctx.targets.borrow_mut().pop();
                self.blocks[header].end = End::Branch(guard, first, after);
                self.blocks[latch].end = End::Backedge(header, copies, None);
                End::Enter(header)
            }
            Exit::Unreachable => End::Repeat,
            Exit::Transfer { leaves, versions } => {
                let stack = ctx.targets.borrow();
                let target = stack.last().ok_or("transfer outside loop")?;
                let mut copies = Vec::new();
                for &(binding, dest) in &target.cells {
                    let i = versions
                        .binary_search_by_key(&binding, |v| v.0)
                        .map_err(|_| "missing transfer binding")?;
                    let source = locals
                        .get(&versions[i].1)
                        .ok_or("missing transfer version")?
                        .0;
                    let info = self.reg_info[dest.0];
                    let temp = self.emit(&mut instructions, Op::Copy(source), info.ty, info.bounds);
                    copies.push((dest, temp));
                }
                End::Backedge(target.header, copies, leaves.then_some(target.after))
            }
            Exit::Resume => {
                let resume = resume.ok_or("machine continuation is missing its destination")?;
                for &(dest, incoming) in &resume.copies {
                    let (source, _) = locals.get(&incoming).ok_or("missing machine join input")?;
                    instructions.push((dest, Op::Copy(*source)));
                }
                reaches_resume = true;
                if resume.inline {
                    End::Enter(resume.target)
                } else {
                    End::Jump(resume.target)
                }
            }
            Exit::Join {
                branch,
                joins,
                next,
            } if branch.terminating_literal_arm(joins, next).is_some() => {
                let taken = branch.terminating_literal_arm(joins, next).unwrap();
                let arm = branch.arms().ok_or("missing literal machine branch arms")?[taken];
                let (entry, continues) = self.region(arm, locals, ctx, ret_family, None, None)?;
                if continues {
                    return Err("literal branch skips a reachable continuation".into());
                }
                End::Jump(entry)
            }
            Exit::Join {
                branch,
                joins,
                next,
            } => {
                let target = self.blocks.len();
                self.blocks.push(BasicBlock {
                    instructions: Vec::new(),
                    end: End::Jump(target),
                });
                let mut resumes = [
                    Resume {
                        inline: false,
                        target,
                        copies: Vec::new(),
                    },
                    Resume {
                        inline: false,
                        target,
                        copies: Vec::new(),
                    },
                ];
                let mut outputs = Vec::new();
                for join in joins {
                    let bounds = ctx.joined_bounds.get(&join.version).copied();
                    let family = ctx.binding_types[&join.version].family();
                    let (ty, range) = match (family, bounds) {
                        (Some(family), Some(bounds)) => {
                            let rep = IntRep::for_bounds(bounds)
                                .ok_or("joined machine value exceeds native representation")?;
                            (
                                ValueType::Int(rep),
                                Some((family, Range::from_bounds(bounds))),
                            )
                        }
                        (None, None) => (ValueType::Bool, None),
                        _ => return Err("missing verified domain for joined value".into()),
                    };
                    let dest = Reg(self.reg_info.len());
                    self.reg_info.push(RegInfo {
                        ty,
                        bounds,
                        class: Classification::Public,
                    });
                    for (edge, incoming) in resumes.iter_mut().zip(join.incoming) {
                        if let Some(incoming) = incoming {
                            edge.copies.push((dest, incoming));
                        }
                    }
                    outputs.push((join.version, dest, range));
                }
                let (end, edges) = self.branch(
                    branch,
                    &mut instructions,
                    locals,
                    ctx,
                    ret_family,
                    [Some(&resumes[0]), Some(&resumes[1])],
                )?;
                match &edges {
                    [Some(edge), None] | [None, Some(edge)] => locals.retain_refinements(edge),
                    [None, None] => return Err("machine join has no continuing predecessor".into()),
                    _ => {}
                }
                for (id, dest, range) in outputs {
                    locals.define(id, None, (dest, range));
                }
                (_, reaches_resume) =
                    self.region(next, locals, ctx, ret_family, resume, Some(target))?;
                end
            }
            Exit::Return(e) => {
                let (r, _) = self.expr(e, &mut instructions, locals, ctx, ret_family)?;
                if let Some(slots) = ctx.products.outputs.get(&self.id) {
                    let start = b
                        .bindings
                        .len()
                        .checked_sub(slots.len())
                        .ok_or("missing result bindings")?;
                    for (i, (slot, (id, _))) in slots.iter().zip(&b.bindings[start..]).enumerate() {
                        let (src, info) = *locals.get(id).ok_or("missing aggregate result")?;
                        let rep = if ctx.functions[slot].result == Signature::Bool {
                            IntRep::U8
                        } else {
                            IntRep::for_bounds(ctx.return_bounds[slot])
                                .ok_or("invalid result representation")?
                        };
                        self.emit(
                            &mut instructions,
                            Op::Publish(src, i, rep, info.map(|(_, range)| range.bounds())),
                            ValueType::Unit,
                            None,
                        );
                    }
                }
                End::Return(r)
            }
            branch => {
                self.branch(
                    branch,
                    &mut instructions,
                    locals,
                    ctx,
                    ret_family,
                    [None, None],
                )?
                .0
            }
        };
        let block = BasicBlock { instructions, end };
        let index = if let Some(index) = reserve {
            self.blocks[index] = block;
            index
        } else {
            let index = self.blocks.len();
            self.blocks.push(block);
            index
        };
        Ok((index, reaches_resume))
    }

    fn branch(
        &mut self,
        branch: &Exit,
        instructions: &mut Vec<(Reg, Op)>,
        locals: &Locals,
        ctx: &LowerContext<'_>,
        ret_family: Option<NumFamily>,
        resumes: [Option<&Resume>; 2],
    ) -> Result<(End, [Option<Locals>; 2]), String> {
        let arms = branch.arms().ok_or("expected conditional machine region")?;
        let cond_reg = match branch {
            Exit::When { condition, .. } => {
                let (cond_reg, _) = self.expr(condition, instructions, locals, ctx, None)?;
                cond_reg
            }
            Exit::If {
                local,
                comparison,
                bound: guard_bound,
                ..
            } => {
                let (lhs, _) = *locals.get(local).ok_or("missing branch operand")?;
                let b = Bounds::singleton(*guard_bound);
                let rep =
                    IntRep::for_bounds(b).ok_or("guard bound exceeds 64-bit representation")?;
                let rhs = self.emit(
                    instructions,
                    Op::Constant(Immediate::Int(*guard_bound, rep)),
                    ValueType::Int(rep),
                    Some(b),
                );
                self.emit(
                    instructions,
                    Op::Compare(*comparison, lhs, rhs),
                    ValueType::Bool,
                    None,
                )
            }
            _ => return Err("expected conditional machine branch".into()),
        };
        let narrowed = branch.narrow();
        let mut arm_idx = [0usize; 2];
        let mut edges = [None, None];
        for (i, arm) in arms.into_iter().enumerate() {
            let taken = i == 0;
            let mut arm_locals = locals.clone();
            if let Some((id, op, k)) = narrowed {
                if let Some((reg, Some((fam, orig_range)))) = arm_locals.get(&id).copied() {
                    let range = orig_range.branch(op, k, taken).unwrap_or(orig_range);
                    if let Some((other, r)) = arm_locals.complement(id, range) {
                        if let Some((_, Some((_, prior)))) = arm_locals.get_mut(&other) {
                            *prior = r;
                        }
                    }
                    *arm_locals.get_mut(&id).unwrap() = (reg, Some((fam, range)));
                }
            }
            let (index, continuing) =
                self.region(arm, &mut arm_locals, ctx, ret_family, resumes[i], None)?;
            arm_idx[i] = index;
            if continuing {
                edges[i] = Some(arm_locals);
            }
        }
        Ok((End::Branch(cond_reg, arm_idx[0], arm_idx[1]), edges))
    }
}
impl Functions {
    pub(crate) fn lower(
        admitted: &crate::council::public::AdmittedProgram,
    ) -> Result<Self, String> {
        let p = admitted.program();
        Self::lower_parts(
            p.entry(),
            p.functions(),
            admitted.param_bounds(),
            &admitted.operations.results,
            admitted.return_bounds(),
            admitted.binding_types(),
            admitted.joined_bounds(),
            admitted.loop_exits(),
            &admitted.products,
        )
    }

    #[cfg(test)]
    pub(crate) fn lower_verified(
        verified: &crate::council::public::VerifiedPublicProgram,
    ) -> Result<Self, String> {
        Self::lower_parts(
            verified.entry(),
            verified.functions(),
            verified.param_bounds(),
            &verified.operations.results,
            verified.return_bounds(),
            verified.binding_types(),
            verified.joined_bounds(),
            verified.loop_exits(),
            &verified.products,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_parts(
        entry: usize,
        source_functions: &[crate::check::native::Function],
        param_bounds: &HashMap<(usize, usize), Bounds>,
        operations: &HashMap<Expr, Bounds>,
        return_bounds: &HashMap<usize, Bounds>,
        binding_types: &HashMap<usize, Signature>,
        joined_bounds: &HashMap<usize, Bounds>,
        loop_exits: &HashMap<(usize, usize), crate::council::interval::LoopDomain>,
        products: &crate::council::interface::Products,
    ) -> Result<Self, String> {
        let function_table = source_functions.iter().map(|f| (f.id, f)).collect();
        let ctx = LowerContext {
            operations,
            products,
            targets: Default::default(),
            functions: &function_table,
            return_bounds,
            binding_types,
            joined_bounds,
            loop_exits,
        };
        let mut functions = HashMap::new();
        let mut order = Vec::with_capacity(source_functions.len());
        order.push(entry);
        let mut others: Vec<usize> = source_functions
            .iter()
            .map(|f| f.id)
            .filter(|&id| id != entry && !products.reads.contains_key(&id))
            .collect();
        others.sort_unstable();
        order.extend(others);

        for source in source_functions {
            if products.reads.contains_key(&source.id) {
                continue;
            }
            let mut reg_info = Vec::with_capacity(source.parameters.len());
            let mut params = Vec::with_capacity(source.parameters.len());
            let mut locals = Locals::default();
            for (i, &(pid, sig)) in source.parameters.iter().enumerate() {
                match sig.family() {
                    Some(family) => {
                        let b = *param_bounds
                            .get(&(source.id, pid))
                            .ok_or("parameter missing verified finite bounds")?;
                        let rep = IntRep::for_bounds(b)
                            .ok_or("parameter bounds exceed 64-bit representation")?;
                        reg_info.push(RegInfo {
                            ty: ValueType::Int(rep),
                            bounds: Some(b),
                            class: Classification::Public,
                        });
                        params.push((pid, sig, Some(rep)));
                        locals.define(pid, None, (Reg(i), Some((family, Range::from_bounds(b)))));
                    }
                    None => {
                        reg_info.push(RegInfo {
                            ty: ValueType::for_signature(sig, None)?,
                            bounds: None,
                            class: Classification::Public,
                        });
                        params.push((pid, sig, None));
                        locals.define(pid, None, (Reg(i), None));
                    }
                }
            }
            let result_rep = match source.result.family() {
                Some(_) if source.body.cyclic() && !return_bounds.contains_key(&source.id) => None,
                Some(_) => {
                    let b = *return_bounds
                        .get(&source.id)
                        .ok_or("function missing verified return bounds")?;
                    Some(
                        IntRep::for_bounds(b)
                            .ok_or("return bounds exceed 64-bit representation")?,
                    )
                }
                None => None,
            };
            let mut f = Function {
                id: source.id,
                parameters: Parameters::Public(params),
                result_type: if source.result.family().is_some()
                    && source.body.cyclic()
                    && !return_bounds.contains_key(&source.id)
                {
                    ValueType::Never
                } else {
                    ValueType::for_signature(source.result, result_rep)?
                },
                reg_info,
                entry: 0,
                blocks: vec![],
            };
            f.entry = f.block(&source.body, &mut locals, &ctx, source.result.family())?;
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
            for (i, &(_, sig, rep)) in params.iter().enumerate() {
                let expected = ValueType::for_signature(sig, rep)?;
                if f.reg_info[i].ty != expected {
                    return Err("machine parameter register type mismatch".into());
                }
            }
            let mut callees = Vec::new();
            let mut visiting = HashSet::new();
            let mut init: HashSet<usize> = (0..params.len()).collect();
            let mut budget = 32_768;
            self.validate_block(
                f,
                f.entry,
                &mut init,
                &mut visiting,
                &mut callees,
                &mut budget,
            )?;
            edges.insert(id, callees);
        }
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
        budget: &mut usize,
    ) -> Result<(), String> {
        if block_idx >= f.blocks.len() || !visiting.insert(block_idx) {
            return Err("invalid or cyclic machine basic block".into());
        }
        let block = &f.blocks[block_idx];
        *budget = budget
            .checked_sub(block.instructions.len() + 1)
            .ok_or("machine IR control-flow verification budget exhausted")?;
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
            match op {
                Op::Copy(source) => {
                    if !reg_ty(*source, defined)?.same_kind(expected_dest_ty) {
                        return Err("machine join copy has incompatible scalar types".into());
                    }
                }
                Op::Constant(imm) => {
                    if imm.ty() != expected_dest_ty {
                        return Err("machine constant type mismatch".into());
                    }
                }
                Op::Unit => {
                    if expected_dest_ty != ValueType::Unit {
                        return Err("machine unit must have a unit destination".into());
                    }
                }
                Op::Negate(a) => {
                    if reg_ty(*a, defined)?.int_rep().is_none()
                        || expected_dest_ty.int_rep().is_none()
                    {
                        return Err("machine negation requires integer operands".into());
                    }
                }
                Op::Binary(_, a, b, _) => {
                    if reg_ty(*a, defined)?.int_rep().is_none()
                        || reg_ty(*b, defined)?.int_rep().is_none()
                        || expected_dest_ty.int_rep().is_none()
                    {
                        return Err("machine arithmetic requires whole-number operands".into());
                    }
                }
                Op::Compare(cmp, a, b) => {
                    let ta = reg_ty(*a, defined)?;
                    let tb = reg_ty(*b, defined)?;
                    let valid = match (ta, tb) {
                        (ValueType::Int(_), ValueType::Int(_)) => {
                            let (Some(ba), Some(bb)) =
                                (f.reg_info[a.0].bounds, f.reg_info[b.0].bounds)
                            else {
                                return Err("machine comparison missing operand bounds".into());
                            };
                            crate::check::native::compare_strategy(ba, bb).is_some()
                        }
                        (ValueType::Bool, ValueType::Bool) => {
                            matches!(cmp, Comparison::Equal | Comparison::Unequal)
                        }
                        _ => false,
                    };
                    if !valid || expected_dest_ty != ValueType::Bool {
                        return Err("invalid machine comparison operand types".into());
                    }
                }
                Op::Receive(..) => {
                    if expected_dest_ty.storage_rep().is_none() {
                        return Err("missing result storage".into());
                    }
                }
                Op::Publish(src, _, rep, path) => {
                    let ty = reg_ty(*src, defined)?;
                    // A guard may establish a narrower field than the
                    // original parameter or local register representation.
                    let valid = match (ty, path) {
                        (ValueType::Bool, None) => *rep == IntRep::U8,
                        (ValueType::Int(source), Some(b)) => {
                            source.contains(*b) && rep.contains(*b)
                        }
                        _ => false,
                    };
                    if expected_dest_ty != ValueType::Unit || !valid {
                        return Err("invalid aggregate store".into());
                    }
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
                    for (arg, &(_, sig, rep)) in args.iter().zip(cparams) {
                        let arg_ty = reg_ty(*arg, defined)?;
                        let ok = arg_ty.same_kind(ValueType::for_signature(sig, rep)?);
                        if !ok {
                            return Err("machine call argument type mismatch".into());
                        }
                    }
                    if expected_dest_ty != callee.result_type {
                        return Err("machine call result type mismatch".into());
                    }
                    callees.push(*callee_id);
                }
            }
            if !defined.insert(dest.0) {
                return Err("duplicate machine virtual register definition".into());
            }
            added.push(dest.0);
        }
        match block.end {
            End::Enter(target) => {
                self.validate_block(f, target, defined, visiting, callees, budget)?
            }
            End::Backedge(header, ref copies, transfer) => {
                if let Some(after) = transfer {
                    if !matches!(f.blocks.get(header).map(|b|&b.end),Some(End::Branch(_,_,target)) if *target==after)
                    {
                        return Err("invalid break destination".into());
                    }
                }
                if !visiting.contains(&header) || !matches!(f.blocks[header].end, End::Branch(..)) {
                    return Err("invalid machine backedge".into());
                }
                let mut written = HashSet::new();
                for &(dest, source) in copies {
                    if !written.insert(dest.0)
                        || reg_ty(dest, defined)? != reg_ty(source, defined)?
                        || added.contains(&dest.0)
                    {
                        return Err("invalid machine loop copy".into());
                    }
                }
            }
            End::Repeat => (),
            End::DestroyInputAndReturn(_) => {
                return Err("protected return in public machine block".into())
            }
            End::Return(r) => {
                let rt = reg_ty(r, defined)?;
                let ok = rt.same_kind(f.result_type);
                if !ok {
                    return Err("machine return type mismatch".into());
                }
            }
            End::Branch(cond, yes, no) => {
                if reg_ty(cond, defined)? != ValueType::Bool {
                    return Err("machine branch requires public bool".into());
                }
                self.validate_block(f, yes, defined, visiting, callees, budget)?;
                self.validate_block(f, no, defined, visiting, callees, budget)?;
            }
            End::Jump(target) => {
                if target >= block_idx {
                    return Err("invalid machine continuation target".into());
                }
                self.validate_block(f, target, defined, visiting, callees, budget)?;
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
        let [(Reg(0), Constant(Immediate::Int(first, _))), tail @ ..] = b.instructions.as_slice()
        else {
            return None;
        };
        let first = u16::try_from(*first).ok()?;
        let mut current = 0;
        let mut addends = Vec::new();
        for pair in tail.chunks(2) {
            let [(Reg(rhs), Constant(Immediate::Int(n, _))), (Reg(dst), Binary(Arithmetic::Add, Reg(a), Reg(b), NumFamily::Natural))] =
                pair
            else {
                return None;
            };
            if *a != current || b != rhs || addends.len() == 101 {
                return None;
            }
            current = *dst;
            addends.push(u16::try_from(*n).ok()?);
        }
        matches!(b.end, End::Return(Reg(r)) if r == current && !addends.is_empty())
            .then_some((first, addends))
    }

    pub(crate) fn closed_result(&self) -> Result<Option<i128>, String> {
        let mut fuel = 1_000_000;
        self.call(self.entry, &[], &mut fuel, 0)
    }

    fn call(
        &self,
        id: usize,
        args: &[Option<i128>],
        fuel: &mut usize,
        depth: usize,
    ) -> Result<Option<i128>, String> {
        let f = self.functions.get(&id).ok_or("missing machine function")?;
        let Parameters::Public(parameters) = &f.parameters else {
            return Err("protected input requires the hosted ABI".into());
        };
        if depth > 96 || args.len() != parameters.len() {
            return Err("invalid machine call".into());
        }
        let mut frame: HashMap<usize, Option<i128>> = args.iter().copied().enumerate().collect();
        let read = |frame: &HashMap<usize, Option<i128>>, r: Reg| {
            frame.get(&r.0).copied().ok_or("undefined machine register")
        };
        let number = |frame: &HashMap<usize, Option<i128>>, r: Reg| {
            read(frame, r)?.ok_or("machine operand carries no scalar value")
        };
        let mut pc = f.entry;
        loop {
            let block = &f.blocks[pc];
            *fuel = fuel
                .checked_sub(block.instructions.len() + 1)
                .ok_or("machine execution exceeds budget")?;
            for (dest, op) in &block.instructions {
                let value = match op {
                    Op::Copy(source) => read(&frame, *source)?,
                    Op::Receive(..) | Op::Publish(..) => {
                        return Err("aggregate execution requires result storage".into())
                    }
                    Op::Unit => None,
                    Op::Constant(v) => Some(v.value()),
                    Op::Negate(a) => {
                        Some(eval_negate(number(&frame, *a)?).ok_or("undefined machine negation")?)
                    }
                    Op::Call(id, regs) => {
                        let args = regs
                            .iter()
                            .map(|r| read(&frame, *r))
                            .collect::<Result<Vec<_>, _>>()?;
                        self.call(*id, &args, fuel, depth + 1)?
                    }
                    Op::Compare(op, a, b) => {
                        let (a, b) = (number(&frame, *a)?, number(&frame, *b)?);
                        Some(i128::from(match op {
                            Comparison::Equal => a == b,
                            Comparison::Unequal => a != b,
                            Comparison::Less => a < b,
                            Comparison::LessEqual => a <= b,
                            Comparison::Greater => a > b,
                            Comparison::GreaterEqual => a >= b,
                        }))
                    }
                    Op::Binary(op, a, b, family) => {
                        let a = number(&frame, *a)?;
                        let b = number(&frame, *b)?;
                        let res =
                            eval_arithmetic(*op, a, b).ok_or("undefined machine arithmetic")?;
                        if *family == NumFamily::Natural && res < 0 {
                            return Err("negative result in natural arithmetic".into());
                        }
                        Some(res)
                    }
                };
                frame.insert(dest.0, value);
            }
            pc = match block.end {
                End::DestroyInputAndReturn(_) => {
                    return Err("protected return in public function".into())
                }
                End::Enter(_) | End::Backedge(..) | End::Repeat => {
                    return Err("cyclic programs require inductive replay".into())
                }
                End::Return(r) => return Ok(read(&frame, r)?),
                End::Jump(target) => target,
                End::Branch(r, y, n) => match number(&frame, r)? {
                    0 => n,
                    1 => y,
                    _ => return Err("invalid machine guard".into()),
                },
            };
        }
    }

    #[cfg(test)]
    pub(crate) fn eval(&self, id: usize, args: &[i128]) -> Result<i128, String> {
        let mut fuel = 1_000_000;
        let args: Vec<_> = args.iter().copied().map(Some).collect();
        self.call(id, &args, &mut fuel, 0)?
            .ok_or_else(|| "expected a value-bearing test result".into())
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
        result_type: ValueType::Int(IntRep::U16),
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
        let make_regs = |n: usize, rep: IntRep| {
            vec![
                RegInfo {
                    ty: ValueType::Int(rep),
                    bounds: None,
                    class: Classification::Public,
                };
                n
            ]
        };
        for abi in [TargetAbi::WindowsX64, TargetAbi::SystemVAmd64] {
            let leaf = FrameLayout::compute(abi, &[], None).unwrap();
            assert_eq!(leaf.frame_size, 0);

            for slots in [1, 2, 5, 16, 40] {
                for calls in [None, Some(0), Some(4), Some(7)] {
                    let layout =
                        FrameLayout::compute(abi, &make_regs(slots, IntRep::U32), calls).unwrap();
                    assert_eq!(layout.frame_size % 16, 8);
                    assert!(layout.frame_size <= 4096);
                    if calls.is_some() {
                        assert!(layout.local_base >= abi.shadow_space());
                    }
                }
            }
            assert!(FrameLayout::compute(abi, &make_regs(2000, IntRep::U32), Some(2)).is_err());
        }
        let win = FrameLayout::compute(TargetAbi::WindowsX64, &make_regs(8, IntRep::U32), Some(7))
            .unwrap();
        assert_eq!(win.stack_param_offset(3), None);
        assert_eq!(win.stack_param_offset(4), Some(win.frame_size + 8 + 32));
        assert_eq!(win.outgoing_arg_offset(4), Some(32));

        let lin =
            FrameLayout::compute(TargetAbi::SystemVAmd64, &make_regs(8, IntRep::U32), Some(7))
                .unwrap();
        assert_eq!(lin.stack_param_offset(5), None);
        assert_eq!(lin.stack_param_offset(6), Some(lin.frame_size + 8));
        assert_eq!(lin.outgoing_arg_offset(6), Some(0));

        // Compact 1-byte / 2-byte / 4-byte / 8-byte alignment check.
        let mixed = [
            RegInfo {
                ty: ValueType::Int(IntRep::U8),
                bounds: None,
                class: Classification::Public,
            },
            RegInfo {
                ty: ValueType::Int(IntRep::I16),
                bounds: None,
                class: Classification::Public,
            },
            RegInfo {
                ty: ValueType::Int(IntRep::U32),
                bounds: None,
                class: Classification::Public,
            },
            RegInfo {
                ty: ValueType::Int(IntRep::I64),
                bounds: None,
                class: Classification::Public,
            },
        ];
        let compact = FrameLayout::compute(TargetAbi::SystemVAmd64, &mixed, None).unwrap();
        assert_eq!(
            (0..4)
                .map(|id| compact.local_offset(id).unwrap())
                .collect::<Vec<_>>(),
            vec![0, 2, 4, 8]
        );
        assert_eq!(compact.frame_size, 24);
    }

    #[test]
    fn machine_ir_validator_rejects_malformed_and_protected_mutations() {
        let base_func = |id: usize, blocks: Vec<BasicBlock>, reg_info: Vec<RegInfo>| Function {
            id,
            parameters: Parameters::Public(vec![]),
            result_type: ValueType::Int(IntRep::U8),
            reg_info,
            entry: 0,
            blocks,
        };
        let valid = Functions {
            entry: 1,
            order: vec![1],
            functions: HashMap::from([(
                1,
                base_func(
                    1,
                    vec![BasicBlock {
                        instructions: vec![(Reg(0), Op::Constant(Immediate::Int(7, IntRep::U8)))],
                        end: End::Return(Reg(0)),
                    }],
                    vec![RegInfo {
                        ty: ValueType::Int(IntRep::U8),
                        bounds: Some(Bounds::singleton(7)),
                        class: Classification::Public,
                    }],
                ),
            )]),
        };
        assert!(valid.validate().is_ok());

        let mut protected_reg = Functions {
            entry: 1,
            order: vec![1],
            functions: HashMap::from([(
                1,
                base_func(
                    1,
                    vec![BasicBlock {
                        instructions: vec![(Reg(0), Op::Constant(Immediate::Int(7, IntRep::U8)))],
                        end: End::Return(Reg(0)),
                    }],
                    vec![RegInfo {
                        ty: ValueType::Int(IntRep::U8),
                        bounds: Some(Bounds::singleton(7)),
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

        protected_reg.functions.get_mut(&1).unwrap().reg_info[0].class = Classification::Public;
        protected_reg.functions.get_mut(&1).unwrap().blocks[0]
            .instructions
            .clear();
        assert!(protected_reg.validate().is_err());
        assert!(matches!(
            protected_reg.compile(false),
            Err(EncodeError::Invalid(_))
        ));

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
                        bounds: None,
                        class: Classification::Public,
                    }],
                ),
            )]),
        };
        assert!(bad_type.validate().is_err());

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
                        ty: ValueType::Int(IntRep::U8),
                        bounds: None,
                        class: Classification::Public,
                    }],
                ),
            )]),
        };
        assert!(cyclic.validate().is_err());
    }
}
