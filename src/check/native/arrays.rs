//! First-class native representation, checked layout calculation, and lowering
//! for fixed-length arrays and nominal aggregates.
use super::{compare_strategy, Arithmetic, Bounds, CompareStrategy, Comparison, IntRep, NumFamily};
use crate::{
    check::{
        typed::{
            arrays as typed_arrays,
            records::{Operation, Step},
            Body, End, Instruction, Term, TermKind, TypedFunction, TypedProject,
        },
        Type,
    },
    council::{interval::domain, semantic::numeric::Coverage},
    Diagnostic,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// Maximum aligned stack frame size supported by single-guard-page probing.
pub const MAX_FRAME_BYTES: u32 = 4088;
/// Maximum type nesting depth for native layout calculation.
pub const MAX_LAYOUT_DEPTH: usize = 64;

/// Concrete native type preserving exact nominal identities, ordered dimensions,
/// and compact inferred numerical representations.
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum NativeType {
    Bool,
    Int {
        family: NumFamily,
        rep: IntRep,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refinement: Option<usize>,
    },
    Array {
        count: u128,
        element: Box<NativeType>,
    },
    Bundle {
        declaration: usize,
        fields: Vec<(usize, NativeType)>,
    },
    Either {
        declaration: usize,
        variants: Vec<(usize, Vec<(usize, NativeType)>)>,
    },
}

/// Checked physical layout of a `NativeType`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateLayout {
    pub size: u32,
    pub align: u32,
    pub stride: u32,
    pub tag_rep: Option<IntRep>,
    pub fields: Vec<FieldLayout>,
    pub variants: Vec<VariantLayout>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldLayout {
    pub id: usize,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantLayout {
    pub index: usize,
    pub fields: Vec<FieldLayout>,
}

impl AggregateLayout {
    pub fn field_offset(&self, variant: Option<usize>, field_id: usize) -> Option<u32> {
        match variant {
            None => self
                .fields
                .iter()
                .find(|f| f.id == field_id)
                .map(|f| f.offset),
            Some(v) => self
                .variants
                .iter()
                .find(|vl| vl.index == v)
                .and_then(|vl| vl.fields.iter().find(|f| f.id == field_id))
                .map(|f| f.offset),
        }
    }
}

fn align_up(offset: u32, align: u32) -> Result<u32, String> {
    if align == 0 || !align.is_power_of_two() {
        return Err("invalid native layout alignment".into());
    }
    offset
        .checked_next_multiple_of(align)
        .filter(|&v| v <= MAX_FRAME_BYTES)
        .ok_or_else(|| "native aggregate layout exceeds supported frame capacity".into())
}

impl NativeType {
    pub fn is_scalar(&self) -> bool {
        matches!(self, Self::Bool | Self::Int { .. })
    }

    pub fn is_aggregate(&self) -> bool {
        !self.is_scalar()
    }

    pub fn scalar_rep(&self) -> Option<IntRep> {
        match self {
            Self::Bool => Some(IntRep::U8),
            Self::Int { rep, .. } => Some(*rep),
            _ => None,
        }
    }

    /// Independently compute checked physical layout without enumerating array elements.
    pub fn layout(&self) -> Result<AggregateLayout, String> {
        self.layout_depth(0)
    }

    fn layout_depth(&self, depth: usize) -> Result<AggregateLayout, String> {
        if depth >= MAX_LAYOUT_DEPTH {
            return Err("native aggregate nesting exceeds supported depth".into());
        }
        match self {
            Self::Bool => Ok(AggregateLayout {
                size: 1,
                align: 1,
                stride: 0,
                tag_rep: None,
                fields: Vec::new(),
                variants: Vec::new(),
            }),
            Self::Int { rep, .. } => {
                let bytes = rep.bytes();
                Ok(AggregateLayout {
                    size: bytes,
                    align: bytes,
                    stride: 0,
                    tag_rep: None,
                    fields: Vec::new(),
                    variants: Vec::new(),
                })
            }
            Self::Array { count, element } => {
                let elem = element.layout_depth(depth + 1)?;
                let stride = elem.size;
                let align = elem.align;
                let size = if *count == 0 || stride == 0 {
                    0
                } else {
                    let n = u32::try_from(*count).map_err(|_| {
                        "native array layout exceeds supported frame capacity".to_owned()
                    })?;
                    n.checked_mul(stride)
                        .filter(|&s| s <= MAX_FRAME_BYTES)
                        .ok_or_else(|| {
                            "native array layout exceeds supported frame capacity".to_owned()
                        })?
                };
                Ok(AggregateLayout {
                    size,
                    align,
                    stride,
                    tag_rep: None,
                    fields: Vec::new(),
                    variants: Vec::new(),
                })
            }
            Self::Bundle { fields, .. } => {
                let mut cursor = 0u32;
                let mut align = 1u32;
                let mut laid_out = Vec::with_capacity(fields.len());
                for (id, fty) in fields {
                    let fl = fty.layout_depth(depth + 1)?;
                    let off = align_up(cursor, fl.align)?;
                    cursor = off
                        .checked_add(fl.size)
                        .filter(|&s| s <= MAX_FRAME_BYTES)
                        .ok_or_else(|| {
                            "native bundle layout exceeds supported frame capacity".to_owned()
                        })?;
                    align = align.max(fl.align);
                    laid_out.push(FieldLayout {
                        id: *id,
                        offset: off,
                        size: fl.size,
                        align: fl.align,
                    });
                }
                let size = align_up(cursor, align)?;
                Ok(AggregateLayout {
                    size,
                    align,
                    stride: 0,
                    tag_rep: None,
                    fields: laid_out,
                    variants: Vec::new(),
                })
            }
            Self::Either { variants, .. } => {
                if variants.is_empty() {
                    return Err("Either type requires at least one alternative".into());
                }
                let tag_rep = if variants.len() <= 256 {
                    IntRep::U8
                } else if variants.len() <= 65536 {
                    IntRep::U16
                } else {
                    return Err("Either variant count exceeds supported tag width".into());
                };
                let tag_size = tag_rep.bytes();
                let mut payload_align = 1u32;
                let mut raw_variants = Vec::with_capacity(variants.len());
                for (v_idx, v_fields) in variants {
                    let mut v_cursor = 0u32;
                    let mut v_align = 1u32;
                    let mut v_laid = Vec::with_capacity(v_fields.len());
                    for (fid, fty) in v_fields {
                        let fl = fty.layout_depth(depth + 1)?;
                        let off = align_up(v_cursor, fl.align)?;
                        v_cursor = off
                            .checked_add(fl.size)
                            .filter(|&s| s <= MAX_FRAME_BYTES)
                            .ok_or_else(|| {
                                "native Either payload exceeds supported frame capacity".to_owned()
                            })?;
                        v_align = v_align.max(fl.align);
                        v_laid.push(FieldLayout {
                            id: *fid,
                            offset: off,
                            size: fl.size,
                            align: fl.align,
                        });
                    }
                    payload_align = payload_align.max(v_align);
                    raw_variants.push((*v_idx, v_cursor, v_laid));
                }
                let align = tag_size.max(payload_align);
                let payload_base = align_up(tag_size, payload_align)?;
                let mut max_end = tag_size;
                let mut laid_variants = Vec::with_capacity(raw_variants.len());
                for (v_idx, v_size, mut v_laid) in raw_variants {
                    for f in &mut v_laid {
                        f.offset = payload_base
                            .checked_add(f.offset)
                            .filter(|&s| s <= MAX_FRAME_BYTES)
                            .ok_or_else(|| {
                                "native Either field offset exceeds supported frame capacity"
                                    .to_owned()
                            })?;
                    }
                    let end = if v_size == 0 {
                        tag_size
                    } else {
                        payload_base
                            .checked_add(v_size)
                            .filter(|&s| s <= MAX_FRAME_BYTES)
                            .ok_or_else(|| {
                                "native Either layout exceeds supported frame capacity".to_owned()
                            })?
                    };
                    max_end = max_end.max(end);
                    laid_variants.push(VariantLayout {
                        index: v_idx,
                        fields: v_laid,
                    });
                }
                let size = align_up(max_end, align)?;
                Ok(AggregateLayout {
                    size,
                    align,
                    stride: 0,
                    tag_rep: Some(tag_rep),
                    fields: Vec::new(),
                    variants: laid_variants,
                })
            }
        }
    }
}

/// Embedded project evidence for standalone verification without source files or Z3.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayModuleEvidence {
    pub names: Vec<String>,
    pub start: usize,
    pub source: String,
    pub imports: BTreeMap<String, usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayProjectEvidence {
    pub modules: Vec<ArrayModuleEvidence>,
}

/// First-class native semantic IR for verified array and composite programs.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayNativeProgram {
    pub source_digest: [u8; 32],
    pub entry: usize,
    pub entry_return_bounds: Bounds,
    pub functions: Vec<ArrayFunction>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayFunction {
    pub id: usize,
    pub module: usize,
    pub exported: bool,
    pub parameters: Vec<ArrayParam>,
    pub result: NativeType,
    pub body: ArrayBlock,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayParam {
    pub id: usize,
    pub ty: NativeType,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayBlock {
    pub stmts: Vec<ArrayStmt>,
    pub exit: ArrayExit,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum ArrayStmt {
    Bind {
        binding: usize,
        version: usize,
        writable: bool,
        ty: NativeType,
        value: ArrayExpr,
    },
    SetWhole {
        binding: usize,
        previous: usize,
        version: usize,
        ty: NativeType,
        value: ArrayExpr,
    },
    SetPath {
        binding: usize,
        previous: usize,
        version: usize,
        owner_ty: NativeType,
        steps: Vec<ArrayPathStep>,
        value_ty: NativeType,
        value: ArrayExpr,
    },
    Branch {
        site: usize,
        condition: ArrayExpr,
        yes: Box<ArrayBlock>,
        no: Box<ArrayBlock>,
        joins: Vec<ArrayJoin>,
    },
    Loop {
        site: usize,
        carried: Vec<ArrayCarry>,
        condition: ArrayExpr,
        body: Box<ArrayBlock>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayJoin {
    pub binding: usize,
    pub version: usize,
    pub ty: NativeType,
    pub incoming: [Option<usize>; 2],
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArrayCarry {
    pub binding: usize,
    pub input: usize,
    pub output: usize,
    pub ty: NativeType,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum ArrayExit {
    Return(ArrayExpr),
    Break(Vec<(usize, usize)>),
    Continue(Vec<(usize, usize)>),
    Resume,
    Unreachable,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum ArrayPathStep {
    Index {
        index: Box<ArrayExpr>,
        index_rep: IntRep,
        count: u128,
        element_ty: NativeType,
    },
    Field {
        declaration: usize,
        variant: Option<usize>,
        field: usize,
        field_ty: NativeType,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum ArrayExpr {
    Constant {
        value: i128,
        family: NumFamily,
        rep: IntRep,
    },
    Bool(bool),
    Local {
        binding: usize,
        version: usize,
        ty: NativeType,
    },
    Negate {
        operand: Box<ArrayExpr>,
        rep: IntRep,
    },
    Binary {
        op: Arithmetic,
        family: NumFamily,
        left: Box<ArrayExpr>,
        right: Box<ArrayExpr>,
        rep: IntRep,
    },
    Compare {
        op: Comparison,
        signed: bool,
        left: Box<ArrayExpr>,
        right: Box<ArrayExpr>,
    },
    Call {
        callee: usize,
        args: Vec<ArrayExpr>,
        result_ty: NativeType,
    },
    ArrayLit {
        ty: NativeType,
        items: Vec<ArrayExpr>,
    },
    Build {
        ty: NativeType,
        variant: Option<usize>,
        fields: Vec<(usize, ArrayExpr)>,
    },
    ReadPath {
        binding: usize,
        version: usize,
        owner_ty: NativeType,
        steps: Vec<ArrayPathStep>,
        result_ty: NativeType,
    },
    PathLength {
        indices: Vec<ArrayExpr>,
        count: u128,
        rep: IntRep,
    },
    TestVariant {
        input: Box<ArrayExpr>,
        input_ty: NativeType,
        variant: usize,
        equal: bool,
    },
}

impl ArrayExpr {
    pub fn ty(&self) -> NativeType {
        match self {
            Self::Constant { family, rep, .. } => NativeType::Int {
                family: *family,
                rep: *rep,
                refinement: None,
            },
            Self::Bool(_) | Self::Compare { .. } | Self::TestVariant { .. } => NativeType::Bool,
            Self::Local { ty, .. } | Self::ArrayLit { ty, .. } | Self::Build { ty, .. } => {
                ty.clone()
            }
            Self::Negate { rep, .. } => NativeType::Int {
                family: NumFamily::Integer,
                rep: *rep,
                refinement: None,
            },
            Self::Binary { family, rep, .. } => NativeType::Int {
                family: *family,
                rep: *rep,
                refinement: None,
            },
            Self::Call { result_ty, .. } | Self::ReadPath { result_ty, .. } => result_ty.clone(),
            Self::PathLength { rep, .. } => NativeType::Int {
                family: NumFamily::Natural,
                rep: *rep,
                refinement: None,
            },
        }
    }
}

/// Encode `A1` payload: `b"A1" || evidence_len (u32 LE) || evidence_json || program_json`.
pub fn encode_a1_subject(
    evidence: &ArrayProjectEvidence,
    program: &ArrayNativeProgram,
) -> Result<Vec<u8>, String> {
    let ev_bytes = serde_json::to_vec(evidence).map_err(|e| e.to_string())?;
    let ev_len =
        u32::try_from(ev_bytes.len()).map_err(|_| "array project evidence exceeds size budget")?;
    let prog_bytes = serde_json::to_vec(program).map_err(|e| e.to_string())?;
    let mut out = Vec::with_capacity(6 + ev_bytes.len() + prog_bytes.len());
    out.extend_from_slice(b"A1");
    out.extend_from_slice(&ev_len.to_le_bytes());
    out.extend_from_slice(&ev_bytes);
    out.extend_from_slice(&prog_bytes);
    Ok(out)
}

/// Decode `A1` payload and require canonical JSON encoding.
pub fn decode_a1_subject(
    subject: &[u8],
) -> Result<(ArrayProjectEvidence, ArrayNativeProgram), String> {
    if subject.len() < 6 || &subject[0..2] != b"A1" {
        return Err("invalid A1 array evidence header".into());
    }
    let ev_len = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
    if ev_len == 0 || 6 + ev_len > subject.len() {
        return Err("invalid A1 array project evidence length".into());
    }
    let ev_bytes = &subject[6..6 + ev_len];
    let prog_bytes = &subject[6 + ev_len..];
    let evidence: ArrayProjectEvidence =
        serde_json::from_slice(ev_bytes).map_err(|_| "malformed A1 project evidence")?;
    if serde_json::to_vec(&evidence).map_err(|e| e.to_string())? != ev_bytes {
        return Err("noncanonical A1 project evidence".into());
    }
    let program: ArrayNativeProgram =
        serde_json::from_slice(prog_bytes).map_err(|_| "malformed A1 native program")?;
    if serde_json::to_vec(&program).map_err(|e| e.to_string())? != prog_bytes {
        return Err("noncanonical A1 native program".into());
    }
    Ok((evidence, program))
}

type LeafKey = (usize, Vec<usize>);

type VariantKey = (usize, Vec<usize>, usize);

struct Lowerer<'a, 'r> {
    typed: &'r TypedProject<'a>,
    coverage: &'r Coverage,
    /// Combined verified bounds for every unrefined numeric leaf of each owner
    /// (binding declaration offset or function declaration offset for return values).
    leaf_bounds: BTreeMap<LeafKey, Bounds>,
    /// Either alternatives `(owner, path_to_either, variant_index)` proved constructed
    /// directly or reachable through copy/call/return/path edges.
    constructed_variants: BTreeSet<VariantKey>,
    /// Copy edges `(dst_owner, dst_prefix, src_owner, src_prefix)` for fixed-point
    /// bound and active-variant propagation across copies, snapshots, and returns.
    copy_edges: Vec<(usize, Vec<usize>, usize, Vec<usize>)>,
}

fn join_opt_bounds(map: &mut BTreeMap<LeafKey, Bounds>, key: LeafKey, b: Bounds) {
    map.entry(key)
        .and_modify(|old| {
            old.lo = old.lo.min(b.lo);
            old.hi = old.hi.max(b.hi);
        })
        .or_insert(b);
}

impl<'a, 'r> Lowerer<'a, 'r> {
    fn push_edge(
        &mut self,
        dst_owner: usize,
        dst_prefix: Vec<usize>,
        src_owner: usize,
        src_prefix: Vec<usize>,
        bidirectional: bool,
    ) {
        // Scalar returns travel by value. Their proved hull already covers
        // every returning edge. A selected element's shared storage may be
        // wider than that hull and must not redefine the return contract.
        if !bidirectional
            && dst_prefix.is_empty()
            && self.coverage.inferred_returns().contains_key(&dst_owner)
        {
            return;
        }
        if dst_owner == src_owner && dst_prefix == src_prefix {
            return;
        }
        if bidirectional {
            self.copy_edges
                .push((src_owner, src_prefix.clone(), dst_owner, dst_prefix.clone()));
        }
        self.copy_edges
            .push((dst_owner, dst_prefix, src_owner, src_prefix));
    }

    fn collect_all(&mut self) -> Result<(), Diagnostic> {
        for f in &self.typed.functions {
            let fn_id = f.contract.name.offset;
            for (p, _) in &f.contract.parameters {
                if let Some(&b) = self.coverage.version_bounds.get(&p.name.offset) {
                    join_opt_bounds(&mut self.leaf_bounds, (p.name.offset, vec![]), b);
                }
            }
            if let Some(&b) = self.coverage.inferred_returns().get(&fn_id) {
                join_opt_bounds(&mut self.leaf_bounds, (fn_id, vec![]), b);
            }
            self.collect_body(&f.body, fn_id);
        }

        propagate_fixed_point(
            &mut self.leaf_bounds,
            &mut self.constructed_variants,
            &self.copy_edges,
            crate::budget::GENERIC_WORK,
        )
        .map(|_| ())
    }

    fn collect_body(&mut self, body: &Body<'a>, fn_id: usize) {
        for stmt in &body.statements {
            match stmt {
                Instruction::Bind(decl, value) => {
                    let owner = decl.name.offset;
                    if let Some(&b) = self.coverage.version_bounds.get(&owner) {
                        join_opt_bounds(&mut self.leaf_bounds, (owner, vec![]), b);
                    }
                    self.collect_term_into(owner, &[], value);
                }
                Instruction::Set(target, value) => {
                    let owner = target.declaration.name.offset;
                    if let Some(&b) = self.coverage.version_bounds.get(&target.site.offset) {
                        join_opt_bounds(&mut self.leaf_bounds, (owner, vec![]), b);
                    }
                    match &value.kind {
                        TermKind::Update(u) => {
                            let prefix = vec![0; u.position.indices().count()];
                            self.collect_term_into(owner, &prefix, &u.value);
                        }
                        TermKind::Record(op) => {
                            if let Operation::Path {
                                steps,
                                value: Some(v),
                                ..
                            } = op.as_ref()
                            {
                                let mut prefix = Vec::new();
                                for s in steps {
                                    match s {
                                        Step::Index(..) => prefix.push(0),
                                        Step::Field(_, f) => prefix.push(f.offset),
                                        Step::Length(_) => {}
                                    }
                                }
                                self.collect_term_into(owner, &prefix, v);
                            } else {
                                self.collect_term_into(owner, &[], value);
                            }
                        }
                        _ => self.collect_term_into(owner, &[], value),
                    }
                }
                Instruction::Branch { branch, joins, .. } => {
                    let flow = self.coverage.branch_flow(fn_id, branch);
                    self.collect_arms(branch, fn_id);
                    if !flow.continues() {
                        return;
                    }
                    for j in joins {
                        if let Some(&b) = self.coverage.version_bounds.get(&j.version) {
                            join_opt_bounds(&mut self.leaf_bounds, (j.binding, vec![]), b);
                        }
                    }
                }
                Instruction::Loop {
                    body: lbody,
                    carried,
                    ..
                } => {
                    for c in carried {
                        for v in [c.input, c.output] {
                            if let Some(&b) = self.coverage.version_bounds.get(&v) {
                                join_opt_bounds(&mut self.leaf_bounds, (c.binding, vec![]), b);
                            }
                        }
                    }
                    self.collect_body(lbody, fn_id);
                }
                Instruction::Close { .. } => {}
            }
        }
        match &body.exit {
            End::Return { value, .. } => self.collect_term_into(fn_id, &[], value),
            branch => self.collect_arms(branch, fn_id),
        }
    }

    fn collect_arms(&mut self, branch: &End<'a>, fn_id: usize) {
        if let Some(arms) = branch.arms() {
            let flow = self.coverage.branch_flow(fn_id, branch);
            for (body, entered) in arms.into_iter().zip(flow.entered) {
                if entered {
                    self.collect_body(body, fn_id);
                }
            }
        }
    }

    fn collect_term_into(&mut self, owner: usize, prefix: &[usize], term: &Term<'a>) {
        if let Some(&b) = self.coverage.expr_bounds.get(&term.site.offset) {
            join_opt_bounds(&mut self.leaf_bounds, (owner, prefix.to_vec()), b);
        }
        let is_agg = matches!(term.ty, Type::Array(_) | Type::Record(_));
        match &term.kind {
            TermKind::Array(items) => {
                let mut child = prefix.to_vec();
                child.push(0);
                for (_, item) in items {
                    self.collect_term_into(owner, &child, item);
                }
            }
            TermKind::Read(local) => {
                self.push_edge(
                    owner,
                    prefix.to_vec(),
                    local.declaration.name.offset,
                    vec![],
                    is_agg,
                );
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                let callee = &self.typed.functions[*target];
                let callee_id = callee.contract.name.offset;
                for (arg, (param, _)) in arguments.iter().zip(&callee.contract.parameters) {
                    self.collect_term_into(param.name.offset, &[], arg);
                }
                self.push_edge(owner, prefix.to_vec(), callee_id, vec![], is_agg);
            }
            TermKind::Select(sel) => {
                let src_prefix = vec![0; sel.indices().count()];
                self.push_edge(
                    owner,
                    prefix.to_vec(),
                    sel.owner.declaration.name.offset,
                    src_prefix,
                    is_agg,
                );
            }
            TermKind::Record(op) => match op.as_ref() {
                Operation::Build {
                    variant, fields, ..
                } => {
                    if let Some(vi) = variant {
                        self.constructed_variants
                            .insert((owner, prefix.to_vec(), *vi));
                    }
                    for (_, fdecl, val) in fields {
                        let mut child = prefix.to_vec();
                        child.push(fdecl.offset);
                        self.collect_term_into(owner, &child, val);
                    }
                }
                Operation::Path {
                    owner: src,
                    steps,
                    value: None,
                } => {
                    let mut src_prefix = Vec::new();
                    for s in steps {
                        match s {
                            Step::Index(..) => src_prefix.push(0),
                            Step::Field(_, f) => src_prefix.push(f.offset),
                            Step::Length(_) => {}
                        }
                    }
                    self.push_edge(
                        owner,
                        prefix.to_vec(),
                        src.declaration.name.offset,
                        src_prefix,
                        is_agg,
                    );
                }
                Operation::Test { input, .. } => {
                    self.collect_term_into(input.site.offset, &[], input);
                }
                _ => {}
            },
            _ => {}
        }
    }

    fn resolve_type(
        &self,
        ty: Type<'a>,
        owner: Option<usize>,
        prefix: &mut Vec<usize>,
        site: crate::lexer::Token<'a>,
        physically_absent: bool,
    ) -> Result<NativeType, Diagnostic> {
        match ty {
            Type::Bool => Ok(NativeType::Bool),
            Type::Num(family, Some(r)) => {
                let d = domain(r).ok_or_else(|| {
                    site.property("F1105", "bounds", "refinement lacks finite bounds")
                })?;
                let rep = IntRep::for_bounds(d.range.bounds()).ok_or_else(|| {
                    site.property(
                        "F1105",
                        "bounds",
                        "refinement exceeds supported 64-bit representation",
                    )
                })?;
                Ok(NativeType::Int {
                    family,
                    rep,
                    refinement: Some(r.name.offset),
                })
            }
            Type::Num(family, None) => {
                let bounds = owner
                    .and_then(|o| self.leaf_bounds.get(&(o, prefix.clone())).copied())
                    .or_else(|| self.coverage.expr_bounds.get(&site.offset).copied());
                let rep = match bounds {
                    Some(b) => IntRep::for_bounds(b).ok_or_else(|| {
                        site.property(
                            "F1105",
                            "bounds",
                            "inferred bounds exceed supported 64-bit representation",
                        )
                    })?,
                    None if physically_absent => match family {
                        NumFamily::Natural => IntRep::U8,
                        NumFamily::Integer => IntRep::I8,
                    },
                    None => {
                        return Err(site.property(
                            "F1105",
                            "bounds",
                            "missing verified numerical bounds for native representation",
                        ));
                    }
                };
                Ok(NativeType::Int {
                    family,
                    rep,
                    refinement: None,
                })
            }
            Type::Array(shape) => {
                let absent = physically_absent || shape.count == 0;
                prefix.push(0);
                let element = self.resolve_type(shape.element.ty(), owner, prefix, site, absent)?;
                prefix.pop();
                Ok(NativeType::Array {
                    count: shape.count,
                    element: Box::new(element),
                })
            }
            Type::Record(d) => {
                if d.variants.is_empty() {
                    let mut fields = Vec::with_capacity(d.fields.len());
                    for &(f, _) in &d.fields {
                        let fty = self.typed.records.fields[&f.offset];
                        prefix.push(f.offset);
                        let resolved =
                            self.resolve_type(fty, owner, prefix, f, physically_absent)?;
                        prefix.pop();
                        fields.push((f.offset, resolved));
                    }
                    Ok(NativeType::Bundle {
                        declaration: d.name.offset,
                        fields,
                    })
                } else {
                    let mut variants = Vec::with_capacity(d.variants.len());
                    for (v_idx, (_, vfields)) in d.variants.iter().enumerate() {
                        // An Either alternative's unrefined leaves are physically absent only
                        // when the enclosing array is empty or this alternative is proved never
                        // constructed for `owner` (across all direct builds, copies, and returns).
                        let variant_absent = physically_absent
                            || owner.is_some_and(|o| {
                                !self
                                    .constructed_variants
                                    .contains(&(o, prefix.clone(), v_idx))
                            });
                        let mut fields = Vec::with_capacity(vfields.len());
                        for &(f, _) in vfields {
                            let fty = self.typed.records.fields[&f.offset];
                            prefix.push(f.offset);
                            let resolved =
                                self.resolve_type(fty, owner, prefix, f, variant_absent)?;
                            prefix.pop();
                            fields.push((f.offset, resolved));
                        }
                        variants.push((v_idx, fields));
                    }
                    Ok(NativeType::Either {
                        declaration: d.name.offset,
                        variants,
                    })
                }
            }
            _ => Err(site.error("unsupported native array type")),
        }
    }

    fn binding_type(
        &self,
        owner: usize,
        ty: Type<'a>,
        site: crate::lexer::Token<'a>,
    ) -> Result<NativeType, Diagnostic> {
        let mut prefix = Vec::new();
        let resolved = self.resolve_type(ty, Some(owner), &mut prefix, site, false)?;
        resolved
            .layout()
            .map_err(|msg| site.property("F1502", "resource-limit", msg))?;
        Ok(resolved)
    }

    fn expr_rep(&self, term: &Term<'a>, family: NumFamily) -> Result<IntRep, Diagnostic> {
        let bounds = self
            .coverage
            .expr_bounds
            .get(&term.site.offset)
            .copied()
            .or_else(|| {
                if let Type::Num(_, Some(r)) = term.ty {
                    domain(r).map(|d| d.range.bounds())
                } else {
                    None
                }
            })
            .ok_or_else(|| {
                term.site.property(
                    "F1105",
                    "bounds",
                    "missing verified bounds for native array expression",
                )
            })?;
        let _ = family;
        IntRep::for_bounds(bounds).ok_or_else(|| {
            term.site.property(
                "F1105",
                "bounds",
                "expression exceeds supported 64-bit native representation",
            )
        })
    }

    fn lower_function(
        &self,
        f: &TypedFunction<'a>,
        fn_types: &HashMap<usize, NativeType>,
    ) -> Result<ArrayFunction, Diagnostic> {
        let fn_id = f.contract.name.offset;
        let mut parameters = Vec::with_capacity(f.contract.parameters.len());
        for (p, _) in &f.contract.parameters {
            let ty = self.binding_type(p.name.offset, p.ty, p.name)?;
            parameters.push(ArrayParam {
                id: p.name.offset,
                ty,
            });
        }
        let result = fn_types[&fn_id].clone();
        let body = self.lower_block(&f.body, fn_id, fn_types)?;
        Ok(ArrayFunction {
            id: fn_id,
            module: f.contract.module,
            exported: f.contract.exported,
            parameters,
            result,
            body,
        })
    }

    fn lower_arm(
        &self,
        entered: bool,
        body: &Body<'a>,
        fn_id: usize,
        fn_types: &HashMap<usize, NativeType>,
    ) -> Result<ArrayBlock, Diagnostic> {
        if entered {
            self.lower_block(body, fn_id, fn_types)
        } else {
            Ok(ArrayBlock {
                stmts: Vec::new(),
                exit: ArrayExit::Unreachable,
            })
        }
    }

    fn lower_block(
        &self,
        body: &Body<'a>,
        fn_id: usize,
        fn_types: &HashMap<usize, NativeType>,
    ) -> Result<ArrayBlock, Diagnostic> {
        let mut stmts = Vec::with_capacity(body.statements.len());
        for stmt in &body.statements {
            match stmt {
                Instruction::Bind(decl, value) => {
                    let ty = self.binding_type(decl.name.offset, decl.ty, decl.name)?;
                    let lowered = self.lower_expr(value, Some(&ty), fn_types)?;
                    stmts.push(ArrayStmt::Bind {
                        binding: decl.name.offset,
                        version: decl.name.offset,
                        writable: decl.writable,
                        ty,
                        value: lowered,
                    });
                }
                Instruction::Set(target, value) => {
                    let owner_id = target.declaration.name.offset;
                    let owner_ty =
                        self.binding_type(owner_id, target.declaration.ty, target.site)?;
                    match &value.kind {
                        TermKind::Update(u) => {
                            let (steps, val_ty) =
                                self.lower_selection_steps(&u.position, &owner_ty, fn_types)?;
                            let lowered_val = self.lower_expr(&u.value, Some(&val_ty), fn_types)?;
                            stmts.push(ArrayStmt::SetPath {
                                binding: owner_id,
                                previous: target.version,
                                version: target.site.offset,
                                owner_ty,
                                steps,
                                value_ty: val_ty,
                                value: lowered_val,
                            });
                        }
                        TermKind::Record(op) => {
                            if let Operation::Path {
                                steps,
                                value: Some(v),
                                ..
                            } = op.as_ref()
                            {
                                let (lsteps, val_ty) = self.lower_record_steps(
                                    steps,
                                    &owner_ty,
                                    target.site,
                                    fn_types,
                                )?;
                                let lowered_val = self.lower_expr(v, Some(&val_ty), fn_types)?;
                                stmts.push(ArrayStmt::SetPath {
                                    binding: owner_id,
                                    previous: target.version,
                                    version: target.site.offset,
                                    owner_ty,
                                    steps: lsteps,
                                    value_ty: val_ty,
                                    value: lowered_val,
                                });
                            } else {
                                let lowered = self.lower_expr(value, Some(&owner_ty), fn_types)?;
                                stmts.push(ArrayStmt::SetWhole {
                                    binding: owner_id,
                                    previous: target.version,
                                    version: target.site.offset,
                                    ty: owner_ty,
                                    value: lowered,
                                });
                            }
                        }
                        _ => {
                            let lowered = self.lower_expr(value, Some(&owner_ty), fn_types)?;
                            stmts.push(ArrayStmt::SetWhole {
                                binding: owner_id,
                                previous: target.version,
                                version: target.site.offset,
                                ty: owner_ty,
                                value: lowered,
                            });
                        }
                    }
                }
                Instruction::Branch {
                    site,
                    branch,
                    joins,
                } => {
                    let flow = self.coverage.branch_flow(fn_id, branch);
                    let (condition, yes, no) = match branch.as_ref() {
                        End::When { condition, yes, no } => (
                            self.lower_expr(condition, Some(&NativeType::Bool), fn_types)?,
                            self.lower_arm(flow.entered[0], yes, fn_id, fn_types)?,
                            self.lower_arm(flow.entered[1], no, fn_id, fn_types)?,
                        ),
                        End::If {
                            local,
                            comparison,
                            bound,
                            yes,
                            no,
                        } => {
                            let lty = self.binding_type(
                                local.declaration.name.offset,
                                local.declaration.ty,
                                local.site,
                            )?;
                            let family = match lty {
                                NativeType::Int { family, .. } => family,
                                _ => return Err(site.error("expected numeric guard")),
                            };
                            let lbounds = self
                                .coverage
                                .version_bounds
                                .get(&local.version)
                                .copied()
                                .ok_or_else(|| site.error("missing guard bounds"))?;
                            let rbounds = Bounds::singleton(*bound);
                            let strat = compare_strategy(lbounds, rbounds)
                                .ok_or_else(|| site.error("incompatible guard comparison"))?;
                            let rrep = IntRep::for_bounds(rbounds)
                                .ok_or_else(|| site.error("guard bound exceeds 64-bit"))?;
                            let cond = ArrayExpr::Compare {
                                op: *comparison,
                                signed: strat == CompareStrategy::Signed64,
                                left: Box::new(ArrayExpr::Local {
                                    binding: local.declaration.name.offset,
                                    version: local.version,
                                    ty: lty,
                                }),
                                right: Box::new(ArrayExpr::Constant {
                                    value: *bound,
                                    family,
                                    rep: rrep,
                                }),
                            };
                            (
                                cond,
                                self.lower_arm(flow.entered[0], yes, fn_id, fn_types)?,
                                self.lower_arm(flow.entered[1], no, fn_id, fn_types)?,
                            )
                        }
                        _ => return Err(site.error("unsupported branch form in array module")),
                    };
                    let mut ljoins = Vec::with_capacity(joins.len());
                    for j in joins.iter().filter(|_| flow.continues()) {
                        let jty = self.join_type(j.binding, j.family, *site)?;
                        ljoins.push(ArrayJoin {
                            binding: j.binding,
                            version: j.version,
                            ty: jty,
                            incoming: flow.incoming(j.incoming),
                        });
                    }
                    stmts.push(ArrayStmt::Branch {
                        site: site.offset,
                        condition,
                        yes: Box::new(yes),
                        no: Box::new(no),
                        joins: ljoins,
                    });
                    if !flow.continues() {
                        return Ok(ArrayBlock {
                            stmts,
                            exit: ArrayExit::Unreachable,
                        });
                    }
                }
                Instruction::Loop {
                    site,
                    condition,
                    body: lbody,
                    carried,
                } => {
                    let cond = self.lower_expr(condition, Some(&NativeType::Bool), fn_types)?;
                    let lowered_body = if self
                        .coverage
                        .cycles
                        .get(&site.offset)
                        .is_some_and(|c| c.empty)
                    {
                        ArrayBlock {
                            stmts: Vec::new(),
                            exit: ArrayExit::Unreachable,
                        }
                    } else {
                        self.lower_block(lbody, fn_id, fn_types)?
                    };
                    let mut lcarried = Vec::with_capacity(carried.len());
                    for c in carried {
                        let cty = self.binding_type(
                            c.binding,
                            self.find_binding_type(c.binding, *site)?,
                            *site,
                        )?;
                        lcarried.push(ArrayCarry {
                            binding: c.binding,
                            input: c.input,
                            output: c.output,
                            ty: cty,
                        });
                    }
                    stmts.push(ArrayStmt::Loop {
                        site: site.offset,
                        carried: lcarried,
                        condition: cond,
                        body: Box::new(lowered_body),
                    });
                }
                Instruction::Close { .. } => {
                    return Err(Diagnostic(
                        0,
                        1,
                        "resource operations are unsupported in native array programs".into(),
                    ));
                }
            }
        }
        let exit = match &body.exit {
            End::Return { value, trusted } => {
                if trusted.is_some() {
                    return Err(value
                        .site
                        .error("shadow returns are unsupported in native array programs"));
                }
                let expected = &fn_types[&fn_id];
                ArrayExit::Return(self.lower_expr(value, Some(expected), fn_types)?)
            }
            End::Transfer {
                leaves, versions, ..
            } => {
                let pairs = versions.iter().map(|(&k, &v)| (k, v)).collect();
                if *leaves {
                    ArrayExit::Break(pairs)
                } else {
                    ArrayExit::Continue(pairs)
                }
            }
            End::Fallthrough { .. } => ArrayExit::Resume,
            End::Unreachable(_) => ArrayExit::Unreachable,
            End::When { condition, yes, no } => {
                let cond = self.lower_expr(condition, Some(&NativeType::Bool), fn_types)?;
                let flow = self.coverage.branch_flow(fn_id, &body.exit);
                let lyes = self.lower_arm(flow.entered[0], yes, fn_id, fn_types)?;
                let lno = self.lower_arm(flow.entered[1], no, fn_id, fn_types)?;
                stmts.push(ArrayStmt::Branch {
                    site: condition.site.offset,
                    condition: cond,
                    yes: Box::new(lyes),
                    no: Box::new(lno),
                    joins: Vec::new(),
                });
                ArrayExit::Resume
            }
            End::If {
                local,
                comparison,
                bound,
                yes,
                no,
            } => {
                let lty = self.binding_type(
                    local.declaration.name.offset,
                    local.declaration.ty,
                    local.site,
                )?;
                let family = match lty {
                    NativeType::Int { family, .. } => family,
                    _ => return Err(local.site.error("expected numeric guard")),
                };
                let lbounds = self
                    .coverage
                    .version_bounds
                    .get(&local.version)
                    .copied()
                    .ok_or_else(|| local.site.error("missing guard bounds"))?;
                let rbounds = Bounds::singleton(*bound);
                let strat = compare_strategy(lbounds, rbounds)
                    .ok_or_else(|| local.site.error("incompatible guard comparison"))?;
                let rrep = IntRep::for_bounds(rbounds)
                    .ok_or_else(|| local.site.error("guard bound exceeds 64-bit"))?;
                let cond = ArrayExpr::Compare {
                    op: *comparison,
                    signed: strat == CompareStrategy::Signed64,
                    left: Box::new(ArrayExpr::Local {
                        binding: local.declaration.name.offset,
                        version: local.version,
                        ty: lty,
                    }),
                    right: Box::new(ArrayExpr::Constant {
                        value: *bound,
                        family,
                        rep: rrep,
                    }),
                };
                let flow = self.coverage.branch_flow(fn_id, &body.exit);
                let lyes = self.lower_arm(flow.entered[0], yes, fn_id, fn_types)?;
                let lno = self.lower_arm(flow.entered[1], no, fn_id, fn_types)?;
                stmts.push(ArrayStmt::Branch {
                    site: local.site.offset,
                    condition: cond,
                    yes: Box::new(lyes),
                    no: Box::new(lno),
                    joins: Vec::new(),
                });
                ArrayExit::Resume
            }
            End::Open { .. } => {
                return Err(Diagnostic(
                    0,
                    1,
                    "file operations are unsupported in native array programs".into(),
                ));
            }
        };
        Ok(ArrayBlock { stmts, exit })
    }

    fn find_binding_type(
        &self,
        binding: usize,
        site: crate::lexer::Token<'a>,
    ) -> Result<Type<'a>, Diagnostic> {
        fn scan_body<'a>(body: &Body<'a>, target: usize) -> Option<Type<'a>> {
            for stmt in &body.statements {
                match stmt {
                    Instruction::Bind(decl, _) if decl.name.offset == target => {
                        return Some(decl.ty);
                    }
                    Instruction::Branch { branch, .. } => match branch.as_ref() {
                        End::When { yes, no, .. } | End::If { yes, no, .. } => {
                            if let Some(t) =
                                scan_body(yes, target).or_else(|| scan_body(no, target))
                            {
                                return Some(t);
                            }
                        }
                        _ => {}
                    },
                    Instruction::Loop { body, .. } => {
                        if let Some(t) = scan_body(body, target) {
                            return Some(t);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        for f in &self.typed.functions {
            for (p, _) in &f.contract.parameters {
                if p.name.offset == binding {
                    return Ok(p.ty);
                }
            }
            if let Some(t) = scan_body(&f.body, binding) {
                return Ok(t);
            }
        }
        Err(site.error("unknown binding in native array lowering"))
    }

    fn join_type(
        &self,
        binding: usize,
        _family: Option<NumFamily>,
        site: crate::lexer::Token<'a>,
    ) -> Result<NativeType, Diagnostic> {
        let ty = self.find_binding_type(binding, site)?;
        self.binding_type(binding, ty, site)
    }

    fn lower_selection_steps(
        &self,
        sel: &typed_arrays::Selection<'a>,
        owner_ty: &NativeType,
        fn_types: &HashMap<usize, NativeType>,
    ) -> Result<(Vec<ArrayPathStep>, NativeType), Diagnostic> {
        let mut cur_ty = owner_ty.clone();
        let mut steps = Vec::new();
        for idx_term in sel.indices() {
            let NativeType::Array { count, element } = cur_ty else {
                return Err(sel.open.error("expected array in native selection"));
            };
            let idx_family = match idx_term.ty {
                Type::Num(f, _) => f,
                _ => return Err(idx_term.site.error("expected numeric index")),
            };
            let idx_rep = self.expr_rep(idx_term, idx_family)?;
            let lowered_idx = self.lower_expr(idx_term, None, fn_types)?;
            let elem_ty = (*element).clone();
            steps.push(ArrayPathStep::Index {
                index: Box::new(lowered_idx),
                index_rep: idx_rep,
                count,
                element_ty: elem_ty.clone(),
            });
            cur_ty = elem_ty;
        }
        Ok((steps, cur_ty))
    }

    fn lower_record_steps(
        &self,
        steps: &[Step<'a>],
        owner_ty: &NativeType,
        site: crate::lexer::Token<'a>,
        fn_types: &HashMap<usize, NativeType>,
    ) -> Result<(Vec<ArrayPathStep>, NativeType), Diagnostic> {
        let mut cur_ty = owner_ty.clone();
        let mut out = Vec::with_capacity(steps.len());
        for step in steps {
            match step {
                Step::Index(at, idx_term, _) => {
                    let NativeType::Array { count, element } = cur_ty else {
                        return Err(at.error("expected array in native path"));
                    };
                    let idx_family = match idx_term.ty {
                        Type::Num(f, _) => f,
                        _ => return Err(idx_term.site.error("expected numeric index")),
                    };
                    let idx_rep = self.expr_rep(idx_term, idx_family)?;
                    let lowered_idx = self.lower_expr(idx_term, None, fn_types)?;
                    let elem_ty = (*element).clone();
                    out.push(ArrayPathStep::Index {
                        index: Box::new(lowered_idx),
                        index_rep: idx_rep,
                        count,
                        element_ty: elem_ty.clone(),
                    });
                    cur_ty = elem_ty;
                }
                Step::Field(at, fdecl) => match cur_ty {
                    NativeType::Bundle {
                        declaration,
                        ref fields,
                    } => {
                        let (_, fty) = fields
                            .iter()
                            .find(|(id, _)| *id == fdecl.offset)
                            .ok_or_else(|| at.error("unknown bundle field in native path"))?
                            .clone();
                        out.push(ArrayPathStep::Field {
                            declaration,
                            variant: None,
                            field: fdecl.offset,
                            field_ty: fty.clone(),
                        });
                        cur_ty = fty;
                    }
                    NativeType::Either {
                        declaration,
                        ref variants,
                    } => {
                        let (v_idx, fty) = variants
                            .iter()
                            .find_map(|(vi, vfs)| {
                                vfs.iter()
                                    .find(|(id, _)| *id == fdecl.offset)
                                    .map(|(_, t)| (*vi, t.clone()))
                            })
                            .ok_or_else(|| at.error("unknown Either field in native path"))?;
                        out.push(ArrayPathStep::Field {
                            declaration,
                            variant: Some(v_idx),
                            field: fdecl.offset,
                            field_ty: fty.clone(),
                        });
                        cur_ty = fty;
                    }
                    _ => return Err(site.error("expected nominal composite in native path")),
                },
                Step::Length(_) => {
                    return Err(site.error("unexpected length step in update path"));
                }
            }
        }
        Ok((out, cur_ty))
    }

    fn lower_expr(
        &self,
        term: &Term<'a>,
        expected: Option<&NativeType>,
        fn_types: &HashMap<usize, NativeType>,
    ) -> Result<ArrayExpr, Diagnostic> {
        match &term.kind {
            TermKind::Literal(value) => {
                let family = match term.ty {
                    Type::Num(f, _) => f,
                    _ => NumFamily::Natural,
                };
                let rep = match expected {
                    Some(NativeType::Int { rep, .. })
                        if rep.contains(Bounds::singleton(*value)) =>
                    {
                        *rep
                    }
                    _ => IntRep::for_bounds(Bounds::singleton(*value)).ok_or_else(|| {
                        term.site.property(
                            "F1105",
                            "bounds",
                            "literal exceeds 64-bit native representation",
                        )
                    })?,
                };
                Ok(ArrayExpr::Constant {
                    value: *value,
                    family,
                    rep,
                })
            }
            TermKind::Bool(b) => Ok(ArrayExpr::Bool(*b)),
            TermKind::Read(local) => {
                let ty = self.binding_type(
                    local.declaration.name.offset,
                    local.declaration.ty,
                    local.site,
                )?;
                Ok(ArrayExpr::Local {
                    binding: local.declaration.name.offset,
                    version: local.version,
                    ty,
                })
            }
            TermKind::Length(owner, _) => {
                let Type::Array(shape) = owner.declaration.ty else {
                    return Err(term.site.error("expected array for length"));
                };
                let value = i128::from(u64::try_from(shape.count).map_err(|_| {
                    term.site.property(
                        "F1105",
                        "bounds",
                        "array length exceeds 64-bit scalar representation",
                    )
                })?);
                let rep = IntRep::for_bounds(Bounds::singleton(value)).ok_or_else(|| {
                    term.site.property(
                        "F1105",
                        "bounds",
                        "array length exceeds 64-bit representation",
                    )
                })?;
                Ok(ArrayExpr::Constant {
                    value,
                    family: NumFamily::Natural,
                    rep,
                })
            }
            TermKind::Negate(inner) => {
                let rep = self.expr_rep(term, NumFamily::Integer)?;
                let operand = self.lower_expr(inner, None, fn_types)?;
                Ok(ArrayExpr::Negate {
                    operand: Box::new(operand),
                    rep,
                })
            }
            TermKind::Arithmetic(op, left, right) => {
                let family = match term.ty {
                    Type::Num(f, _) => f,
                    _ => NumFamily::Natural,
                };
                let rep = self.expr_rep(term, family)?;
                let l = self.lower_expr(left, None, fn_types)?;
                let r = self.lower_expr(right, None, fn_types)?;
                Ok(ArrayExpr::Binary {
                    op: *op,
                    family,
                    left: Box::new(l),
                    right: Box::new(r),
                    rep,
                })
            }
            TermKind::Compare(op, left, right) => {
                let signed = if matches!(left.ty, Type::Bool) {
                    false
                } else {
                    let lb = self
                        .coverage
                        .expr_bounds
                        .get(&left.site.offset)
                        .copied()
                        .ok_or_else(|| left.site.error("missing comparison left bounds"))?;
                    let rb = self
                        .coverage
                        .expr_bounds
                        .get(&right.site.offset)
                        .copied()
                        .ok_or_else(|| right.site.error("missing comparison right bounds"))?;
                    compare_strategy(lb, rb)
                        .ok_or_else(|| term.site.error("incompatible comparison domains"))?
                        == CompareStrategy::Signed64
                };
                let l = self.lower_expr(left, None, fn_types)?;
                let r = self.lower_expr(right, None, fn_types)?;
                Ok(ArrayExpr::Compare {
                    op: *op,
                    signed,
                    left: Box::new(l),
                    right: Box::new(r),
                })
            }
            TermKind::Call {
                target, arguments, ..
            } => {
                let callee_fn = &self.typed.functions[*target];
                let callee_id = callee_fn.contract.name.offset;
                let mut args = Vec::with_capacity(arguments.len());
                for (arg, (param, _)) in arguments.iter().zip(&callee_fn.contract.parameters) {
                    let pty = self.binding_type(param.name.offset, param.ty, param.name)?;
                    args.push(self.lower_expr(arg, Some(&pty), fn_types)?);
                }
                let result_ty = fn_types[&callee_id].clone();
                Ok(ArrayExpr::Call {
                    callee: callee_id,
                    args,
                    result_ty,
                })
            }
            TermKind::Array(items) => {
                let ty = match expected {
                    Some(t @ NativeType::Array { .. }) => t.clone(),
                    _ => {
                        let mut prefix = Vec::new();
                        let t = self.resolve_type(
                            term.ty,
                            Some(term.site.offset),
                            &mut prefix,
                            term.site,
                            false,
                        )?;
                        t.layout()
                            .map_err(|m| term.site.property("F1502", "resource-limit", m))?;
                        t
                    }
                };
                let NativeType::Array { element, .. } = &ty else {
                    return Err(term.site.error("expected array type for array literal"));
                };
                let mut lowered_items = Vec::with_capacity(items.len());
                for (_, item) in items {
                    lowered_items.push(self.lower_expr(item, Some(element), fn_types)?);
                }
                Ok(ArrayExpr::ArrayLit {
                    ty,
                    items: lowered_items,
                })
            }
            TermKind::Select(sel) => {
                let owner_id = sel.owner.declaration.name.offset;
                let owner_ty = self.binding_type(owner_id, sel.owner.declaration.ty, sel.open)?;
                let (steps, res_ty) = self.lower_selection_steps(sel, &owner_ty, fn_types)?;
                if sel.length.is_some() {
                    let NativeType::Array { count, .. } = res_ty else {
                        return Err(sel.open.error("expected array for length"));
                    };
                    let val = i128::from(u64::try_from(count).map_err(|_| {
                        sel.open.property(
                            "F1105",
                            "bounds",
                            "array length exceeds 64-bit representation",
                        )
                    })?);
                    let rep = IntRep::for_bounds(Bounds::singleton(val)).ok_or_else(|| {
                        sel.open.property(
                            "F1105",
                            "bounds",
                            "array length exceeds 64-bit representation",
                        )
                    })?;
                    let indices = steps
                        .into_iter()
                        .filter_map(|s| match s {
                            ArrayPathStep::Index { index, .. } => Some(*index),
                            _ => None,
                        })
                        .collect();
                    Ok(ArrayExpr::PathLength {
                        indices,
                        count,
                        rep,
                    })
                } else {
                    Ok(ArrayExpr::ReadPath {
                        binding: owner_id,
                        version: sel.owner.version,
                        owner_ty,
                        steps,
                        result_ty: res_ty,
                    })
                }
            }
            TermKind::Record(op) => match op.as_ref() {
                Operation::Build {
                    declaration,
                    variant,
                    fields,
                } => {
                    let ty = match expected {
                        Some(t @ (NativeType::Bundle { .. } | NativeType::Either { .. })) => {
                            t.clone()
                        }
                        _ => {
                            let mut prefix = Vec::new();
                            let t = self.resolve_type(
                                Type::Record(declaration),
                                Some(term.site.offset),
                                &mut prefix,
                                term.site,
                                false,
                            )?;
                            t.layout()
                                .map_err(|m| term.site.property("F1502", "resource-limit", m))?;
                            t
                        }
                    };
                    // Preserve written field evaluation order.
                    let mut lowered_fields = Vec::with_capacity(fields.len());
                    for (_, fdecl, val) in fields {
                        let fty = match (&ty, variant) {
                            (NativeType::Bundle { fields, .. }, None) => fields
                                .iter()
                                .find(|(id, _)| *id == fdecl.offset)
                                .map(|(_, t)| t),
                            (NativeType::Either { variants, .. }, Some(vi)) => variants
                                .iter()
                                .find(|(idx, _)| idx == vi)
                                .and_then(|(_, fs)| fs.iter().find(|(id, _)| *id == fdecl.offset))
                                .map(|(_, t)| t),
                            _ => None,
                        };
                        lowered_fields.push((fdecl.offset, self.lower_expr(val, fty, fn_types)?));
                    }
                    Ok(ArrayExpr::Build {
                        ty,
                        variant: *variant,
                        fields: lowered_fields,
                    })
                }
                Operation::Path {
                    owner,
                    steps,
                    value: None,
                } => {
                    let owner_id = owner.declaration.name.offset;
                    let owner_ty = self.binding_type(owner_id, owner.declaration.ty, owner.site)?;
                    if let Some(Step::Length(_)) = steps.last() {
                        let (lsteps, res_ty) = self.lower_record_steps(
                            &steps[..steps.len() - 1],
                            &owner_ty,
                            owner.site,
                            fn_types,
                        )?;
                        let NativeType::Array { count, .. } = res_ty else {
                            return Err(owner.site.error("expected array for length"));
                        };
                        let val = i128::from(u64::try_from(count).map_err(|_| {
                            owner.site.property(
                                "F1105",
                                "bounds",
                                "array length exceeds 64-bit representation",
                            )
                        })?);
                        let rep = IntRep::for_bounds(Bounds::singleton(val)).ok_or_else(|| {
                            owner.site.property(
                                "F1105",
                                "bounds",
                                "array length exceeds 64-bit representation",
                            )
                        })?;
                        let indices = lsteps
                            .into_iter()
                            .filter_map(|s| match s {
                                ArrayPathStep::Index { index, .. } => Some(*index),
                                _ => None,
                            })
                            .collect();
                        Ok(ArrayExpr::PathLength {
                            indices,
                            count,
                            rep,
                        })
                    } else {
                        let (lsteps, res_ty) =
                            self.lower_record_steps(steps, &owner_ty, owner.site, fn_types)?;
                        Ok(ArrayExpr::ReadPath {
                            binding: owner_id,
                            version: owner.version,
                            owner_ty,
                            steps: lsteps,
                            result_ty: res_ty,
                        })
                    }
                }
                Operation::Test {
                    input,
                    variant,
                    equal,
                } => {
                    let lowered_input = self.lower_expr(input, None, fn_types)?;
                    let input_ty = lowered_input.ty();
                    Ok(ArrayExpr::TestVariant {
                        input: Box::new(lowered_input),
                        input_ty,
                        variant: *variant,
                        equal: *equal,
                    })
                }
                Operation::Path { value: Some(_), .. } => {
                    Err(term.site.error("unexpected path update in expression"))
                }
            },
            _ => Err(term
                .site
                .error("unsupported expression in native array lowering")),
        }
    }
}

/// Lower a fully verified `TypedProject` + `Coverage` into an `ArrayNativeProgram`.
pub(crate) fn lower(
    typed: &TypedProject<'_>,
    coverage: &Coverage,
) -> Result<ArrayNativeProgram, Diagnostic> {
    let entry_fn = typed
        .functions
        .iter()
        .find(|f| f.contract.is_entry())
        .ok_or_else(|| Diagnostic(0, 1, "native array program requires a main function".into()))?;
    if !entry_fn.contract.parameters.is_empty() {
        return Err(entry_fn
            .contract
            .name
            .error("native main function cannot take parameters"));
    }
    if !matches!(entry_fn.contract.result, Type::Num(..)) {
        return Err(entry_fn
            .contract
            .name
            .error("native array entry requires a public numerical return"));
    }
    let mut lowerer = Lowerer {
        typed,
        coverage,
        leaf_bounds: BTreeMap::new(),
        constructed_variants: BTreeSet::new(),
        copy_edges: Vec::new(),
    };
    lowerer.collect_all()?;

    let mut fn_types = HashMap::new();
    for f in &typed.functions {
        let fn_id = f.contract.name.offset;
        let rty = lowerer.binding_type(fn_id, f.contract.result, f.contract.name)?;
        fn_types.insert(fn_id, rty);
    }

    let entry_id = entry_fn.contract.name.offset;
    let entry_return_bounds = coverage
        .inferred_returns()
        .get(&entry_id)
        .copied()
        .or_else(|| {
            if let Type::Num(_, Some(r)) = entry_fn.contract.result {
                domain(r).map(|d| d.range.bounds())
            } else {
                None
            }
        })
        .ok_or_else(|| {
            entry_fn.contract.name.property(
                "F1105",
                "bounds",
                "missing verified return bounds for native array entry",
            )
        })?;

    // Place entry function first to match Shaper and Council layout expectations.
    let mut ordered: Vec<&TypedFunction<'_>> = Vec::with_capacity(typed.functions.len());
    ordered.push(entry_fn);
    for f in &typed.functions {
        if f.contract.name.offset != entry_id {
            ordered.push(f);
        }
    }
    let mut functions = Vec::with_capacity(ordered.len());
    for f in ordered {
        functions.push(lowerer.lower_function(f, &fn_types)?);
    }
    Ok(ArrayNativeProgram {
        source_digest: typed.source_digest,
        entry: entry_id,
        entry_return_bounds,
        functions,
    })
}

/// Run the deterministic budgeted worklist fixed point for numerical leaf bounds
/// and constructed Either variants across copy edges, returning remaining work.
fn propagate_fixed_point(
    leaf_bounds: &mut BTreeMap<LeafKey, Bounds>,
    constructed_variants: &mut BTreeSet<VariantKey>,
    copy_edges: &[(usize, Vec<usize>, usize, Vec<usize>)],
    mut work: usize,
) -> Result<usize, Diagnostic> {
    type CopyTarget = (usize, Vec<usize>, Vec<usize>);
    let mut by_src: BTreeMap<usize, Vec<CopyTarget>> = BTreeMap::new();
    for (dst_owner, dst_prefix, src_owner, src_prefix) in copy_edges {
        by_src.entry(*src_owner).or_default().push((
            *dst_owner,
            dst_prefix.clone(),
            src_prefix.clone(),
        ));
    }
    let mut queue: VecDeque<LeafKey> = VecDeque::new();
    let mut in_queue: BTreeSet<LeafKey> = BTreeSet::new();
    for key in leaf_bounds.keys() {
        if in_queue.insert(key.clone()) {
            queue.push_back(key.clone());
        }
    }
    let charge = |work: &mut usize| -> Result<(), Diagnostic> {
        *work = work.checked_sub(1).ok_or_else(|| {
            Diagnostic(
                0,
                1,
                crate::Message {
                    code: "F1502",
                    category: "resource-limit",
                    details: None,
                    text: "native representation bound propagation budget exhausted".into(),
                },
            )
        })?;
        Ok(())
    };
    while let Some(key) = queue.pop_front() {
        in_queue.remove(&key);
        let b = leaf_bounds[&key];
        let (src_owner, ref src_path) = key;
        let Some(edges) = by_src.get(&src_owner) else {
            continue;
        };
        for (dst_owner, dst_prefix, src_prefix) in edges {
            charge(&mut work)?;
            if src_path.starts_with(src_prefix) {
                let mut new_path = dst_prefix.clone();
                new_path.extend_from_slice(&src_path[src_prefix.len()..]);
                if new_path.len() > MAX_LAYOUT_DEPTH {
                    return Err(Diagnostic(
                        0,
                        1,
                        crate::Message {
                            code: "F1502",
                            category: "resource-limit",
                            details: None,
                            text: "native representation path depth exceeds limit".into(),
                        },
                    ));
                }
                let dst_key = (*dst_owner, new_path);
                let prev = leaf_bounds.get(&dst_key).copied();
                join_opt_bounds(leaf_bounds, dst_key.clone(), b);
                if leaf_bounds.get(&dst_key).copied() != prev && in_queue.insert(dst_key.clone()) {
                    queue.push_back(dst_key);
                }
            }
        }
    }

    let mut vqueue: VecDeque<VariantKey> = constructed_variants.iter().cloned().collect();
    while let Some(vkey) = vqueue.pop_front() {
        let (src_owner, ref src_path, variant_idx) = vkey;
        let Some(edges) = by_src.get(&src_owner) else {
            continue;
        };
        for (dst_owner, dst_prefix, src_prefix) in edges {
            charge(&mut work)?;
            if src_path.starts_with(src_prefix) {
                let mut new_path = dst_prefix.clone();
                new_path.extend_from_slice(&src_path[src_prefix.len()..]);
                if new_path.len() > MAX_LAYOUT_DEPTH {
                    return Err(Diagnostic(
                        0,
                        1,
                        crate::Message {
                            code: "F1502",
                            category: "resource-limit",
                            details: None,
                            text: "native representation path depth exceeds limit".into(),
                        },
                    ));
                }
                let dst_vkey = (*dst_owner, new_path, variant_idx);
                if constructed_variants.insert(dst_vkey.clone()) {
                    vqueue.push_back(dst_vkey);
                }
            }
        }
    }
    Ok(work)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn representation_propagation_exact_budget_exhaustion_and_shared_variant_accounting() {
        // 5-node chain 0 -> 1 -> 2 -> 3 -> 4 with widening at node 2 and a constructed
        // variant at node 0: 4 bound edges + 4 variant edges + 2 widening edges = exact work.
        let edges: Vec<(usize, Vec<usize>, usize, Vec<usize>)> = vec![
            (1, vec![], 0, vec![]),
            (2, vec![], 1, vec![]),
            (3, vec![], 2, vec![]),
            (4, vec![], 3, vec![]),
        ];
        let run = |budget: usize| {
            let mut bounds = BTreeMap::new();
            bounds.insert((0, vec![0]), Bounds::new(0, 10).unwrap());
            bounds.insert((2, vec![0]), Bounds::new(0, 500).unwrap());
            let mut variants = BTreeSet::new();
            variants.insert((0, vec![], 1));
            let res = propagate_fixed_point(&mut bounds, &mut variants, &edges, budget);
            (res, bounds, variants)
        };

        // Determine exact work required with ample budget.
        let (ok, bounds, variants) = run(100);
        let remaining = ok.unwrap();
        let exact_work = 100 - remaining;
        assert!(exact_work >= 8);
        assert_eq!(bounds[&(4, vec![0])], Bounds::new(0, 500).unwrap());
        assert!(variants.contains(&(4, vec![], 1)));

        // Exact work boundary succeeds with 0 remaining work and deterministic output.
        let (ok_exact, bounds_exact, variants_exact) = run(exact_work);
        assert_eq!(ok_exact.unwrap(), 0);
        assert_eq!(bounds_exact, bounds);
        assert_eq!(variants_exact, variants);

        // One unit below exact work fails closed with F1502 propagation exhaustion.
        let (err, _, _) = run(exact_work - 1);
        let diag = err.unwrap_err();
        assert_eq!(diag.2.code, "F1502");
        assert!(
            diag.2
                .text
                .contains("native representation bound propagation budget exhausted"),
            "unexpected diagnostic: {}",
            diag.2.text
        );
    }
}
