//! Independent Council validation of an untrusted `ArrayNativeProgram` against
//! verified source semantics (`TypedProject` and `Coverage`).
//!
//! Council does not re-run Forge's lowering producer; instead, it independently
//! checks declaration identities, contracts, logical versions, evaluation order,
//! control flow, nominal and array shapes, representation sufficiency, and
//! physical layout compatibility across every statement and expression.
use crate::{
    check::{
        native::{
            arrays::{
                AggregateLayout, ArrayBlock, ArrayExit, ArrayExpr, ArrayNativeProgram,
                ArrayPathStep, ArrayStmt, NativeType, MAX_FRAME_BYTES, MAX_LAYOUT_DEPTH,
            },
            compare_strategy, Bounds, CompareStrategy, NumFamily,
        },
        typed::{
            arrays as typed_arrays,
            records::{Operation, Step},
            Body, End, Instruction, Term, TermKind, TypedFunction, TypedProject,
        },
        Type,
    },
    council::{interval::domain, semantic::numeric::Coverage},
};
use std::collections::{HashMap, HashSet};

pub(crate) fn validate_program(
    typed: &TypedProject<'_>,
    coverage: &Coverage,
    claimed: &ArrayNativeProgram,
) -> Result<(), String> {
    if claimed.source_digest != typed.source_digest {
        return Err("claimed array program source digest disagrees with admitted project".into());
    }
    let entry_fn = typed
        .functions
        .iter()
        .find(|f| f.contract.is_entry())
        .ok_or("admitted array project lacks a main entry function")?;
    if !entry_fn.contract.parameters.is_empty() {
        return Err("native array entry function cannot take parameters".into());
    }
    if !matches!(entry_fn.contract.result, Type::Num(..)) {
        return Err("native array entry requires a public numerical return".into());
    }
    let entry_id = entry_fn.contract.name.offset;
    if claimed.entry != entry_id {
        return Err("claimed entry function identity disagrees with admitted source".into());
    }
    if claimed.functions.len() != typed.functions.len() || claimed.functions.is_empty() {
        return Err("claimed function inventory count disagrees with admitted source".into());
    }
    if claimed.functions[0].id != entry_id {
        return Err("claimed entry function must be first in native function table".into());
    }

    let typed_by_id: HashMap<usize, &TypedFunction<'_>> = typed
        .functions
        .iter()
        .map(|f| (f.contract.name.offset, f))
        .collect();
    let mut seen_ids = HashSet::new();
    let mut fn_results: HashMap<usize, &NativeType> = HashMap::new();
    let mut fn_params: HashMap<usize, Vec<&NativeType>> = HashMap::new();

    for cf in &claimed.functions {
        if !seen_ids.insert(cf.id) {
            return Err("duplicate function identity in claimed native array program".into());
        }
        let tf = *typed_by_id
            .get(&cf.id)
            .ok_or("claimed native function absent from admitted source")?;
        if cf.module != tf.contract.module || cf.exported != tf.contract.exported {
            return Err("claimed function module or export status disagrees with source".into());
        }
        if cf.parameters.len() != tf.contract.parameters.len() {
            return Err("claimed parameter count disagrees with source".into());
        }
        let mut ptypes = Vec::with_capacity(cf.parameters.len());
        for (cp, (tp, _)) in cf.parameters.iter().zip(&tf.contract.parameters) {
            if cp.id != tp.name.offset {
                return Err("claimed parameter identity disagrees with source".into());
            }
            let req = coverage.version_bounds.get(&cp.id).copied();
            validate_type(typed, &cp.ty, tp.ty, req)?;
            ptypes.push(&cp.ty);
        }
        let res_req = coverage.inferred_returns().get(&cf.id).copied();
        validate_type(typed, &cf.result, tf.contract.result, res_req)?;
        fn_results.insert(cf.id, &cf.result);
        fn_params.insert(cf.id, ptypes);
    }

    // Independently validate entry return contract and bounds.
    let verified_entry_bounds = coverage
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
        .ok_or("missing independently verified entry return bounds")?;
    if claimed.entry_return_bounds.lo > verified_entry_bounds.lo
        || claimed.entry_return_bounds.hi < verified_entry_bounds.hi
    {
        return Err("claimed entry return bounds fail to cover verified return domain".into());
    }
    let NativeType::Int { rep: entry_rep, .. } = claimed.functions[0].result else {
        return Err("claimed entry result must be a public integer".into());
    };
    if !entry_rep.contains(claimed.entry_return_bounds) {
        return Err("claimed entry representation cannot hold entry return bounds".into());
    }

    for cf in &claimed.functions {
        let tf = typed_by_id[&cf.id];
        let checker = Validator {
            function: cf.id,
            typed,
            coverage,
            fn_results: &fn_results,
            fn_params: &fn_params,
        };
        let mut bindings = HashMap::new();
        for cp in &cf.parameters {
            bindings.insert(cp.id, cp.ty.clone());
        }
        checker.validate_block(&cf.body, &tf.body, &cf.result, &mut bindings)?;
    }

    Ok(())
}

fn validate_type(
    typed: &TypedProject<'_>,
    claimed: &NativeType,
    source: Type<'_>,
    required_bounds: Option<Bounds>,
) -> Result<(), String> {
    validate_type_inner(typed, claimed, source, required_bounds)?;
    let layout = claimed.layout()?;
    verify_layout(claimed, &layout)?;
    Ok(())
}

/// Independently validate all physical layout invariants of `layout` against `ty`
/// without trusting the layout producer's calculations: scalar widths, alignment,
/// power-of-two alignment, array stride and checked extent, bundle field identity,
/// alignment, containment and pairwise non-overlap, Either tag width and strict
/// tag-to-payload separation, per-variant payload non-overlap, zero-sized rules,
/// and native frame capacity.
pub(crate) fn verify_layout(ty: &NativeType, layout: &AggregateLayout) -> Result<(), String> {
    verify_layout_depth(ty, layout, 0)
}

fn verify_layout_depth(
    ty: &NativeType,
    layout: &AggregateLayout,
    depth: usize,
) -> Result<(), String> {
    if depth >= MAX_LAYOUT_DEPTH {
        return Err("physical layout nesting exceeds supported depth".into());
    }
    if layout.align == 0 || !layout.align.is_power_of_two() {
        return Err("physical layout alignment must be a nonzero power of two".into());
    }
    if layout.size > MAX_FRAME_BYTES {
        return Err("physical layout size exceeds 4088-byte frame capacity".into());
    }
    if !layout.size.is_multiple_of(layout.align) {
        return Err("physical layout size is not aligned to aggregate alignment".into());
    }
    match ty {
        NativeType::Bool => {
            if layout.size != 1
                || layout.align != 1
                || layout.stride != 0
                || layout.tag_rep.is_some()
                || !layout.fields.is_empty()
                || !layout.variants.is_empty()
            {
                return Err("invalid Bool physical layout".into());
            }
            Ok(())
        }
        NativeType::Int { rep, .. } => {
            let w = rep.bytes();
            if layout.size != w
                || layout.align != w
                || layout.stride != 0
                || layout.tag_rep.is_some()
                || !layout.fields.is_empty()
                || !layout.variants.is_empty()
            {
                return Err("invalid scalar integer physical layout".into());
            }
            Ok(())
        }
        NativeType::Array { count, element } => {
            if layout.tag_rep.is_some() || !layout.fields.is_empty() || !layout.variants.is_empty()
            {
                return Err("array layout must not carry composite metadata".into());
            }
            let elem_layout = element.layout()?;
            verify_layout_depth(element, &elem_layout, depth + 1)?;
            if layout.align != elem_layout.align || layout.stride != elem_layout.size {
                return Err("array stride or alignment disagrees with element layout".into());
            }
            if *count == 0 || elem_layout.size == 0 {
                if layout.size != 0 {
                    return Err("zero-length or zero-sized-element array must have size 0".into());
                }
            } else {
                let n = u32::try_from(*count)
                    .map_err(|_| "array element count exceeds native layout capacity")?;
                let expected = n
                    .checked_mul(layout.stride)
                    .ok_or("array extent arithmetic overflow")?;
                if layout.size != expected {
                    return Err("array physical extent disagrees with count * stride".into());
                }
            }
            Ok(())
        }
        NativeType::Bundle { fields, .. } => {
            if layout.stride != 0
                || layout.tag_rep.is_some()
                || !layout.variants.is_empty()
                || layout.fields.len() != fields.len()
            {
                return Err("bundle layout metadata disagrees with declaration".into());
            }
            let mut max_align = 1u32;
            let mut max_end = 0u32;
            let mut placed: Vec<(u32, u32)> = Vec::new();
            for ((fid, fty), fl) in fields.iter().zip(&layout.fields) {
                if fl.id != *fid {
                    return Err("bundle layout field identity disagrees with declaration".into());
                }
                let child = fty.layout()?;
                verify_layout_depth(fty, &child, depth + 1)?;
                if fl.size != child.size || fl.align != child.align {
                    return Err("bundle field size or alignment disagrees with field type".into());
                }
                if !fl.offset.is_multiple_of(fl.align) {
                    return Err("bundle field offset violates field alignment".into());
                }
                let end = fl
                    .offset
                    .checked_add(fl.size)
                    .ok_or("bundle field extent overflow")?;
                if end > layout.size {
                    return Err("bundle field escapes enclosing aggregate extent".into());
                }
                max_align = max_align.max(fl.align);
                if fl.size > 0 {
                    for &(poff, pend) in &placed {
                        if fl.offset < pend && poff < end {
                            return Err("overlapping nonzero-sized bundle fields".into());
                        }
                    }
                    placed.push((fl.offset, end));
                    max_end = max_end.max(end);
                }
            }
            if layout.align != max_align {
                return Err("bundle alignment disagrees with maximum field alignment".into());
            }
            let expected_size = max_end
                .checked_next_multiple_of(max_align)
                .filter(|&s| s <= MAX_FRAME_BYTES)
                .ok_or("bundle final extent overflow or exceeds frame capacity")?;
            if layout.size != expected_size {
                return Err(
                    "bundle physical extent disagrees with compact aligned field extent".into(),
                );
            }
            Ok(())
        }
        NativeType::Either { variants, .. } => {
            if variants.is_empty()
                || layout.stride != 0
                || !layout.fields.is_empty()
                || layout.variants.len() != variants.len()
            {
                return Err("Either layout metadata disagrees with declaration".into());
            }
            let tag_rep = layout
                .tag_rep
                .ok_or("Either layout missing tag representation")?;
            if tag_rep.signed() || (variants.len() as i128 - 1) > tag_rep.max() {
                return Err("Either tag representation cannot hold all variant ordinals".into());
            }
            let tag_bytes = tag_rep.bytes();
            if layout.size < tag_bytes {
                return Err("Either layout size smaller than tag storage".into());
            }
            let mut max_align = tag_bytes;
            let mut max_end = tag_bytes;
            for ((v_idx, vfields), vl) in variants.iter().zip(&layout.variants) {
                if vl.index != *v_idx || vl.fields.len() != vfields.len() {
                    return Err("Either variant layout disagrees with declaration".into());
                }
                let mut placed: Vec<(u32, u32)> = Vec::new();
                for ((fid, fty), fl) in vfields.iter().zip(&vl.fields) {
                    if fl.id != *fid {
                        return Err("Either payload field identity disagrees".into());
                    }
                    let child = fty.layout()?;
                    verify_layout_depth(fty, &child, depth + 1)?;
                    if fl.size != child.size || fl.align != child.align {
                        return Err("Either payload field size or alignment disagrees".into());
                    }
                    if fl.offset < tag_bytes {
                        return Err("Either payload field overlaps tag storage".into());
                    }
                    if !fl.offset.is_multiple_of(fl.align) {
                        return Err("Either payload field offset violates alignment".into());
                    }
                    let end = fl
                        .offset
                        .checked_add(fl.size)
                        .ok_or("Either payload field extent overflow")?;
                    if end > layout.size {
                        return Err("Either payload field escapes enclosing extent".into());
                    }
                    max_align = max_align.max(fl.align);
                    if fl.size > 0 {
                        for &(poff, pend) in &placed {
                            if fl.offset < pend && poff < end {
                                return Err(
                                    "overlapping nonzero-sized fields within Either variant".into(),
                                );
                            }
                        }
                        placed.push((fl.offset, end));
                        max_end = max_end.max(end);
                    }
                }
            }
            if layout.align != max_align {
                return Err("Either alignment disagrees with tag and payload alignments".into());
            }
            let expected_size = max_end
                .checked_next_multiple_of(max_align)
                .filter(|&s| s <= MAX_FRAME_BYTES)
                .ok_or("Either final extent overflow or exceeds frame capacity")?;
            if layout.size != expected_size {
                return Err(
                    "Either physical extent disagrees with compact aligned variant extent".into(),
                );
            }
            Ok(())
        }
    }
}

/// Validate structural and nominal correspondence between a claimed `NativeType`
/// and its verified source `Type`. Refined leaves are checked against their
/// declared domains here; unrefined numerical leaves inside aggregates have their
/// representation sufficiency established at every construction, assignment, call,
/// return, and expression site in `Validator`.
fn validate_type_inner(
    typed: &TypedProject<'_>,
    claimed: &NativeType,
    source: Type<'_>,
    required_bounds: Option<Bounds>,
) -> Result<(), String> {
    match (claimed, source) {
        (NativeType::Bool, Type::Bool) => Ok(()),
        (
            NativeType::Int {
                family: cf,
                rep,
                refinement: cr,
            },
            Type::Num(sf, sr),
        ) => {
            if *cf != sf {
                return Err("claimed integer family disagrees with source".into());
            }
            if *cr != sr.map(|r| r.name.offset) {
                return Err("claimed refinement identity disagrees with source".into());
            }
            if let Some(r) = sr {
                let d = domain(r).ok_or("source refinement lacks finite domain")?;
                if !rep.contains(d.range.bounds()) {
                    return Err("claimed representation cannot hold declared refinement".into());
                }
            }
            if let Some(b) = required_bounds {
                if !rep.contains(b) {
                    return Err("claimed representation cannot hold verified numeric bounds".into());
                }
            }
            Ok(())
        }
        (
            NativeType::Array {
                count: cc,
                element: ce,
            },
            Type::Array(shape),
        ) => {
            if *cc != shape.count {
                return Err("claimed array dimension disagrees with source".into());
            }
            validate_type_inner(typed, ce, shape.element.ty(), None)
        }
        (
            NativeType::Bundle {
                declaration: cd,
                fields: cfields,
            },
            Type::Record(d),
        ) if d.variants.is_empty() => {
            if *cd != d.name.offset || cfields.len() != d.fields.len() {
                return Err(
                    "claimed bundle declaration or field count disagrees with source".into(),
                );
            }
            for ((cfid, cfty), &(sf, _)) in cfields.iter().zip(&d.fields) {
                if *cfid != sf.offset {
                    return Err("claimed bundle field identity disagrees with source".into());
                }
                let sfty = *typed
                    .records
                    .fields
                    .get(&sf.offset)
                    .ok_or("missing source bundle field type")?;
                validate_type_inner(typed, cfty, sfty, None)?;
            }
            Ok(())
        }
        (
            NativeType::Either {
                declaration: cd,
                variants: cvariants,
            },
            Type::Record(d),
        ) if !d.variants.is_empty() => {
            if *cd != d.name.offset || cvariants.len() != d.variants.len() {
                return Err(
                    "claimed Either declaration or variant count disagrees with source".into(),
                );
            }
            for ((cidx, cfields), (sidx, (_, sfields))) in
                cvariants.iter().zip(d.variants.iter().enumerate())
            {
                if *cidx != sidx || cfields.len() != sfields.len() {
                    return Err(
                        "claimed Either variant index or field count disagrees with source".into(),
                    );
                }
                for ((cfid, cfty), &(sf, _)) in cfields.iter().zip(sfields) {
                    if *cfid != sf.offset {
                        return Err("claimed Either field identity disagrees with source".into());
                    }
                    let sfty = *typed
                        .records
                        .fields
                        .get(&sf.offset)
                        .ok_or("missing source Either field type")?;
                    validate_type_inner(typed, cfty, sfty, None)?;
                }
            }
            Ok(())
        }
        _ => Err("claimed native type shape disagrees with verified source type".into()),
    }
}

struct Validator<'a, 'r> {
    function: usize,
    typed: &'r TypedProject<'a>,
    coverage: &'r Coverage,
    fn_results: &'r HashMap<usize, &'r NativeType>,
    fn_params: &'r HashMap<usize, Vec<&'r NativeType>>,
}

impl<'a, 'r> Validator<'a, 'r> {
    fn validate_block(
        &self,
        claimed: &ArrayBlock,
        source: &Body<'a>,
        fn_result: &NativeType,
        bindings: &mut HashMap<usize, NativeType>,
    ) -> Result<(), String> {
        for (index, sstmt) in source.statements.iter().enumerate() {
            let cstmt = claimed
                .stmts
                .get(index)
                .ok_or("claimed statement count disagrees with source block")?;
            self.validate_stmt(cstmt, sstmt, fn_result, bindings)?;
            if let Instruction::Branch { branch, .. } = sstmt {
                if !self.coverage.branch_flow(self.function, branch).continues() {
                    if claimed.stmts.len() != index + 1 || claimed.exit != ArrayExit::Unreachable {
                        return Err(
                            "expected unreachable continuation after non-resuming branch".into(),
                        );
                    }
                    return Ok(());
                }
            }
        }
        let terminal_branch = source.exit.guard_site().is_some();
        if claimed.stmts.len() != source.statements.len() + usize::from(terminal_branch) {
            return Err("claimed statement count disagrees with source block".into());
        }

        match (&claimed.exit, &source.exit) {
            (ArrayExit::Return(ce), End::Return { value, trusted }) => {
                if trusted.is_some() {
                    return Err("shadow returns are forbidden in native array artifacts".into());
                }
                self.validate_expr(ce, value, Some(fn_result), bindings)?;
            }
            (
                ArrayExit::Break(cv),
                End::Transfer {
                    leaves: true,
                    versions,
                    ..
                },
            )
            | (
                ArrayExit::Continue(cv),
                End::Transfer {
                    leaves: false,
                    versions,
                    ..
                },
            ) => {
                let expected: Vec<(usize, usize)> =
                    versions.iter().map(|(&k, &v)| (k, v)).collect();
                if *cv != expected {
                    return Err("claimed loop transfer versions disagree with source".into());
                }
            }
            (ArrayExit::Resume, End::Fallthrough { .. }) => {}
            (ArrayExit::Unreachable, End::Unreachable(_)) => {}
            (ArrayExit::Resume, End::When { .. } | End::If { .. }) => {
                let last = claimed
                    .stmts
                    .last()
                    .ok_or("missing lowered terminal branch statement")?;
                let ArrayStmt::Branch {
                    site,
                    condition,
                    yes,
                    no,
                    joins,
                } = last
                else {
                    return Err("expected terminal Branch statement for source branch exit".into());
                };
                if Some(*site) != source.exit.guard_site() {
                    return Err("terminal branch site disagrees with source".into());
                }
                if !joins.is_empty() {
                    return Err("terminal branch exit must not carry join nodes".into());
                }
                self.validate_branch_end(condition, yes, no, &source.exit, fn_result, bindings)?;
            }
            _ => return Err("claimed block exit disagrees with source control flow".into()),
        }
        Ok(())
    }

    fn validate_stmt(
        &self,
        claimed: &ArrayStmt,
        source: &Instruction<'a>,
        fn_result: &NativeType,
        bindings: &mut HashMap<usize, NativeType>,
    ) -> Result<(), String> {
        match (claimed, source) {
            (
                ArrayStmt::Bind {
                    binding,
                    version,
                    writable,
                    ty,
                    value,
                },
                Instruction::Bind(decl, sval),
            ) => {
                if *binding != decl.name.offset
                    || *version != decl.name.offset
                    || *writable != decl.writable
                {
                    return Err("claimed Bind identity or writability disagrees with source".into());
                }
                let req = self.coverage.version_bounds.get(binding).copied();
                validate_type(self.typed, ty, decl.ty, req)?;
                self.validate_expr(value, sval, Some(ty), bindings)?;
                bindings.insert(*binding, ty.clone());
                Ok(())
            }
            (
                ArrayStmt::SetWhole {
                    binding,
                    previous,
                    version,
                    ty,
                    value,
                },
                Instruction::Set(target, sval),
            ) => {
                if matches!(sval.kind, TermKind::Update(_))
                    || matches!(
                        &sval.kind,
                        TermKind::Record(op) if matches!(op.as_ref(), Operation::Path { value: Some(_), .. })
                    )
                {
                    return Err("indexed/path source update claimed as SetWhole".into());
                }
                let owner_id = target.declaration.name.offset;
                if *binding != owner_id
                    || *previous != target.version
                    || *version != target.site.offset
                    || !target.declaration.writable
                {
                    return Err("claimed SetWhole identity or version disagrees with source".into());
                }
                let owner_ty = bindings
                    .get(binding)
                    .ok_or("SetWhole references undeclared binding")?;
                if ty != owner_ty {
                    return Err("claimed SetWhole type disagrees with binding storage type".into());
                }
                if let Some(&b) = self.coverage.version_bounds.get(version) {
                    if let NativeType::Int { rep, .. } = ty {
                        if !rep.contains(b) {
                            return Err(
                                "binding representation insufficient for SetWhole version bounds"
                                    .into(),
                            );
                        }
                    }
                }
                self.validate_expr(value, sval, Some(ty), bindings)
            }
            (
                ArrayStmt::SetPath {
                    binding,
                    previous,
                    version,
                    owner_ty,
                    steps,
                    value_ty,
                    value,
                },
                Instruction::Set(target, sval),
            ) => {
                let owner_id = target.declaration.name.offset;
                if *binding != owner_id
                    || *previous != target.version
                    || *version != target.site.offset
                    || !target.declaration.writable
                {
                    return Err("claimed SetPath identity or version disagrees with source".into());
                }
                let decl_ty = bindings
                    .get(binding)
                    .ok_or("SetPath references undeclared binding")?;
                if owner_ty != decl_ty {
                    return Err("claimed SetPath owner type disagrees with binding type".into());
                }
                match &sval.kind {
                    TermKind::Update(u) => {
                        let resolved_val_ty =
                            self.validate_selection_steps(steps, &u.position, owner_ty, bindings)?;
                        if resolved_val_ty != *value_ty {
                            return Err(
                                "claimed SetPath value type disagrees with selected element type"
                                    .into(),
                            );
                        }
                        self.validate_expr(value, &u.value, Some(value_ty), bindings)
                    }
                    TermKind::Record(op) => {
                        let Operation::Path {
                            steps: ssteps,
                            value: Some(sv),
                            ..
                        } = op.as_ref()
                        else {
                            return Err("expected path update in source for SetPath".into());
                        };
                        let resolved_val_ty =
                            self.validate_record_steps(steps, ssteps, owner_ty, bindings)?;
                        if resolved_val_ty != *value_ty {
                            return Err(
                                "claimed SetPath value type disagrees with selected field type"
                                    .into(),
                            );
                        }
                        self.validate_expr(value, sv, Some(value_ty), bindings)
                    }
                    _ => Err("whole-value source Set claimed as SetPath".into()),
                }
            }
            (
                ArrayStmt::Branch {
                    site,
                    condition,
                    yes,
                    no,
                    joins,
                },
                Instruction::Branch {
                    site: ssite,
                    branch,
                    joins: sjoins,
                },
            ) => {
                let flow = self.coverage.branch_flow(self.function, branch);
                let expected = if flow.continues() { sjoins.len() } else { 0 };
                if *site != ssite.offset || joins.len() != expected {
                    return Err("claimed Branch site or join count disagrees with source".into());
                }
                self.validate_branch_end(condition, yes, no, branch, fn_result, bindings)?;
                for (cj, sj) in joins.iter().zip(sjoins) {
                    if cj.binding != sj.binding
                        || cj.version != sj.version
                        || cj.incoming != flow.incoming(sj.incoming)
                    {
                        return Err("claimed Branch join disagrees with source".into());
                    }
                    let bty = bindings
                        .get(&cj.binding)
                        .ok_or("Branch join references unknown binding")?;
                    if &cj.ty != bty {
                        return Err("claimed Branch join type disagrees with binding type".into());
                    }
                    if let Some(&b) = self.coverage.version_bounds.get(&cj.version) {
                        if let NativeType::Int { rep, .. } = &cj.ty {
                            if !rep.contains(b) {
                                return Err(
                                    "binding representation insufficient for joined version bounds"
                                        .into(),
                                );
                            }
                        }
                    }
                }
                Ok(())
            }
            (
                ArrayStmt::Loop {
                    site,
                    carried,
                    condition,
                    body,
                },
                Instruction::Loop {
                    site: ssite,
                    condition: scond,
                    body: sbody,
                    carried: scarried,
                },
            ) => {
                if *site != ssite.offset || carried.len() != scarried.len() {
                    return Err("claimed Loop site or carried count disagrees with source".into());
                }
                for (cc, sc) in carried.iter().zip(scarried) {
                    if cc.binding != sc.binding || cc.input != sc.input || cc.output != sc.output {
                        return Err("claimed Loop carry disagrees with source".into());
                    }
                    let bty = bindings
                        .get(&cc.binding)
                        .ok_or("Loop carry references unknown binding")?;
                    if &cc.ty != bty {
                        return Err("claimed Loop carry type disagrees with binding type".into());
                    }
                    if let NativeType::Int { rep, .. } = &cc.ty {
                        for v in [cc.input, cc.output] {
                            if let Some(&b) = self.coverage.version_bounds.get(&v) {
                                if !rep.contains(b) {
                                    return Err(
                                        "binding representation insufficient for loop-carried bounds"
                                            .into(),
                                    );
                                }
                            }
                        }
                    }
                }
                self.validate_expr(condition, scond, Some(&NativeType::Bool), bindings)?;
                let is_empty = self.coverage.cycles.get(site).is_some_and(|c| c.empty);
                if is_empty {
                    if !body.stmts.is_empty() || body.exit != ArrayExit::Unreachable {
                        return Err("provably empty loop must lower to unreachable body".into());
                    }
                } else {
                    let mut body_bindings = bindings.clone();
                    self.validate_block(body, sbody, fn_result, &mut body_bindings)?;
                }
                Ok(())
            }
            _ => Err("claimed statement kind disagrees with verified source IR".into()),
        }
    }

    fn validate_arms(
        &self,
        branch: &End<'a>,
        arms: [(&ArrayBlock, &Body<'a>); 2],
        fn_result: &NativeType,
        bindings: &HashMap<usize, NativeType>,
    ) -> Result<(), String> {
        let flow = self.coverage.branch_flow(self.function, branch);
        for ((claimed, source), entered) in arms.into_iter().zip(flow.entered) {
            if entered {
                self.validate_block(claimed, source, fn_result, &mut bindings.clone())?;
            } else if !claimed.stmts.is_empty() || claimed.exit != ArrayExit::Unreachable {
                return Err("excluded branch arm must be empty and unreachable".into());
            }
        }
        Ok(())
    }

    fn validate_branch_end(
        &self,
        condition: &ArrayExpr,
        yes: &ArrayBlock,
        no: &ArrayBlock,
        branch: &End<'a>,
        fn_result: &NativeType,
        bindings: &HashMap<usize, NativeType>,
    ) -> Result<(), String> {
        match branch {
            End::When {
                condition: scond,
                yes: syes,
                no: sno,
            } => {
                self.validate_expr(condition, scond, Some(&NativeType::Bool), bindings)?;
                self.validate_arms(branch, [(yes, syes), (no, sno)], fn_result, bindings)
            }
            End::If {
                local,
                comparison,
                bound,
                yes: syes,
                no: sno,
            } => {
                let ArrayExpr::Compare {
                    op,
                    signed,
                    left,
                    right,
                } = condition
                else {
                    return Err("expected Compare guard for source If branch".into());
                };
                if op != comparison {
                    return Err("claimed If guard comparison disagrees with source".into());
                }
                let lbounds = self
                    .coverage
                    .version_bounds
                    .get(&local.version)
                    .copied()
                    .ok_or("missing verified bounds for If guard local")?;
                let rbounds = Bounds::singleton(*bound);
                let expected_strat = compare_strategy(lbounds, rbounds)
                    .ok_or("incompatible comparison strategy for If guard")?;
                if *signed != (expected_strat == CompareStrategy::Signed64) {
                    return Err(
                        "claimed If guard signedness disagrees with verified domains".into(),
                    );
                }
                let expected_lty = bindings
                    .get(&local.declaration.name.offset)
                    .ok_or("unknown If guard binding")?;
                let ArrayExpr::Local {
                    binding,
                    version,
                    ty,
                } = left.as_ref()
                else {
                    return Err("expected Local in If guard left operand".into());
                };
                if *binding != local.declaration.name.offset
                    || *version != local.version
                    || ty != expected_lty
                {
                    return Err("claimed If guard local disagrees with source".into());
                }
                let ArrayExpr::Constant { value, rep, .. } = right.as_ref() else {
                    return Err("expected Constant in If guard right operand".into());
                };
                if *value != *bound || !rep.contains(rbounds) {
                    return Err("claimed If guard bound disagrees with source".into());
                }
                self.validate_arms(branch, [(yes, syes), (no, sno)], fn_result, bindings)
            }
            _ => Err("unexpected source branch form".into()),
        }
    }

    fn validate_selection_steps(
        &self,
        claimed: &[ArrayPathStep],
        sel: &typed_arrays::Selection<'a>,
        owner_ty: &NativeType,
        bindings: &HashMap<usize, NativeType>,
    ) -> Result<NativeType, String> {
        let indices: Vec<&Term<'a>> = sel.indices().collect();
        if claimed.len() != indices.len() {
            return Err("claimed selection step count disagrees with source".into());
        }
        let mut cur_ty = owner_ty.clone();
        for (cstep, sidx) in claimed.iter().zip(indices) {
            let NativeType::Array { count, element } = cur_ty else {
                return Err("Index step on non-array native type".into());
            };
            let ArrayPathStep::Index {
                index,
                index_rep,
                count: ccount,
                element_ty,
            } = cstep
            else {
                return Err("expected Index path step for array selection".into());
            };
            if *ccount != count || element.as_ref() != element_ty {
                return Err("claimed Index step shape disagrees with enclosing array".into());
            }
            let idx_bounds = self
                .coverage
                .expr_bounds
                .get(&sidx.site.offset)
                .copied()
                .ok_or("missing verified bounds for array index expression")?;
            if !index_rep.contains(idx_bounds) {
                return Err(
                    "claimed index representation cannot hold verified index bounds".into(),
                );
            }
            self.validate_expr(index, sidx, None, bindings)?;
            cur_ty = element_ty.clone();
        }
        Ok(cur_ty)
    }

    fn validate_record_steps(
        &self,
        claimed: &[ArrayPathStep],
        source: &[Step<'a>],
        owner_ty: &NativeType,
        bindings: &HashMap<usize, NativeType>,
    ) -> Result<NativeType, String> {
        if claimed.len() != source.len() {
            return Err("claimed record path step count disagrees with source".into());
        }
        let mut cur_ty = owner_ty.clone();
        for (cstep, sstep) in claimed.iter().zip(source) {
            match (cstep, sstep) {
                (
                    ArrayPathStep::Index {
                        index,
                        index_rep,
                        count: ccount,
                        element_ty,
                    },
                    Step::Index(_, sidx, _),
                ) => {
                    let NativeType::Array { count, element } = cur_ty else {
                        return Err("Index step on non-array native type".into());
                    };
                    if *ccount != count || element.as_ref() != element_ty {
                        return Err("claimed path Index step shape disagrees with array".into());
                    }
                    let idx_bounds = self
                        .coverage
                        .expr_bounds
                        .get(&sidx.site.offset)
                        .copied()
                        .ok_or("missing verified bounds for path index")?;
                    if !index_rep.contains(idx_bounds) {
                        return Err("claimed path index representation insufficient".into());
                    }
                    self.validate_expr(index, sidx, None, bindings)?;
                    cur_ty = element_ty.clone();
                }
                (
                    ArrayPathStep::Field {
                        declaration,
                        variant,
                        field,
                        field_ty,
                    },
                    Step::Field(_, fdecl),
                ) => match cur_ty {
                    NativeType::Bundle {
                        declaration: bd,
                        ref fields,
                    } => {
                        if *declaration != bd || variant.is_some() || *field != fdecl.offset {
                            return Err("claimed Bundle field step disagrees with source".into());
                        }
                        let (_, expected_fty) = fields
                            .iter()
                            .find(|(id, _)| *id == *field)
                            .ok_or("unknown Bundle field in claimed step")?;
                        if field_ty != expected_fty {
                            return Err("claimed Bundle field type disagrees with layout".into());
                        }
                        cur_ty = field_ty.clone();
                    }
                    NativeType::Either {
                        declaration: ed,
                        ref variants,
                    } => {
                        if *declaration != ed || *field != fdecl.offset {
                            return Err("claimed Either field step disagrees with source".into());
                        }
                        let Some(vi) = variant else {
                            return Err("Either field step missing variant ordinal".into());
                        };
                        let (_, expected_fty) = variants
                            .iter()
                            .find(|(idx, _)| idx == vi)
                            .and_then(|(_, fs)| fs.iter().find(|(id, _)| *id == *field))
                            .ok_or("unknown Either payload field in claimed step")?;
                        if field_ty != expected_fty {
                            return Err("claimed Either field type disagrees with layout".into());
                        }
                        cur_ty = field_ty.clone();
                    }
                    _ => return Err("Field step on non-composite native type".into()),
                },
                _ => return Err("claimed path step kind disagrees with source".into()),
            }
        }
        Ok(cur_ty)
    }

    fn validate_expr(
        &self,
        claimed: &ArrayExpr,
        source: &Term<'a>,
        expected: Option<&NativeType>,
        bindings: &HashMap<usize, NativeType>,
    ) -> Result<(), String> {
        let claimed_ty = claimed.ty();
        // Every physically evaluated numerical expression must have independently
        // established bounds fitting both its own representation and any target slot.
        if let Type::Num(sf, sr) = source.ty {
            let NativeType::Int {
                family: cf,
                rep: crep,
                ..
            } = claimed_ty
            else {
                return Err("claimed non-integer expression for numeric source term".into());
            };
            if cf != sf {
                return Err("claimed integer expression family disagrees with source".into());
            }
            let raw_bounds = self
                .coverage
                .expr_bounds
                .get(&source.site.offset)
                .copied()
                .or_else(|| match &source.kind {
                    TermKind::Literal(v) => Some(Bounds::singleton(*v)),
                    TermKind::Length(owner, _) => {
                        let Type::Array(shape) = owner.declaration.ty else {
                            return None;
                        };
                        u64::try_from(shape.count)
                            .ok()
                            .map(|c| Bounds::singleton(i128::from(c)))
                    }
                    _ => None,
                });
            let ref_bounds = sr.and_then(|r| domain(r).map(|d| d.range.bounds()));
            let verified_bounds = match (raw_bounds, ref_bounds) {
                (Some(a), Some(b)) => Bounds::new(a.lo.max(b.lo), a.hi.min(b.hi)).ok_or(
                    "empty intersection between expression bounds and declared refinement",
                )?,
                (Some(a), None) => a,
                (None, Some(b)) => b,
                (None, None) => {
                    return Err("missing verified numerical bounds for expression".into());
                }
            };
            if !crep.contains(verified_bounds) {
                return Err(
                    "claimed integer representation cannot hold verified expression bounds".into(),
                );
            }
            if let Some(NativeType::Int {
                family: ef,
                rep: erep,
                ..
            }) = expected
            {
                if cf != *ef {
                    return Err(
                        "claimed integer expression family disagrees with destination".into(),
                    );
                }
                if !erep.contains(verified_bounds) {
                    return Err(
                        "destination representation cannot hold verified expression bounds".into(),
                    );
                }
            }
        }
        if let Some(exp) = expected {
            if exp.is_aggregate() && &claimed_ty != exp {
                return Err(
                    "claimed aggregate expression layout disagrees with destination type".into(),
                );
            }
        }

        match (claimed, &source.kind) {
            (ArrayExpr::Constant { value, family, rep }, TermKind::Literal(sv)) => {
                let sfamily = match source.ty {
                    Type::Num(f, _) => f,
                    _ => NumFamily::Natural,
                };
                if *value != *sv || *family != sfamily || !rep.contains(Bounds::singleton(*sv)) {
                    return Err("claimed Constant disagrees with source literal or rep".into());
                }
                Ok(())
            }
            (ArrayExpr::Constant { value, family, rep }, TermKind::Length(owner, _)) => {
                let Type::Array(shape) = owner.declaration.ty else {
                    return Err("Length on non-array in source".into());
                };
                let scount = i128::from(
                    u64::try_from(shape.count)
                        .map_err(|_| "array length exceeds 64-bit scalar representation")?,
                );
                if *family != NumFamily::Natural
                    || *value != scount
                    || !rep.contains(Bounds::singleton(scount))
                {
                    return Err("claimed array length constant disagrees with source".into());
                }
                Ok(())
            }
            (ArrayExpr::Bool(cb), TermKind::Bool(sb)) => {
                if cb != sb {
                    return Err("claimed Bool literal disagrees with source".into());
                }
                Ok(())
            }
            (
                ArrayExpr::Local {
                    binding,
                    version,
                    ty,
                },
                TermKind::Read(local),
            ) => {
                let sid = local.declaration.name.offset;
                if *binding != sid || *version != local.version {
                    return Err(
                        "claimed Local read identity or version disagrees with source".into(),
                    );
                }
                let bty = bindings.get(binding).ok_or("read of undeclared binding")?;
                if ty != bty {
                    return Err("claimed Local read type disagrees with binding type".into());
                }
                Ok(())
            }
            (ArrayExpr::Negate { operand, rep }, TermKind::Negate(sinner)) => {
                let b = self
                    .coverage
                    .expr_bounds
                    .get(&source.site.offset)
                    .copied()
                    .ok_or("missing verified bounds for Negate")?;
                if !rep.contains(b) {
                    return Err("claimed Negate representation insufficient".into());
                }
                self.validate_expr(operand, sinner, None, bindings)
            }
            (
                ArrayExpr::Binary {
                    op,
                    family,
                    left,
                    right,
                    rep,
                },
                TermKind::Arithmetic(sop, sl, sr),
            ) => {
                let sfamily = match source.ty {
                    Type::Num(f, _) => f,
                    _ => NumFamily::Natural,
                };
                if op != sop || *family != sfamily {
                    return Err("claimed Binary op or family disagrees with source".into());
                }
                let b = self
                    .coverage
                    .expr_bounds
                    .get(&source.site.offset)
                    .copied()
                    .ok_or("missing verified bounds for Binary arithmetic")?;
                if !rep.contains(b) {
                    return Err("claimed Binary representation insufficient".into());
                }
                self.validate_expr(left, sl, None, bindings)?;
                self.validate_expr(right, sr, None, bindings)
            }
            (
                ArrayExpr::Compare {
                    op,
                    signed,
                    left,
                    right,
                },
                TermKind::Compare(sop, sl, sr),
            ) => {
                if op != sop {
                    return Err("claimed Compare operator disagrees with source".into());
                }
                let expected_signed = if matches!(sl.ty, Type::Bool) {
                    false
                } else {
                    let lb = self
                        .coverage
                        .expr_bounds
                        .get(&sl.site.offset)
                        .copied()
                        .ok_or("missing verified bounds for Compare left operand")?;
                    let rb = self
                        .coverage
                        .expr_bounds
                        .get(&sr.site.offset)
                        .copied()
                        .ok_or("missing verified bounds for Compare right operand")?;
                    compare_strategy(lb, rb).ok_or("incompatible Compare domains")?
                        == CompareStrategy::Signed64
                };
                if *signed != expected_signed {
                    return Err("claimed Compare signedness disagrees with verified domains".into());
                }
                self.validate_expr(left, sl, None, bindings)?;
                self.validate_expr(right, sr, None, bindings)
            }
            (
                ArrayExpr::Call {
                    callee,
                    args,
                    result_ty,
                },
                TermKind::Call {
                    target, arguments, ..
                },
            ) => {
                let expected_callee = self.typed.functions[*target].contract.name.offset;
                if *callee != expected_callee || args.len() != arguments.len() {
                    return Err(
                        "claimed Call target or argument count disagrees with source".into(),
                    );
                }
                let expected_res = self
                    .fn_results
                    .get(callee)
                    .ok_or("unknown callee result type")?;
                if result_ty != *expected_res {
                    return Err("claimed Call result type disagrees with callee signature".into());
                }
                let ptypes = self
                    .fn_params
                    .get(callee)
                    .ok_or("unknown callee parameter types")?;
                if ptypes.len() != args.len() {
                    return Err("callee parameter count mismatch".into());
                }
                for ((ca, sa), &pty) in args.iter().zip(arguments).zip(ptypes) {
                    self.validate_expr(ca, sa, Some(pty), bindings)?;
                }
                Ok(())
            }
            (ArrayExpr::ArrayLit { ty, items }, TermKind::Array(sitems)) => {
                validate_type(self.typed, ty, source.ty, None)?;
                let NativeType::Array { count, element } = ty else {
                    return Err("ArrayLit must have Array type".into());
                };
                if items.len() != sitems.len() || items.len() as u128 != *count {
                    return Err("claimed ArrayLit length disagrees with source".into());
                }
                for (ci, (_, si)) in items.iter().zip(sitems) {
                    self.validate_expr(ci, si, Some(element), bindings)?;
                }
                Ok(())
            }
            (
                ArrayExpr::ReadPath {
                    binding,
                    version,
                    owner_ty,
                    steps,
                    result_ty,
                },
                TermKind::Select(sel),
            ) if sel.length.is_none() => {
                let sid = sel.owner.declaration.name.offset;
                if *binding != sid || *version != sel.owner.version {
                    return Err("claimed ReadPath owner or version disagrees with source".into());
                }
                let bty = bindings.get(binding).ok_or("ReadPath on unknown binding")?;
                if owner_ty != bty {
                    return Err("claimed ReadPath owner type disagrees with binding type".into());
                }
                let final_ty = self.validate_selection_steps(steps, sel, owner_ty, bindings)?;
                if final_ty != *result_ty {
                    return Err("claimed ReadPath result type disagrees with selected type".into());
                }
                Ok(())
            }
            (
                ArrayExpr::PathLength {
                    indices,
                    count,
                    rep,
                },
                TermKind::Select(sel),
            ) if sel.length.is_some() => {
                let sindices: Vec<&Term<'a>> = sel.indices().collect();
                if indices.len() != sindices.len() {
                    return Err("claimed PathLength index count disagrees with source".into());
                }
                for (ci, si) in indices.iter().zip(sindices) {
                    self.validate_expr(ci, si, None, bindings)?;
                }
                let Some(Type::Array(shape)) = sel.selected() else {
                    return Err("PathLength requires array target".into());
                };
                let scount = i128::from(
                    u64::try_from(shape.count)
                        .map_err(|_| "array length exceeds 64-bit representation")?,
                );
                if *count != shape.count || !rep.contains(Bounds::singleton(scount)) {
                    return Err("claimed PathLength count or rep disagrees with source".into());
                }
                Ok(())
            }
            (ce, TermKind::Record(op)) => match (ce, op.as_ref()) {
                (
                    ArrayExpr::Build {
                        ty,
                        variant,
                        fields,
                    },
                    Operation::Build {
                        declaration,
                        variant: sv,
                        fields: sfields,
                    },
                ) => {
                    validate_type(self.typed, ty, Type::Record(declaration), None)?;
                    if variant != sv || fields.len() != sfields.len() {
                        return Err(
                            "claimed Build variant or field count disagrees with source".into()
                        );
                    }
                    // Verify exact written source evaluation order of fields.
                    for ((cfid, cval), (_, sfdecl, sval)) in fields.iter().zip(sfields) {
                        if *cfid != sfdecl.offset {
                            return Err(
                                "claimed Build field order or identity disagrees with source"
                                    .into(),
                            );
                        }
                        let fty = match (ty, variant) {
                            (NativeType::Bundle { fields, .. }, None) => {
                                fields.iter().find(|(id, _)| id == cfid).map(|(_, t)| t)
                            }
                            (NativeType::Either { variants, .. }, Some(vi)) => variants
                                .iter()
                                .find(|(idx, _)| idx == vi)
                                .and_then(|(_, fs)| fs.iter().find(|(id, _)| id == cfid))
                                .map(|(_, t)| t),
                            _ => None,
                        }
                        .ok_or("unknown field in claimed Build")?;
                        self.validate_expr(cval, sval, Some(fty), bindings)?;
                    }
                    Ok(())
                }
                (
                    ArrayExpr::ReadPath {
                        binding,
                        version,
                        owner_ty,
                        steps,
                        result_ty,
                    },
                    Operation::Path {
                        owner,
                        steps: ssteps,
                        value: None,
                    },
                ) if !matches!(ssteps.last(), Some(Step::Length(_))) => {
                    let sid = owner.declaration.name.offset;
                    if *binding != sid || *version != owner.version {
                        return Err("claimed record ReadPath owner or version disagrees".into());
                    }
                    let bty = bindings
                        .get(binding)
                        .ok_or("record ReadPath on unknown binding")?;
                    if owner_ty != bty {
                        return Err("claimed record ReadPath owner type disagrees".into());
                    }
                    let final_ty = self.validate_record_steps(steps, ssteps, owner_ty, bindings)?;
                    if final_ty != *result_ty {
                        return Err("claimed record ReadPath result type disagrees".into());
                    }
                    Ok(())
                }
                (
                    ArrayExpr::PathLength {
                        indices,
                        count,
                        rep,
                    },
                    Operation::Path {
                        owner,
                        steps: ssteps,
                        value: None,
                    },
                ) if matches!(ssteps.last(), Some(Step::Length(_))) => {
                    let sindices: Vec<&Term<'a>> = ssteps[..ssteps.len() - 1]
                        .iter()
                        .filter_map(|s| match s {
                            Step::Index(_, idx, _) => Some(idx.as_ref()),
                            _ => None,
                        })
                        .collect();
                    if indices.len() != sindices.len() {
                        return Err("claimed record PathLength index count disagrees".into());
                    }
                    for (ci, si) in indices.iter().zip(sindices) {
                        self.validate_expr(ci, si, None, bindings)?;
                    }
                    let mut sty = owner.declaration.ty;
                    for s in &ssteps[..ssteps.len() - 1] {
                        sty = match (sty, s) {
                            (Type::Array(a), Step::Index(..)) => a.element.ty(),
                            (Type::Record(_), Step::Field(_, f)) => {
                                self.typed.records.fields[&f.offset]
                            }
                            _ => return Err("invalid source path before length".into()),
                        };
                    }
                    let Type::Array(shape) = sty else {
                        return Err("PathLength target is not an array".into());
                    };
                    let scount = i128::from(
                        u64::try_from(shape.count)
                            .map_err(|_| "array length exceeds 64-bit representation")?,
                    );
                    if *count != shape.count || !rep.contains(Bounds::singleton(scount)) {
                        return Err("claimed record PathLength disagrees with source".into());
                    }
                    Ok(())
                }
                (
                    ArrayExpr::TestVariant {
                        input,
                        input_ty,
                        variant,
                        equal,
                    },
                    Operation::Test {
                        input: sinput,
                        variant: sv,
                        equal: se,
                    },
                ) => {
                    if variant != sv || equal != se || *input_ty != input.ty() {
                        return Err("claimed TestVariant disagrees with source".into());
                    }
                    validate_type(self.typed, input_ty, sinput.ty, None)?;
                    self.validate_expr(input, sinput, Some(input_ty), bindings)
                }
                _ => Err("claimed record expression disagrees with source".into()),
            },
            _ => Err("claimed expression kind disagrees with verified source IR".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::verify_layout;
    use crate::check::native::{
        arrays::{AggregateLayout, FieldLayout, NativeType, VariantLayout},
        IntRep, NumFamily,
    };

    fn int_ty(rep: IntRep) -> NativeType {
        NativeType::Int {
            family: NumFamily::Natural,
            rep,
            refinement: None,
        }
    }

    #[test]
    fn independent_layout_validator_accepts_valid_and_rejects_mutated_layouts() {
        // Valid nested bundle + Either + zero-sized + array layouts.
        let bundle = NativeType::Bundle {
            declaration: 10,
            fields: vec![(11, int_ty(IntRep::U8)), (12, int_ty(IntRep::U32))],
        };
        let b_layout = bundle.layout().unwrap();
        verify_layout(&bundle, &b_layout).unwrap();

        // Mutate bundle: overlapping nonzero-sized fields.
        let mut overlap = b_layout.clone();
        overlap.fields[1].offset = 0;
        assert!(verify_layout(&bundle, &overlap)
            .unwrap_err()
            .contains("overlapping"));

        // Mutate bundle: misaligned U32 field at offset 2.
        let mut misalign = b_layout.clone();
        misalign.fields[1].offset = 2;
        assert!(verify_layout(&bundle, &misalign)
            .unwrap_err()
            .contains("alignment"));

        // Valid Either with mutually exclusive variants sharing payload storage.
        let either = NativeType::Either {
            declaration: 20,
            variants: vec![
                (0, vec![(21, int_ty(IntRep::U16))]),
                (1, vec![(22, int_ty(IntRep::U32))]),
            ],
        };
        let e_layout = either.layout().unwrap();
        verify_layout(&either, &e_layout).unwrap();

        // Mutate Either: payload overlapping tag byte at offset 0.
        let mut tag_overlap = e_layout.clone();
        tag_overlap.variants[0].fields[0].offset = 0;
        assert!(verify_layout(&either, &tag_overlap)
            .unwrap_err()
            .contains("overlaps tag"));

        // Mutate Either: signed tag representation.
        let mut signed_tag = e_layout.clone();
        signed_tag.tag_rep = Some(IntRep::I8);
        assert!(verify_layout(&either, &signed_tag)
            .unwrap_err()
            .contains("tag representation"));

        // Valid array + mutated stride / extent.
        let arr = NativeType::Array {
            count: 3,
            element: Box::new(int_ty(IntRep::U16)),
        };
        let a_layout = arr.layout().unwrap();
        verify_layout(&arr, &a_layout).unwrap();
        let mut bad_stride = a_layout.clone();
        bad_stride.stride = 4;
        assert!(verify_layout(&arr, &bad_stride)
            .unwrap_err()
            .contains("stride"));
        let mut bad_size = a_layout.clone();
        bad_size.size = 4;
        assert!(verify_layout(&arr, &bad_size)
            .unwrap_err()
            .contains("extent"));

        // Zero-length array must have size 0.
        let empty = NativeType::Array {
            count: 0,
            element: Box::new(int_ty(IntRep::U32)),
        };
        let z_layout = empty.layout().unwrap();
        verify_layout(&empty, &z_layout).unwrap();
        let bad_empty = AggregateLayout {
            size: 4,
            ..z_layout
        };
        assert!(verify_layout(&empty, &bad_empty)
            .unwrap_err()
            .contains("size 0"));

        // Mutated layout exceeding 4088-byte frame capacity.
        let huge_layout = AggregateLayout {
            size: 4096,
            align: 1,
            stride: 0,
            tag_rep: None,
            fields: vec![FieldLayout {
                id: 1,
                offset: 0,
                size: 4096,
                align: 1,
            }],
            variants: vec![VariantLayout {
                index: 0,
                fields: vec![],
            }],
        };
        assert!(verify_layout(&bundle, &huge_layout)
            .unwrap_err()
            .contains("4088-byte"));
    }

    #[test]
    fn independent_layout_validator_enforces_exact_final_aggregate_extents() {
        // Compact bundle { U8@0, U32@4 } has required extent 8; size 12 has
        // unnecessary trailing storage and must be rejected.
        let b1 = NativeType::Bundle {
            declaration: 100,
            fields: vec![(101, int_ty(IntRep::U8)), (102, int_ty(IntRep::U32))],
        };
        let b1_layout = b1.layout().unwrap();
        assert_eq!(b1_layout.size, 8);
        verify_layout(&b1, &b1_layout).unwrap();
        let mut bloated_bundle = b1_layout.clone();
        bloated_bundle.size = 12;
        assert!(verify_layout(&b1, &bloated_bundle)
            .unwrap_err()
            .contains("compact aligned field extent"));
        let mut short_bundle = b1_layout.clone();
        short_bundle.size = 4;
        assert!(verify_layout(&b1, &short_bundle)
            .unwrap_err()
            .contains("escapes enclosing"));

        // Legitimate trailing alignment padding: { U32@0, U8@4 } -> extent 8.
        let b_pad = NativeType::Bundle {
            declaration: 110,
            fields: vec![(111, int_ty(IntRep::U32)), (112, int_ty(IntRep::U8))],
        };
        let b_pad_layout = b_pad.layout().unwrap();
        assert_eq!(b_pad_layout.size, 8);
        verify_layout(&b_pad, &b_pad_layout).unwrap();
        let mut over_pad = b_pad_layout.clone();
        over_pad.size = 12;
        assert!(verify_layout(&b_pad, &over_pad)
            .unwrap_err()
            .contains("compact aligned field extent"));

        // Trailing zero-sized field with alignment requirement: { U8@0, Array<U32, 0>@4 }.
        let b_zst = NativeType::Bundle {
            declaration: 120,
            fields: vec![
                (121, int_ty(IntRep::U8)),
                (
                    122,
                    NativeType::Array {
                        count: 0,
                        element: Box::new(int_ty(IntRep::U32)),
                    },
                ),
            ],
        };
        let b_zst_layout = b_zst.layout().unwrap();
        assert_eq!(b_zst_layout.size, 4);
        assert_eq!(b_zst_layout.align, 4);
        verify_layout(&b_zst, &b_zst_layout).unwrap();

        // Empty bundle has size 0, align 1; size 1 is rejected.
        let b_empty = NativeType::Bundle {
            declaration: 130,
            fields: vec![],
        };
        let b_empty_layout = b_empty.layout().unwrap();
        assert_eq!(b_empty_layout.size, 0);
        verify_layout(&b_empty, &b_empty_layout).unwrap();
        let mut bad_empty_bundle = b_empty_layout;
        bad_empty_bundle.size = 1;
        assert!(verify_layout(&b_empty, &bad_empty_bundle)
            .unwrap_err()
            .contains("compact aligned field extent"));

        // Either with variants of different payload extents + nested bundle.
        let e_multi = NativeType::Either {
            declaration: 140,
            variants: vec![
                (0, vec![]),
                (1, vec![(141, int_ty(IntRep::U8))]),
                (2, vec![(142, b1.clone())]),
            ],
        };
        let e_layout = e_multi.layout().unwrap();
        // tag U8@0, payload_base=4, b1 size=8 -> end=12, align=4 -> size=12.
        assert_eq!(e_layout.size, 12);
        verify_layout(&e_multi, &e_layout).unwrap();
        let mut bloated_either = e_layout.clone();
        bloated_either.size = 16;
        assert!(verify_layout(&e_multi, &bloated_either)
            .unwrap_err()
            .contains("compact aligned variant extent"));
        let mut short_either = e_layout;
        short_either.size = 8;
        assert!(verify_layout(&e_multi, &short_either)
            .unwrap_err()
            .contains("escapes enclosing"));
    }
}
