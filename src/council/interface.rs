//! Evidence for the local product interfaces and the enclosing public graph.
//! Module identities follow import discovery order. The graph is rebuilt
//! from the checked imports, never taken from the scalar function table.
use crate::instance::GenericEvidence;
use crate::{budget, lexer, parser};
use std::collections::{HashMap, HashSet};
pub(crate) type Imports = std::collections::BTreeMap<(String, String), &'static str>;

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ModuleEvidence {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generic: Option<GenericEvidence>,
    pub names: Vec<String>,
    pub start: usize,
    pub nominal: Option<String>,
    pub scalar: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub structural_v1: Option<Vec<crate::structural::Op>>,
}
/// Keys are project-wide declaration identities. Empty vectors still
/// require the invocation and a checked completion edge.
#[derive(Default)]
pub(crate) struct Products {
    pub outputs: HashMap<usize, Vec<usize>>,
    pub reads: HashMap<usize, (usize, usize)>,
}
pub(super) fn check(evidence: &str, subject: &[u8]) -> Result<Products, String> {
    let modules: Vec<ModuleEvidence> =
        serde_json::from_str(evidence).map_err(|_| "invalid composite module evidence")?;
    if modules.is_empty()
        || modules.len() > budget::MODULES
        || !modules
            .iter()
            .any(|m| m.nominal.is_some() || m.generic.is_some())
        || serde_json::to_string(&modules).map_err(|_| "invalid module encoding")? != evidence
    {
        return Err("noncanonical composite project".into());
    }
    let mut names = HashMap::new();
    let mut work = budget::TOKENS;
    let mut specializations = crate::instance::MAX_SPECIALIZATIONS;
    for (i, m) in modules.iter().enumerate() {
        if let Some(g) = &m.generic {
            let count = g
                .typed_instances
                .iter()
                .chain(&g.nominals)
                .filter(|inst| !inst.arguments.is_empty())
                .count();
            specializations = specializations
                .checked_sub(count)
                .ok_or("project specialization count exhausted")?;
        }
        if let Some(ops) = &m.structural_v1 {
            work = work
                .checked_sub(ops.len())
                .ok_or("structural operation capacity exceeded")?;
        }
        if m.generic.is_none() && m.nominal.is_some() != m.structural_v1.is_some()
            || (m.nominal.is_some() && !m.scalar.is_empty())
        {
            return Err("invalid structural representation".into());
        }
        if m.generic.is_some() && (m.nominal.is_some() || !m.scalar.is_empty()) {
            return Err("unexpected secondary generic representation".into());
        }
        if (i != 0 && m.names.is_empty())
            || m.names.windows(2).any(|w| w[0] >= w[1])
            || m.names
                .iter()
                .any(|name| name.is_empty() || names.insert(name.as_str(), i).is_some())
        {
            return Err("duplicate or unnamed composite module".into());
        }
    }
    let mut programs = vec![];
    let mut graph = vec![];
    let mut end = 0;
    let mut next = 1;
    let mut remaining = budget::TOKENS;
    let mut replay_work = budget::GENERIC_WORK;
    for (i, m) in modules.iter().enumerate() {
        if i >= next || (i == 0 && m.start != 0) || m.start < end {
            return Err("invalid module discovery order or overlapping declarations".into());
        }
        let (p, span, cost) = if let Some(g) = &m.generic {
            let concrete = super::generic::check_module(
                g,
                if m.structural_v1.is_some() {
                    0
                } else {
                    m.start
                },
                m.structural_v1.as_deref().unwrap_or_default(),
                &mut replay_work,
            )?;
            if m.structural_v1.is_some() == concrete.program.composites.is_empty() {
                return Err("missing or extraneous generic structure".into());
            }
            if !concrete.program.resources.is_empty()
                || concrete
                    .program
                    .functions
                    .iter()
                    .any(|f| f.parameters.iter().any(|(_, t)| t.borrow.is_some()))
            {
                return Err("generic resources and loans are source-check only".into());
            }
            (concrete.program, concrete.span, concrete.cost)
        } else if let Some(source) = &m.nominal {
            if source.len() > budget::SOURCE_BYTES {
                return Err("structural source too large".into());
            }
            let tokens = lexer::lex(source).map_err(|e| e.2.text)?;
            let n = tokens.len();
            if n > remaining {
                return Err("structural source capacity exceeded".into());
            }
            (
                parser::parse(tokens, source.len()).map_err(|e| e.2.text)?,
                source.len(),
                n,
            )
        } else {
            let mut tokens = lexer::lex(&m.scalar).map_err(|e| e.2.text)?;
            let n = tokens.len();
            if m.start > budget::SOURCE_BYTES
                || m.scalar.len() > budget::SOURCE_BYTES - m.start
                || n > remaining
            {
                return Err("composite declaration budget exceeded".into());
            }
            for t in &mut tokens {
                t.offset += m.start;
            }
            (
                parser::parse(tokens, m.start + m.scalar.len()).map_err(|e| e.2.text)?,
                m.scalar.len(),
                n,
            )
        };
        end = m
            .start
            .checked_add(span)
            .filter(|&n| n <= budget::SOURCE_BYTES)
            .ok_or("composite declaration budget exceeded")?
            + 1;
        remaining = remaining
            .checked_sub(cost)
            .ok_or("composite project token budget exceeded")?;
        let mut declared = HashSet::new();
        if (m.structural_v1.is_none() && !p.composites.is_empty())
            || p.functions.iter().any(|f| !declared.insert(f.name.text))
        {
            return Err("invalid scalar function identities".into());
        }
        let mut imports = HashMap::new();
        for t in &p.imports {
            let target = *names
                .get(t.text)
                .ok_or("missing composite import authority")?;
            if target > next || imports.insert(t.text.to_owned(), target).is_some() {
                return Err("invalid composite module identity".into());
            }
            if target == next {
                next += 1
            }
        }
        graph.push(imports);
        programs.push(p);
    }
    if names
        .keys()
        .any(|n| !graph.iter().any(|edges| edges.contains_key(*n)))
    {
        return Err("unbound module name".into());
    }
    let mut products = Products::default();
    let symbols: Vec<_> = modules
        .iter()
        .map(|m| crate::structural::Symbols::new(m.structural_v1.as_deref().unwrap_or_default()))
        .collect();
    for (i, (m, edges)) in modules.iter().zip(&graph).enumerate() {
        if m.structural_v1.is_none() {
            continue;
        }
        let mut visible = Imports::new();
        for (alias, &target) in edges {
            let p = &programs[target];
            for f in p.functions.iter().filter(|f| f.public) {
                let mut ty = f.result.name.text;
                if let Some(t) = p.types.iter().find(|t| t.name.text == ty) {
                    ty = t.base.text
                }
                let family = match ty {
                    "bool" => "bool",
                    "unit" => "unit",
                    "natural" => "natural",
                    "integer" => "integer",
                    _ => return Err("nonpublic imported result".into()),
                };
                visible.insert((alias.clone(), f.name.text.to_owned()), family);
            }
        }
        let ops = m
            .structural_v1
            .as_deref()
            .ok_or("missing structural witness")?;
        if ops.is_empty() {
            return Err("missing structural operations".into());
        }
        if let Some((crate::structural::Op::DeclarationsOnly, rules)) = ops.split_first() {
            // Inactive declarations must not hide a function that mentions a
            // nominal interface. Scalar replay still covers every such body.
            let p = &mut programs[i];
            let nominal: HashSet<_> = p.composites.iter().map(|d| d.name.text).collect();
            let mut in_function = false;
            let original = m.nominal.as_ref().ok_or("inactive generic structure")?;
            for t in lexer::lex(original).map_err(|e| e.2.text)? {
                if t.kind == "keyword" {
                    match t.text {
                        "function" | "export" => in_function = true,
                        "bundle" | "either" | "import" | "type" | "linear" => in_function = false,
                        _ => {}
                    }
                }
                if in_function && t.kind == "identifier" && nominal.contains(t.text) {
                    return Err("missing active structural function".into());
                }
            }
            p.functions.clear();
            super::correspondence::check(p, rules, &visible)?;
        } else {
            super::correspondence::check(&programs[i], ops, &visible)?;
        }
        let (view, span) = if let Some(g) = &m.generic {
            let c = super::generic::check(g, m.start, ops)?;
            (
                crate::structural::adapt(c.program, c.span, c.cost, ops, &symbols[i], m.start)?,
                c.span,
            )
        } else {
            let original = m.nominal.as_ref().ok_or("missing nominal module")?;
            (
                crate::structural::materialize(original, ops, &symbols[i], m.start)?,
                original.len(),
            )
        };
        let n = view.origins.len();
        let limit = modules
            .get(i + 1)
            .map_or(budget::SOURCE_BYTES + 1, |next| next.start);
        if m.start + span + n >= limit {
            return Err("overlapping structural identities".into());
        }
        remaining = remaining
            .checked_sub(n)
            .ok_or("structural project capacity exceeded")?;
        let program = &view.program;
        // Derive the ABI independently of the adapter's product table.
        // Match declaration order, original owners and each opaque slot key.
        let mut declarations = program.functions.iter();
        let mut pending = Vec::new();
        let mut owners = program.products.iter();
        let mut original_functions = programs[i].functions.iter();
        use crate::structural::Op;
        for op in ops {
            match op {
                Op::Unit => {
                    declarations.next().ok_or("missing unit helper")?;
                }
                Op::Slot(owner, index, _) => {
                    let slot = declarations.next().ok_or("missing result signature")?;
                    if *index != pending.len()
                        || slot.public
                        || !slot.parameters.is_empty()
                        || Some(slot.name.text) != symbols[i].slot(*owner, *index)
                    {
                        return Err("incorrect slot mapping".into());
                    }
                    pending.push(slot.name.offset);
                }
                Op::Function(id, export, _, product) => {
                    let f = declarations.next().ok_or("missing structural function")?;
                    let original = original_functions
                        .next()
                        .ok_or("unknown structural origin")?;
                    if original.name.offset != *id
                        || original.name.text != f.name.text
                        || f.public != *export
                    {
                        return Err("structural declaration mismatch".into());
                    }
                    if !product {
                        continue;
                    }
                    let (owner, slots) = owners.next().ok_or("missing product owner")?;
                    if *owner != f.name.offset || *slots != pending {
                        return Err("incorrect product publication".into());
                    }
                    let args = f
                        .parameters
                        .iter()
                        .filter(|(_, t)| t.name.text != "unit")
                        .count();
                    for (index, &id) in pending.iter().enumerate() {
                        if products.reads.insert(id, (args, index)).is_some() {
                            return Err("invalid result identity".into());
                        }
                    }
                    products
                        .outputs
                        .insert(f.name.offset, std::mem::take(&mut pending));
                }
                _ => {}
            }
        }
        if !pending.is_empty() || owners.next().is_some() || original_functions.next().is_some() {
            return Err("incomplete product interface".into());
        }
        programs[i] = view.program;
    }
    // Source replay resolves qualified calls only through this module's
    // direct import map and the target's exported declaration identities.
    super::source::check(&programs, &graph, subject)?;
    Ok(products)
}
