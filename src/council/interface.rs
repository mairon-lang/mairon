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
    for (i, m) in modules.iter().enumerate() {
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
    for (i, m) in modules.iter().enumerate() {
        if i >= next || (i == 0 && m.start != 0) || m.start < end {
            return Err("invalid module discovery order or overlapping declarations".into());
        }
        let (p, span, cost) = if let Some(g) = &m.generic {
            let concrete = super::generic::check(g, m.start)?;
            (concrete.program, concrete.span, concrete.cost)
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
        if !p.composites.is_empty() || p.functions.iter().any(|f| !declared.insert(f.name.text)) {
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
    for ((m, edges), program) in modules.iter().zip(&graph).zip(&programs) {
        let Some(original) = &m.nominal else { continue };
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
        let declarations: HashMap<_, _> =
            program.functions.iter().map(|f| (f.name.text, f)).collect();
        for (owner, names) in super::correspondence::check(original, &m.scalar, &visible)? {
            let f = declarations
                .get(owner.as_str())
                .ok_or("missing composite declaration")?;
            let args = f
                .parameters
                .iter()
                .filter(|(_, t)| t.name.text != "unit")
                .count();
            let mut slots = vec![];
            for name in names {
                let id = declarations
                    .get(name.as_str())
                    .ok_or("missing result identity")?
                    .name
                    .offset;
                products.reads.insert(id, (args, slots.len()));
                slots.push(id);
            }
            products.outputs.insert(f.name.offset, slots);
        }
    }
    // Source replay resolves qualified calls only through this module's
    // direct import map and the target's exported declaration identities.
    super::source::check(&programs, &graph, subject)?;
    Ok(products)
}
