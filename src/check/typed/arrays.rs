//! An array owns an ordered vector of immutable initializer identities.
//! Scalar proof locals witness explicit expressions only. They never define
//! the array type and this projection cannot be used for native issuance.
use super::*;
use crate::parser::arrays::{Access, Initializer, Source, Spelling};
use native::NumFamily;

#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) enum Identity {
    Boolean,
    Number(NumFamily, Option<usize>),
    Array(Box<Self>, u128),
}

#[derive(Debug)]
pub(crate) struct Value {
    pub owner: usize,
    pub literal: usize,
    pub ty: Identity,
    pub elements: Vec<usize>,
}

fn scalar(t: Type<'_>, site: Token<'_>) -> Result<Identity, Diagnostic> {
    match t {
        Type::Bool => Ok(Identity::Boolean),
        Type::Num(f, d) => Ok(Identity::Number(f, d.map(|r| r.name.offset))),
        _ => Err(site.error("arrays require public scalar elements")),
    }
}

fn decimal(t: Token<'_>) -> Result<u128, Diagnostic> {
    t.text.parse().map_err(|_| {
        t.property(
            "F1502",
            "resource-limit",
            "array numeral exceeds compiler capacity",
        )
    })
}

fn identity(t: &Spelling<'_>, module: &Module<'_>) -> Result<Identity, Diagnostic> {
    match t {
        Spelling::Name(n) => scalar(module.resolve(*n)?, *n),
        Spelling::Array(_, inner, count) => Ok(Identity::Array(
            Box::new(identity(inner, module)?),
            decimal(*count)?,
        )),
    }
}

// Intern unspellable names and decimal counts for the scalar proof view.
// A declared length is never used as an allocation size.
#[derive(Default)]
pub(crate) struct Symbols {
    names: BTreeMap<usize, String>,
    counts: BTreeMap<usize, String>,
}

impl Symbols {
    pub fn new(source: &Source<'_>) -> Self {
        let mut symbols = Self::default();
        for b in &source.bindings {
            if let Initializer::Literal(_, items) = &b.value {
                for site in std::iter::once(b.name).chain(items.iter().map(|(t, _)| *t)) {
                    symbols
                        .names
                        .insert(site.offset, format!("#{}", site.offset));
                }
                symbols
                    .counts
                    .insert(b.name.offset, items.len().to_string());
            }
        }
        symbols
    }
    fn local<'a>(&'a self, site: Token<'a>, target: usize) -> Token<'a> {
        Token {
            kind: "identifier",
            text: &self.names[&target],
            ..site
        }
    }
}

fn signature(name: Token<'_>) -> SignatureType<'_> {
    SignatureType {
        name,
        borrow: None,
        inner: None,
    }
}

type Owners<'a> = HashMap<&'a str, (Token<'a>, &'a [(Token<'a>, Expression<'a>)])>;

fn lower<'a>(
    e: &mut Expression<'a>,
    source: &Source<'a>,
    owners: &Owners<'a>,
    symbols: &'a Symbols,
) -> Result<(), Diagnostic> {
    match e {
        Expression::Atom(t) => {
            if let Some(access) = source.accesses.get(&t.offset) {
                let (owner, items) = owners
                    .get(t.text)
                    .ok_or_else(|| t.error("expected a preceding immutable array"))?;
                let target = match access {
                    Access::Length(_) => owner.offset,
                    Access::Index(_, index) => {
                        let n = decimal(*index)?;
                        usize::try_from(n)
                            .ok()
                            .and_then(|i| items.get(i))
                            .ok_or_else(|| {
                                index.error(format!(
                                    "array index {n} outside length {}",
                                    items.len()
                                ))
                            })?
                            .0
                            .offset
                    }
                };
                *t = symbols.local(*t, target);
            } else if t.kind == "identifier" && owners.contains_key(t.text) {
                return Err(t.error("whole-array transfer is unsupported"));
            }
        }
        Expression::Negate(_, a) => lower(a, source, owners, symbols)?,
        Expression::Binary(_, a, b) => {
            lower(a, source, owners, symbols)?;
            lower(b, source, owners, symbols)?;
        }
        _ => {
            return Err(e
                .site()
                .error("array checking requires pure scalar expressions without calls"))
        }
    }
    Ok(())
}

pub(crate) fn project<'a>(
    source: &'a Source<'a>,
    symbols: &'a Symbols,
) -> Result<Program<'a>, Diagnostic> {
    let mut statements = vec![];
    let mut owners = Owners::new();
    let mut names = HashSet::new();
    let mut work = crate::budget::TOKENS;
    let mut predicate_work = crate::budget::GENERIC_WORK;
    let mut spelling_bytes = crate::budget::SOURCE_BYTES;
    let costs: HashMap<_, _> = source
        .types
        .iter()
        .map(|r| (r.name.text, r.conditions.len()))
        .collect();
    for b in &source.bindings {
        if !names.insert(b.name.text) {
            return Err(b.name.error("duplicate local"));
        }
        let mut bind = |name,
                        annotation: Option<Token<'a>>,
                        mut value: Expression<'a>|
         -> Result<(), Diagnostic> {
            // Charge the implicit bind/name/to and one expression root.
            // Source tokens already bound the remaining expression nodes.
            let exhausted = || {
                b.name.property(
                    "F1502",
                    "resource-limit",
                    "array proof expansion budget exhausted",
                )
            };
            work = work.checked_sub(4).ok_or_else(exhausted)?;
            if let Some(t) = annotation {
                spelling_bytes = spelling_bytes.checked_sub(t.width).ok_or_else(exhausted)?;
                predicate_work = predicate_work
                    .checked_sub(costs.get(t.text).copied().unwrap_or_default())
                    .ok_or_else(exhausted)?;
            }
            lower(&mut value, source, &owners, symbols)?;
            statements.push(Statement::Bind {
                name,
                annotation: annotation.map(signature),
                value,
                mutable: false,
            });
            Ok(())
        };
        match (&b.value, &b.annotation) {
            (Initializer::Scalar(e), None) => bind(b.name, None, e.clone())?,
            (Initializer::Scalar(e), Some(Spelling::Name(t))) => bind(b.name, Some(*t), e.clone())?,
            (Initializer::Scalar(_), _) => {
                return Err(b.name.error("array binding requires a literal"))
            }
            (Initializer::Literal(open, items), annotation) => {
                let element = match annotation {
                    None if items.is_empty() => {
                        return Err(open.error("empty array requires an explicit Array type"))
                    }
                    None => None,
                    Some(Spelling::Array(root, inner, n)) => {
                        let count = decimal(*n)?;
                        if usize::try_from(count) != Ok(items.len()) {
                            return Err(n.error(format!(
                                "declared array length {count} differs from {} elements",
                                items.len()
                            )));
                        }
                        let Spelling::Name(t) = **inner else {
                            return Err(root.error("nested arrays are unsupported"));
                        };
                        Some(t)
                    }
                    _ => return Err(open.error("array literal requires an Array type")),
                };
                for (site, e) in items {
                    bind(symbols.local(*site, site.offset), element, e.clone())?;
                }
                let length = Token {
                    kind: "number",
                    text: &symbols.counts[&b.name.offset],
                    ..*open
                };
                bind(
                    symbols.local(b.name, b.name.offset),
                    None,
                    Expression::Atom(length),
                )?;
                owners.insert(b.name.text, (b.name, items));
            }
        }
    }
    let mut returned = source.returned.clone();
    lower(&mut returned, source, &owners, symbols)?;
    Ok(Program {
        types: source.types.clone(),
        functions: vec![Function {
            name: source.function,
            public: false,
            parameters: vec![],
            effects: vec![],
            result: signature(source.result),
            body: Block {
                statements,
                exit: Exit::Return(returned),
            },
        }],
        ..Program::default()
    })
}

pub(crate) fn resolve(
    source: &Source<'_>,
    program: &Program<'_>,
    ir: &TypedProject<'_>,
) -> Result<Vec<Value>, Diagnostic> {
    let module = collect(program, &ir.imports[0])?;
    let mut locals = HashMap::new();
    for instruction in &ir.functions[0].body.statements {
        if let Instruction::Bind(d, _) = instruction {
            locals.insert(d.name.offset, scalar(d.ty, d.name)?);
        }
    }
    let mut values = vec![];
    for b in &source.bindings {
        let Initializer::Literal(open, items) = &b.value else {
            continue;
        };
        let ty = if let Some(spelling) = &b.annotation {
            identity(spelling, &module)?
        } else {
            let first = items
                .first()
                .and_then(|(t, _)| locals.get(&t.offset))
                .ok_or_else(|| open.error("cannot infer array type"))?;
            Identity::Array(Box::new(first.clone()), items.len() as u128)
        };
        let Identity::Array(element, _) = &ty else {
            return Err(open.error("expected array type"));
        };
        let mut elements = vec![];
        for (site, _) in items {
            if locals.get(&site.offset) != Some(element) {
                return Err(site.error("incompatible array element identity"));
            }
            elements.push(site.offset);
        }
        values.push(Value {
            owner: b.name.offset,
            literal: open.offset,
            ty,
            elements,
        });
    }
    Ok(values)
}
