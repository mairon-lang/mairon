use super::{Type, VerifiedProject};
use crate::{lexer::Token, parser, Diagnostic};

// Only this child of the verifier constructs a native program. Its expressions
// have public scalar types, and all name operands refer to resolved IDs.
pub struct Program {
    entry: usize,
    modules: Vec<Module>,
    functions: Vec<Function>,
    refinements: Vec<WordRefinement>,
}
impl Program {
    pub fn entry(&self) -> usize {
        self.entry
    }
    pub fn functions(&self) -> &[Function] {
        &self.functions
    }

    pub fn modules(&self) -> &[Module] {
        &self.modules
    }

    pub fn refinements(&self) -> &[WordRefinement] {
        &self.refinements
    }

    pub fn entry_expression(&self) -> Option<&Expr> {
        let [function] = self.functions() else {
            return None;
        };
        if self.modules.len() != 1
            || !self.modules[0].imports.is_empty()
            || function.exported
            || !self.refinements.is_empty()
            || function.id != self.entry
            || !function.parameters.is_empty()
            || !function.body.bindings.is_empty()
        {
            return None;
        }
        match &function.body.exit {
            Exit::Return(expr) => Some(expr),
            _ => None,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Scalar {
    Word,
    Bool,
}
#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Signature {
    Word,
    RefinedWord(usize),
    Bool,
}
impl Signature {
    pub fn scalar(self) -> Scalar {
        match self {
            Self::Word | Self::RefinedWord(_) => Scalar::Word,
            Self::Bool => Scalar::Bool,
        }
    }
}

/// Module index is its position in the captured project. Only direct imports
/// grant access to exported functions. Alias names are bound by source replay.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Module {
    pub imports: Vec<usize>,
}
impl Module {
    pub fn resolved(aliases: &std::collections::HashMap<String, usize>) -> Self {
        let mut imports: Vec<_> = aliases.values().copied().collect();
        imports.sort_unstable();
        imports.dedup();
        Self { imports }
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WordRefinement {
    pub id: usize,
    pub module: usize,
    pub conditions: Vec<(Comparison, u64)>,
}

impl WordRefinement {
    pub fn lower(module: usize, source: &parser::Refinement) -> Result<Self, Diagnostic> {
        Ok(Self {
            id: source.name.offset,
            module,
            conditions: source
                .conditions
                .iter()
                .map(|(op, bound)| Ok((Comparison::resolve(*op)?, *bound)))
                .collect::<Result<_, Diagnostic>>()?,
        })
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Function {
    pub id: usize,
    pub module: usize,
    pub exported: bool,
    pub parameters: Vec<(usize, Signature)>,
    pub result: Signature,
    pub body: Block,
}
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block {
    pub bindings: Vec<(usize, Expr)>,
    pub exit: Exit,
}
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Exit {
    Return(Expr),
    When {
        condition: Expr,
        yes: Box<Block>,
        no: Box<Block>,
    },
    If {
        local: usize,
        comparison: Comparison,
        bound: u64,
        yes: Box<Block>,
        no: Box<Block>,
    },
}
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Expr {
    Constant(u16),
    Bool(bool),
    Compare(Comparison, Box<Expr>, Box<Expr>),
    Local(usize),
    Call(usize, CallKind, Vec<Expr>),
    Binary(Arithmetic, Box<Expr>, Box<Expr>),
}
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
pub enum CallKind {
    Local,
    Imported,
}
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}
#[derive(Clone, Copy, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Comparison {
    Equal,
    Unequal,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

pub struct CredentialEntry {
    result: u16,
    steps: Vec<ProtectedStep>,
}
const MAX_PROTECTED_STEPS: usize = 1024;
/// Each step consumes the sole live protected value. Comparisons are total;
/// their protected result is never released by the hosted return rule.
#[derive(Clone, Copy)]
pub enum ProtectedStep {
    Move(Scalar),
    Compare(Scalar, Comparison),
}
impl ProtectedStep {
    pub fn evidence(self) -> u8 {
        match self {
            Self::Move(Scalar::Word) => 1,
            Self::Move(Scalar::Bool) => 2,
            Self::Compare(ty, op) => {
                let base = match ty {
                    Scalar::Word => 16,
                    Scalar::Bool => 32,
                };
                base + match op {
                    Comparison::Equal => 0,
                    Comparison::Unequal => 1,
                    Comparison::Less => 2,
                    Comparison::LessEqual => 3,
                    Comparison::Greater => 4,
                    Comparison::GreaterEqual => 5,
                }
            }
        }
    }
}
impl CredentialEntry {
    pub fn result(&self) -> u16 {
        self.result
    }
    pub fn steps(&self) -> &[ProtectedStep] {
        &self.steps
    }
}

impl VerifiedProject<'_> {
    /// Recognize the one supported protected entry *after* source admission,
    /// type checking and ownership verification. Other cases follow the
    /// rejecting projection. The argument must resolve to this grant.
    pub fn credential_entry(&self) -> Option<CredentialEntry> {
        let [function] = self.typed.functions.as_slice() else {
            return None;
        };
        let [Type::Resource(source)] = function.parameters.as_slice() else {
            return None;
        };
        if *source != super::UNSEEN_WORD_SOURCE
            || !function.entry
            || !function.syntax.effects.is_empty()
            || !matches!(function.result, Type::Integer(None))
        {
            return None;
        }
        let [parser::Statement::Bind {
            name: first,
            value: parser::Expression::Acquire(_, arg),
            ..
        }, rest @ ..] = function.syntax.body.statements.as_slice()
        else {
            return None;
        };
        let parser::Expression::Atom(token) = arg.as_ref() else {
            return None;
        };
        if self.resolved(*token).ok()? != function.syntax.parameters[0].0.offset {
            return None;
        }
        let parser::Exit::Return(parser::Expression::Atom(value)) = &function.syntax.body.exit
        else {
            return None;
        };
        if value.kind != "number" {
            return None;
        }
        let mut current = first.offset;
        let mut ty = Scalar::Word;
        let mut steps = Vec::new();
        for stmt in rest {
            if steps.len() == MAX_PROTECTED_STEPS {
                return None;
            }
            let parser::Statement::Bind { name, value, .. } = stmt else {
                return None;
            };
            let before = steps.len();
            ty = self.protected_expression(value, current, ty, &mut steps)?;
            if before == steps.len() {
                steps.push(ProtectedStep::Move(ty));
            }
            current = name.offset;
        }
        Some(CredentialEntry {
            result: u16::try_from(value.integer().ok()?).ok()?,
            steps,
        })
    }

    // Follow the single protected operand down to the resolved live slot,
    // then record each comparison in evaluation order. Only literal siblings
    // may disappear: other expressions can fail or have observable effects.
    fn protected_expression(
        &self,
        expr: &parser::Expression,
        current: usize,
        ty: Scalar,
        steps: &mut Vec<ProtectedStep>,
    ) -> Option<Scalar> {
        match expr {
            parser::Expression::Atom(t) if self.typed.symbols.get(&t.offset) == Some(&current) => {
                Some(ty)
            }
            parser::Expression::Binary(op, left, right) => {
                let comparison = *self.typed.comparisons.get(&op.offset)?;
                let literal_kind = |expr: &parser::Expression| match expr {
                    parser::Expression::Atom(t) if t.kind == "number" => Some(Scalar::Word),
                    parser::Expression::Atom(t) if t.boolean() => Some(Scalar::Bool),
                    _ => None,
                };
                let (operand, literal) = match (literal_kind(left), literal_kind(right)) {
                    (Some(kind), None) => (right, kind),
                    (None, Some(kind)) => (left, kind),
                    _ => return None,
                };
                let input = self.protected_expression(operand, current, ty, steps)?;
                if input != literal || steps.len() >= MAX_PROTECTED_STEPS {
                    return None;
                }
                steps.push(ProtectedStep::Compare(input, comparison));
                Some(Scalar::Bool)
            }
            _ => None,
        }
    }

    pub fn native(&self) -> Result<Program, Diagnostic> {
        let entry = self
            .typed
            .functions
            .iter()
            .find(|f| f.entry)
            .ok_or_else(|| {
                Diagnostic(0, 1, "native builds require function main() -> u16".into())
            })?;
        if entry
            .parameters
            .iter()
            .any(|ty| matches!(ty,Type::Resource(r) if *r==super::UNSEEN_WORD_SOURCE))
        {
            return Err(entry.syntax.name.error("unsupported hosted credential operation: use a single read, protected moves or total comparisons with public literals, and a public literal return"));
        }
        if !entry.parameters.is_empty() || !matches!(entry.result, Type::Integer(None)) {
            return Err(entry
                .syntax
                .name
                .error("native entry must have signature function main() -> u16"));
        }
        let mut functions = Vec::new();
        for f in &self.typed.functions {
            if let Some(effect) = f.syntax.effects.first() {
                return Err(effect.error("native builds currently support only pure functions"));
            }
            let scalar = |ty: &Type| match ty {
                Type::Integer(None) => Ok(Signature::Word),
                Type::Integer(Some(ty)) => Ok(Signature::RefinedWord(ty.name.offset)),
                Type::Bool => Ok(Signature::Bool),
                Type::Secret | Type::SecretBool => Err(f
                    .syntax
                    .name
                    .error("native secret handling requires backend support for zeroization")),
                _ => Err(f
                    .syntax
                    .name
                    .error("native builds currently support only pure public scalars")),
            };
            functions.push(Function {
                id: f.syntax.name.offset,
                module: f.module,
                exported: f.syntax.public,
                parameters: f
                    .syntax
                    .parameters
                    .iter()
                    .zip(&f.parameters)
                    .map(|((name, _), ty)| Ok((name.offset, scalar(ty)?)))
                    .collect::<Result<_, Diagnostic>>()?,
                result: scalar(&f.result)?,
                body: self.native_block(&f.syntax.body)?,
            });
        }
        Ok(Program {
            entry: entry.syntax.name.offset,
            modules: self.typed.imports.iter().map(Module::resolved).collect(),
            functions,
            refinements: self
                .typed
                .refinements
                .iter()
                .map(|&(module, ty)| WordRefinement::lower(module, ty))
                .collect::<Result<_, _>>()?,
        })
    }

    fn resolved(&self, site: Token<'_>) -> Result<usize, Diagnostic> {
        self.typed
            .symbols
            .get(&site.offset)
            .copied()
            .ok_or_else(|| site.error("missing verified symbol identity"))
    }

    fn native_block(&self, block: &parser::Block<'_>) -> Result<Block, Diagnostic> {
        let mut bindings = Vec::new();
        for statement in &block.statements {
            match statement {
                parser::Statement::Bind { name, value, .. } => {
                    bindings.push((name.offset, self.native_expr(value)?))
                }
                parser::Statement::Close(site, _) => {
                    return Err(site.error("native file operations are unsupported"))
                }
            }
        }
        let exit = match &block.exit {
            parser::Exit::Return(value) => Exit::Return(self.native_expr(value)?),
            parser::Exit::When { condition, yes, no } => Exit::When {
                condition: self.native_expr(condition)?,
                yes: Box::new(self.native_block(yes)?),
                no: Box::new(self.native_block(no)?),
            },
            parser::Exit::If {
                name,
                op,
                bound,
                yes,
                no,
            } => Exit::If {
                local: self.resolved(*name)?,
                comparison: self.typed.comparisons[&op.offset],
                bound: *bound,
                yes: Box::new(self.native_block(yes)?),
                no: Box::new(self.native_block(no)?),
            },
            parser::Exit::Open { disk, .. } => {
                return Err(disk.error("native file operations are unsupported"))
            }
            parser::Exit::Shadow(site, _) => {
                return Err(site.error("native shadow blocks are unsupported"))
            }
        };
        Ok(Block { bindings, exit })
    }

    fn native_expr(&self, expr: &parser::Expression<'_>) -> Result<Expr, Diagnostic> {
        use parser::Expression::*;
        if matches!(
            self.typed.types.get(&expr.site().offset),
            Some(Type::Secret | Type::SecretBool)
        ) {
            return Err(expr
                .site()
                .error("native secret handling requires backend support for zeroization"));
        }
        Ok(match expr {
            Atom(t) if t.kind == "number" => Expr::Constant(
                u16::try_from(t.integer()?)
                    .map_err(|_| t.error("native integer literal must fit u16"))?,
            ),
            Atom(t) if t.boolean() => Expr::Bool(t.text == "true"),
            Atom(t) => Expr::Local(self.resolved(*t)?),
            Call(None, t, _) if t.text == "Unseen" => {
                return Err(
                    t.error("native secret handling requires backend support for zeroization")
                )
            }
            Call(qualifier, t, args) => Expr::Call(
                self.resolved(*t)?,
                if qualifier.is_some() { CallKind::Imported } else { CallKind::Local },
                args.iter()
                    .map(|arg| self.native_expr(arg))
                    .collect::<Result<_, _>>()?,
            ),
            Acquire(t,_)=>return Err(t.error("unsupported hosted credential operation: use a single read, protected moves or total comparisons with public literals, and a public literal return")),
            Borrow(t, _) => return Err(t.error("native borrows are unsupported")),
            Binary(op, a, b) if op.comparison() => Expr::Compare(
                self.typed.comparisons[&op.offset],
                Box::new(self.native_expr(a)?),
                Box::new(self.native_expr(b)?),
            ),
            Binary(op, a, b) => Expr::Binary(
                self.typed.arithmetic[&op.offset],
                Box::new(self.native_expr(a)?),
                Box::new(self.native_expr(b)?),
            ),
        })
    }
}

impl Comparison {
    pub(crate) fn resolve(op: Token<'_>) -> Result<Self, Diagnostic> {
        Ok(match op.text {
            "==" => Comparison::Equal,
            "!=" => Comparison::Unequal,
            "<" => Comparison::Less,
            "<=" => Comparison::LessEqual,
            ">" => Comparison::Greater,
            ">=" => Comparison::GreaterEqual,
            _ => return Err(op.error("unsupported native comparison")),
        })
    }
    pub(super) fn smt(self) -> &'static str {
        match self {
            Self::Equal => "=",
            Self::Unequal => "distinct",
            Self::Less => "<",
            Self::LessEqual => "<=",
            Self::Greater => ">",
            Self::GreaterEqual => ">=",
        }
    }
}
impl Arithmetic {
    pub(crate) fn resolve(op: Token<'_>) -> Result<Self, Diagnostic> {
        Ok(match op.text {
            "+" => Arithmetic::Add,
            "-" => Arithmetic::Subtract,
            "*" => Arithmetic::Multiply,
            "/" => Arithmetic::Divide,
            "%" => Arithmetic::Remainder,
            _ => return Err(op.error("unsupported native arithmetic")),
        })
    }
    pub(super) fn smt(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Subtract => "-",
            Self::Multiply => "*",
            Self::Divide => "div",
            Self::Remainder => "mod",
        }
    }
}
