use super::{Type, VerifiedProject};
use crate::{lexer::Token, parser, Diagnostic};

// Only this child of the verifier constructs a native program. Its expressions
// have one value type (public u16), and all operands refer to resolved IDs.
pub struct Program {
    entry: usize,
    functions: Vec<Function>,
}
impl Program {
    pub fn entry(&self) -> usize {
        self.entry
    }
    pub fn functions(&self) -> &[Function] {
        &self.functions
    }
}
pub struct Function {
    pub id: usize,
    pub parameters: Vec<usize>,
    pub body: Block,
}
pub struct Block {
    pub bindings: Vec<(usize, Expr)>,
    pub exit: Exit,
}
pub enum Exit {
    Return(Expr),
    If {
        local: usize,
        comparison: Comparison,
        bound: u64,
        yes: Box<Block>,
        no: Box<Block>,
    },
}
pub enum Expr {
    Constant(u16),
    Local(usize),
    Call(usize, Vec<Expr>),
    Binary(Arithmetic, Box<Expr>, Box<Expr>),
}
#[derive(Clone, Copy)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}
#[derive(Clone, Copy)]
pub enum Comparison {
    Equal,
    Unequal,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl VerifiedProject<'_> {
    pub fn native(&self) -> Result<Program, Diagnostic> {
        let entry = self
            .typed
            .functions
            .iter()
            .find(|f| f.entry)
            .ok_or_else(|| {
                Diagnostic(0, 1, "native builds require function main() -> u16".into())
            })?;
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
            for ty in f.parameters.iter().chain(std::iter::once(&f.result)) {
                match ty {
                    Type::Integer(_) => (),
                    Type::Secret => {
                        return Err(f.syntax.name.error(
                            "native secret handling requires backend support for zeroization",
                        ))
                    }
                    _ => {
                        return Err(f
                            .syntax
                            .name
                            .error("native builds currently support only public integer types"))
                    }
                }
            }
            functions.push(Function {
                id: f.syntax.name.offset,
                parameters: f
                    .syntax
                    .parameters
                    .iter()
                    .map(|(name, _)| name.offset)
                    .collect(),
                body: self.native_block(&f.syntax.body)?,
            });
        }
        Ok(Program {
            entry: entry.syntax.name.offset,
            functions,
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
        Ok(match expr {
            Atom(t) if t.kind == "number" => Expr::Constant(
                u16::try_from(t.integer()?)
                    .map_err(|_| t.error("native integer literal must fit u16"))?,
            ),
            Atom(t) => Expr::Local(self.resolved(*t)?),
            Call(None, t, _) if t.text == "Unseen" => {
                return Err(
                    t.error("native secret handling requires backend support for zeroization")
                )
            }
            Call(_, t, args) => Expr::Call(
                self.resolved(*t)?,
                args.iter()
                    .map(|arg| self.native_expr(arg))
                    .collect::<Result<_, _>>()?,
            ),
            Borrow(t, _) => return Err(t.error("native borrows are unsupported")),
            Binary(op, a, b) => Expr::Binary(
                self.typed.arithmetic[&op.offset],
                Box::new(self.native_expr(a)?),
                Box::new(self.native_expr(b)?),
            ),
        })
    }
}

impl Comparison {
    pub(super) fn resolve(op: Token<'_>) -> Result<Self, Diagnostic> {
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
    pub(super) fn resolve(op: Token<'_>) -> Result<Self, Diagnostic> {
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
