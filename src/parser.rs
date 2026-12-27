use crate::{lexer::Token, Diagnostic};
pub(crate) mod arrays;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refinement<'a> {
    pub name: Token<'a>,
    pub base: Token<'a>,
    pub conditions: Vec<(Token<'a>, i128)>,
}

#[derive(Debug, Clone)]
pub struct Function<'a> {
    pub name: Token<'a>,
    pub public: bool,
    pub parameters: Vec<(Token<'a>, SignatureType<'a>)>,
    pub result: SignatureType<'a>,
    pub effects: Vec<Token<'a>>,
    pub body: Block<'a>,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct SignatureType<'a> {
    pub name: Token<'a>,
    pub borrow: Option<BorrowKind>,
    pub inner: Option<Token<'a>>,
}

impl std::fmt::Display for SignatureType<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            out,
            "{}{}",
            self.borrow.map_or("", BorrowKind::prefix),
            self.name.text
        )?;
        if let Some(inner) = self.inner {
            write!(out, "<{}>", inner.text)?;
        }
        Ok(())
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum BorrowKind {
    Shared,
    Exclusive,
}

impl BorrowKind {
    pub fn prefix(self) -> &'static str {
        match self {
            Self::Shared => "show ",
            Self::Exclusive => "lend ",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Block<'a> {
    pub statements: Vec<Statement<'a>>,
    pub exit: Exit<'a>,
}

#[derive(Debug, Clone)]
pub enum Statement<'a> {
    FieldSet(Token<'a>, Vec<Token<'a>>, Expression<'a>),
    Bind {
        name: Token<'a>,
        annotation: Option<SignatureType<'a>>,
        value: Expression<'a>,
        mutable: bool,
    },
    Set {
        name: Token<'a>,
        value: Expression<'a>,
    },
    Close(Token<'a>, Token<'a>),
    Branch {
        site: Token<'a>,
        branch: Box<Exit<'a>>,
    },
    While {
        site: Token<'a>,
        condition: Expression<'a>,
        body: Box<Block<'a>>,
    },
}

#[derive(Debug, Clone)]
pub enum Exit<'a> {
    Unreachable(Token<'a>),
    Fallthrough(Token<'a>),
    ReturnUnit(Token<'a>),
    Break {
        site: Token<'a>,
        header: Token<'a>,
    },
    Continue {
        site: Token<'a>,
        header: Token<'a>,
    },
    Return(Expression<'a>),
    Shadow(Token<'a>, Expression<'a>),
    Open {
        name: Token<'a>,
        disk: Token<'a>,
        permit: Token<'a>,
        success: Box<Block<'a>>,
        failure: Box<Block<'a>>,
    },
    When {
        condition: Expression<'a>,
        yes: Box<Block<'a>>,
        no: Box<Block<'a>>,
    },
    If {
        name: Token<'a>,
        op: Token<'a>,
        bound: i128,
        yes: Box<Block<'a>>,
        no: Box<Block<'a>>,
    },
}

impl<'a> Exit<'a> {
    // Both arms are checked. Only an observed literal can exclude an arm
    // before substitution and value-dependent reasoning.
    pub(crate) fn continuing_arms(&self, yes: bool, no: bool) -> [bool; 2] {
        match self {
            Self::When {
                condition: Expression::Atom(t),
                ..
            } if t.boolean() => [yes && t.text == "true", no && t.text == "false"],
            _ => [yes, no],
        }
    }

    // A one-pass region cannot absorb an edge to the eliminated header.
    pub(crate) fn transfers_to(&self, site: Token<'a>, include_continue: bool) -> bool {
        match self {
            Self::Break { header, .. } => *header == site,
            Self::Continue { header, .. } => include_continue && *header==site,
            _ => self.arms().is_some_and(|arms| {
                arms.iter().any(|arm| {
                    arm.exit.transfers_to(site,include_continue) || arm.statements.iter().any(|stmt|
                    matches!(stmt, Statement::Branch { branch, .. } if branch.transfers_to(site,include_continue)))
                })
            }),
        }
    }

    pub(crate) fn arms(&self) -> Option<[&Block<'a>; 2]> {
        match self {
            Self::If { yes, no, .. } | Self::When { yes, no, .. } => Some([yes, no]),
            Self::Open {
                success, failure, ..
            } => Some([success, failure]),
            Self::Unreachable(_)
            | Self::Return(_)
            | Self::ReturnUnit(_)
            | Self::Shadow(..)
            | Self::Fallthrough(_)
            | Self::Break { .. }
            | Self::Continue { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expression<'a> {
    Field(Box<Self>, Token<'a>),
    Construct(Box<Self>, Vec<(Token<'a>, Self)>),
    Atom(Token<'a>),
    Negate(Token<'a>, Box<Expression<'a>>),
    Borrow(Token<'a>, BorrowKind),
    Acquire(Token<'a>, Box<Expression<'a>>),
    Call(Option<Token<'a>>, Token<'a>, Vec<Expression<'a>>),
    Binary(Token<'a>, Box<Expression<'a>>, Box<Expression<'a>>),
}

#[derive(Debug, Clone)]
pub struct Composite<'a> {
    pub name: Token<'a>,
    pub fields: Vec<(Token<'a>, Token<'a>)>,
    pub variants: Vec<(Token<'a>, Fields<'a>)>,
    pub contract: Option<Expression<'a>>,
}

type Fields<'a> = Vec<(Token<'a>, Token<'a>)>;
#[derive(Debug, Default)]
pub struct Program<'a> {
    pub(crate) arrays: Option<arrays::Syntax<'a>>,
    pub products: Vec<(usize, Vec<usize>)>,
    pub composites: Vec<Composite<'a>>,
    pub structure: Option<String>,
    pub imports: Vec<Token<'a>>,
    pub resources: Vec<Token<'a>>,
    pub types: Vec<Refinement<'a>>,
    pub functions: Vec<Function<'a>>,
}

/// Kept separate from Program so concrete admission cannot silently erase
/// parameters. Keys are project-relative source sites, including nested uses.
#[derive(Default, Debug)]
pub(crate) struct Templates<'a> {
    pub dimensions: std::collections::BTreeMap<usize, Token<'a>>,
    pub composite_tokens: std::collections::BTreeMap<usize, usize>,
    pub function_tokens: std::collections::BTreeMap<usize, usize>,
    pub parameters: std::collections::BTreeMap<usize, Vec<Token<'a>>>,
    pub arguments: std::collections::BTreeMap<usize, Vec<Token<'a>>>,
    pub uses: Vec<(Token<'a>, Token<'a>)>,
    pub local_calls: Vec<(Token<'a>, Token<'a>)>,
}

struct Parser<'a, 't> {
    accesses: Option<arrays::Syntax<'a>>,
    templates: Option<Templates<'a>>,
    owner: Option<Token<'a>>,
    tokens: std::iter::Peekable<std::iter::Copied<std::slice::Iter<'t, Token<'a>>>>,
    end: usize,
    structural: bool,
    qualified_calls: std::collections::HashSet<usize>,
    constructors: std::collections::HashSet<usize>,
    predicate: bool,
    enclosing_loop: Option<Token<'a>>,
}

impl<'a> Parser<'a, '_> {
    fn take_if(&mut self, text: &str) -> bool {
        self.tokens
            .next_if(|t| t.text == text && matches!(t.kind, "keyword" | "symbol"))
            .is_some()
    }

    fn expect(
        &mut self,
        what: &str,
        accept: impl FnOnce(Token<'a>) -> bool,
    ) -> Result<Token<'a>, Diagnostic> {
        match self.tokens.next() {
            Some(t) if accept(t) => Ok(t),
            Some(t) => Err(t.error(format!("expected {what}, found '{}'", t.text))),
            None => Err(Diagnostic(
                self.end,
                1,
                format!("expected {what}, found end of file").into(),
            )),
        }
    }

    fn symbol(&mut self, s: &str) -> Result<(), Diagnostic> {
        self.expect(s, |t| t.text == s && matches!(t.kind, "keyword" | "symbol"))
            .map(|_| ())
    }

    fn contextual(&mut self, word: &str) -> Result<Token<'a>, Diagnostic> {
        self.expect(word, |t| t.kind == "identifier" && t.text == word)
    }

    fn name(&mut self) -> Result<Token<'a>, Diagnostic> {
        self.expect("identifier", |t| t.kind == "identifier")
    }

    fn declaration(&mut self) -> Result<Token<'a>, Diagnostic> {
        let name = self.name()?;
        self.owner = Some(name);
        if self.templates.is_some() && self.take_if("<") {
            let params = self.list(">", Self::name)?;
            if params.is_empty() {
                return Err(name.error("expected a type parameter"));
            }
            self.templates
                .as_mut()
                .unwrap()
                .parameters
                .insert(name.offset, params);
        }
        Ok(name)
    }

    fn type_arguments(&mut self, root: Token<'a>, depth: usize) -> Result<(), Diagnostic> {
        if depth >= 64 {
            return Err(root.property("F1502", "resource-limit", "type nesting exceeds 64 levels"));
        }
        if self.take_if("<") {
            let mut args = Vec::new();
            loop {
                let arg = self.name()?;
                self.type_arguments(arg, depth + 1)?;
                args.push(arg);
                if self.accesses.is_some() && root.text == "Array" {
                    self.symbol(",")?;
                    let n = self.expect("decimal array length", |t| {
                        t.kind == "number" && t.text.bytes().all(|b| b.is_ascii_digit())
                    })?;
                    self.templates
                        .as_mut()
                        .unwrap()
                        .dimensions
                        .insert(root.offset, n);
                    self.accesses
                        .as_mut()
                        .unwrap()
                        .annotations
                        .insert(root.offset, (arg, n));
                    break;
                }
                if !self.take_if(",") {
                    break;
                }
            }
            self.symbol(">")?;
            self.templates
                .as_mut()
                .unwrap()
                .arguments
                .insert(root.offset, args);
        }
        Ok(())
    }

    fn type_use(&mut self, root: Token<'a>) -> Result<(), Diagnostic> {
        if self.templates.is_none()
            && self.accesses.is_some()
            && root.text == "Array"
            && self.take_if("<")
        {
            return self.array_annotation(root, 0);
        }
        if self.templates.is_some() {
            self.type_arguments(root, 0)?;
            self.templates
                .as_mut()
                .unwrap()
                .uses
                .push((self.owner.unwrap(), root));
        }
        Ok(())
    }

    fn fields(&mut self) -> Result<Vec<(Token<'a>, Token<'a>)>, Diagnostic> {
        self.symbol("{")?;
        let mut fields = Vec::new();
        while !self.take_if("}") {
            let name = self.name()?;
            self.symbol(":")?;
            let ty = self.name()?;
            self.type_use(ty)?;
            fields.push((name, ty));
        }
        Ok(fields)
    }

    fn composite(&mut self, sum: bool) -> Result<Composite<'a>, Diagnostic> {
        let before = self.tokens.len();
        let name = self.declaration()?;

        let mut decl = Composite {
            name,
            fields: vec![],
            variants: vec![],
            contract: None,
        };
        if sum {
            self.symbol("{")?;
            while !self.take_if("}") {
                let tag = self.name()?;
                let fields = if self.tokens.peek().is_some_and(|t| t.text == "{") {
                    self.fields()?
                } else {
                    vec![]
                };
                decl.variants.push((tag, fields));
            }
            if decl.variants.is_empty() {
                return Err(name.error("empty either"));
            }
        } else {
            decl.fields = self.fields()?;
            if self.take_if("where") {
                self.predicate = true;
                decl.contract = Some(self.expression(0, 0)?);
                self.predicate = false;
            }
        }
        if let Some(s) = &mut self.templates {
            s.composite_tokens
                .insert(name.offset, before - self.tokens.len());
        }
        Ok(decl)
    }

    fn refinement(&mut self) -> Result<Refinement<'a>, Diagnostic> {
        let name = self.name()?;
        self.symbol("=")?;
        let base = self.name()?;
        self.symbol("where")?;
        let mut conditions = Vec::new();
        loop {
            self.symbol("itself")?;
            conditions.push(self.comparison()?);
            if !self.take_if("&&") {
                break;
            }
        }
        Ok(Refinement {
            name,
            base,
            conditions,
        })
    }

    fn function(&mut self, public: bool) -> Result<Function<'a>, Diagnostic> {
        let before = self.tokens.len();
        let name = self.declaration()?;
        self.symbol("(")?;
        let mut parameters = Vec::new();
        if !self.take_if(")") {
            loop {
                let param = self.name()?;
                self.symbol(":")?;
                let borrow = self.borrow_kind();
                parameters.push((param, self.signature_type(borrow)?));
                if !self.take_if(",") {
                    break;
                }
            }
            self.symbol(")")?;
        }
        self.symbol("->")?;
        let result = self.signature_type(None)?;
        let effects = if self.take_if("!") {
            self.symbol("{")?;
            self.list("}", Self::name)?
        } else {
            Vec::new()
        };
        let body = self.block(0)?;
        if let Some(syntax) = &mut self.templates {
            syntax
                .function_tokens
                .insert(name.offset, before - self.tokens.len());
        }
        Ok(Function {
            name,
            public,
            parameters,
            result,
            effects,
            body,
        })
    }

    fn signature_type(
        &mut self,
        borrow: Option<BorrowKind>,
    ) -> Result<SignatureType<'a>, Diagnostic> {
        let name = self.name()?;
        let inner = if self.templates.is_none()
            && self.accesses.is_some()
            && name.text == "Array"
            && self.take_if("<")
        {
            self.array_annotation(name, 0)?;
            None
        } else if self.templates.is_some() {
            self.type_use(name)?;
            None
        } else if matches!(name.text, "Unseen" | "UnseenSource") {
            self.symbol("<")?;
            let inner = self.name()?;
            self.symbol(">")?;
            Some(inner)
        } else {
            None
        };
        Ok(SignatureType {
            name,
            borrow,
            inner,
        })
    }
    fn comparison(&mut self) -> Result<(Token<'a>, i128), Diagnostic> {
        let op = self.expect("comparison", |t| {
            matches!(t.text, ">=" | "<=" | ">" | "<" | "==" | "!=")
        })?;
        let negative = self.take_if("-");
        let num = self
            .expect("whole-number literal", |t| t.kind == "number")?
            .integer()?;
        let bound = if negative {
            num.checked_neg()
                .ok_or_else(|| op.error("refinement literal out of range"))?
        } else {
            num
        };
        Ok((op, bound))
    }

    fn block(&mut self, depth: usize) -> Result<Block<'a>, Diagnostic> {
        let open = self.expect("{", |t| t.text == "{")?;
        if depth >= 64 {
            return Err(open.error("block nesting exceeds 64 levels"));
        }
        let mut statements = Vec::new();
        let exit = loop {
            let mutable = self.take_if("start");
            if mutable || self.take_if("bind") {
                let name = self.name()?;
                let annotation = if self.take_if(":") {
                    Some(self.signature_type(None)?)
                } else {
                    None
                };
                self.contextual(if mutable { "at" } else { "to" })?;
                statements.push(Statement::Bind {
                    name,
                    annotation,
                    value: self.initializer()?,
                    mutable,
                });
            } else if let Some(set) = self
                .tokens
                .next_if(|t| t.text == "set" && t.kind == "keyword")
            {
                let name = self.name()?;
                if self.accesses.is_some()
                    && self
                        .tokens
                        .peek()
                        .is_some_and(|t| matches!(t.text, "[" | "."))
                {
                    self.array_access(name, 0)?;
                }
                let mut fields = vec![];
                while self.structural && self.take_if(".") {
                    fields.push(self.name()?);
                }
                self.contextual("to")?;
                if !fields.is_empty() {
                    statements.push(Statement::FieldSet(name, fields, self.expression(0, 0)?));
                    continue;
                }
                if let Some(s) = &mut self.accesses {
                    let start = self
                        .tokens
                        .peek()
                        .copied()
                        .ok_or_else(|| name.error("missing replacement"))?;
                    s.assignments.insert(name.offset, (set, start));
                }
                statements.push(Statement::Set {
                    name,
                    value: self.initializer()?,
                });
            } else if let Some(disk) = self.tokens.next_if(|t| t.text == "Disk") {
                self.symbol(".")?;
                self.contextual("close")?;
                self.symbol("(")?;
                let handle = self.name()?;
                self.symbol(")")?;
                statements.push(Statement::Close(disk, handle));
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "while")
            {
                let condition = self.expression(0, 0)?;
                let enclosing = self.enclosing_loop.replace(site);
                let body = self.block(depth + 1);
                self.enclosing_loop = enclosing;
                let mut body = body?;
                // A tail continue is exactly the ordinary latch. A body with
                // an unconditional exit has no backedge and uses the existing
                // conditional join and ownership obligations.
                if let Exit::Continue { site: end, header } = body.exit {
                    if header == site {
                        body.exit = Exit::Fallthrough(end);
                    }
                }
                if matches!(
                    body.exit,
                    Exit::Break { .. } | Exit::Return(_) | Exit::ReturnUnit(_)
                ) {
                    if body.statements.iter().any(|stmt|
                        matches!(stmt, Statement::Branch { branch, .. } if branch.transfers_to(site,true))) {
                        return Err(site.error("cannot eliminate a loop with earlier transfers"));
                    }
                    if let Exit::Break { site: end, header } = body.exit {
                        if header != site {
                            return Err(end.error("incorrect loop target"));
                        }
                        body.exit = Exit::Fallthrough(end);
                    }
                    statements.push(Statement::Branch {
                        site,
                        branch: Box::new(Exit::When {
                            condition,
                            yes: Box::new(body),
                            no: Box::new(Block {
                                statements: Vec::new(),
                                exit: Exit::Fallthrough(site),
                            }),
                        }),
                    });
                    continue;
                }
                if matches!(&condition, Expression::Atom(token) if token.boolean() && token.text == "true")
                    && matches!(body.exit, Exit::Fallthrough(_))
                    && !body.statements.iter().any(|stmt|matches!(stmt,Statement::Branch{branch,..} if branch.transfers_to(site,false)))
                    && self.tokens.peek().is_some_and(|t| t.text == "}")
                {
                    statements.push(Statement::While {
                        site,
                        condition,
                        body: Box::new(body),
                    });
                    break Exit::Unreachable(site);
                }
                statements.push(Statement::While {
                    site,
                    condition,
                    body: Box::new(body),
                });
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && matches!(t.text, "break" | "continue"))
            {
                let header = self.enclosing_loop.ok_or_else(|| {
                    site.error(format!("{} requires an enclosing while", site.text))
                })?;
                break if site.text == "break" {
                    Exit::Break { site, header }
                } else {
                    Exit::Continue { site, header }
                };
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "if")
            {
                let branch = self.branch(depth, site)?;
                let terminal = branch.arms().is_some_and(|arms| {
                    arms.iter()
                        .all(|arm| !matches!(arm.exit, Exit::Fallthrough(_)))
                });
                if terminal && self.tokens.peek().is_some_and(|t| t.text == "}") {
                    break branch;
                }
                statements.push(Statement::Branch {
                    site,
                    branch: Box::new(branch),
                });
            } else if let Some(shadow) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "shadow")
            {
                self.symbol("{")?;
                self.symbol("return")?;
                let expression = self.expression(0, 0)?;
                self.symbol("}")?;
                break Exit::Shadow(shadow, expression);
            } else if let Some(site) = self
                .tokens
                .next_if(|t| t.kind == "keyword" && t.text == "return")
            {
                if self.tokens.peek().is_some_and(|t| t.text == "}") {
                    break Exit::ReturnUnit(site);
                }
                break Exit::Return(self.expression(0, 0)?);
            } else if let Some(&close) = self.tokens.peek().filter(|t| t.text == "}") {
                break Exit::Fallthrough(close);
            } else {
                return self
                    .expect("return, statement or '}'", |_| false)
                    .map(|_| unreachable!());
            }
        };
        self.symbol("}")?;
        Ok(Block { statements, exit })
    }

    fn branch(&mut self, depth: usize, site: Token<'a>) -> Result<Exit<'a>, Diagnostic> {
        if self.take_if("bind") {
            let name = self.name()?;
            self.contextual("to")?;
            let disk = self.contextual("Disk")?;
            self.symbol(".")?;
            self.contextual("open")?;
            self.symbol("(")?;
            let permit = self.name()?;
            self.symbol(")")?;
            let success = Box::new(self.block(depth + 1)?);
            self.symbol("else")?;
            let failure = Box::new(self.block(depth + 1)?);
            Ok(Exit::Open {
                name,
                disk,
                permit,
                success,
                failure,
            })
        } else {
            let condition = self.expression(0, 0)?;
            let yes = Box::new(self.block(depth + 1)?);
            let no = if self.take_if("else") {
                if self.structural && self.take_if("if") {
                    if depth >= 63 {
                        return Err(site.error("conditional nesting exceeds limit"));
                    }
                    Box::new(Block {
                        statements: vec![],
                        exit: self.branch(depth + 1, site)?,
                    })
                } else {
                    Box::new(self.block(depth + 1)?)
                }
            } else {
                Box::new(Block {
                    statements: Vec::new(),
                    exit: Exit::Fallthrough(site),
                })
            };
            if self.accesses.is_some() {
                Ok(Exit::When { condition, yes, no })
            } else {
                conditional(condition, yes, no)
            }
        }
    }

    fn expression(&mut self, minimum: u8, depth: usize) -> Result<Expression<'a>, Diagnostic> {
        Ok(self.sized_expression(minimum, depth)?.0)
    }
    fn sized_expression(
        &mut self,
        minimum: u8,
        depth: usize,
    ) -> Result<(Expression<'a>, usize), Diagnostic> {
        if depth >= 64 {
            return Err(Diagnostic(
                self.tokens.peek().map_or(self.end, |t| t.offset),
                1,
                "expression nesting exceeds 64 levels".into(),
            ));
        }
        let (mut left, mut height) = if self.accesses.is_some()
            && self.tokens.peek().is_some_and(|t| t.text == "[")
        {
            self.array_literal(depth)?
        } else if let Some(kind) = self.borrow_kind() {
            (Expression::Borrow(self.name()?, kind), 1)
        } else if let Some(minus) = self.tokens.next_if(|t| t.kind == "symbol" && t.text == "-") {
            let (inner, child) = self.sized_expression(4, depth + 1)?;
            let height = child + 1;
            if height > 64 {
                return Err(minus.error("expression nesting exceeds 64 levels"));
            }
            (Expression::Negate(minus, Box::new(inner)), height)
        } else if self.take_if("(") {
            let inner = self.sized_expression(0, depth + 1)?;
            self.symbol(")")?;
            inner
        } else {
            let mut t = self.atom()?;
            let atom_height = if self.accesses.is_some()
                && !self.predicate
                && t.kind == "identifier"
                && !self.qualified_calls.contains(&t.offset)
            {
                let h = self.array_access(t, depth)?;
                if h > 1
                    && self
                        .tokens
                        .peek()
                        .is_some_and(|x| matches!(x.text, "(" | "." | "["))
                {
                    return Err(t.error("unsupported array access suffix"));
                }
                h
            } else {
                1
            };
            // Only consume angle brackets in expression position when a
            // complete application is followed by constructor or call syntax.
            if self.templates.is_some()
                && t.kind == "identifier"
                && self.tokens.peek().is_some_and(|x| x.text == "<")
            {
                let mut look = self.tokens.clone();
                let mut level = 0;
                while let Some(x) = look.next() {
                    match x.text {
                        "<" => level += 1,
                        ">" => {
                            level -= 1;
                            if level == 0 {
                                match look.next().map(|n| n.text) {
                                    Some("(") => return Err(t.error("generic function arguments must be inferred from an ordinary call")),
                                    Some("{" | ".") => {
                                        self.type_use(t)?;
                                        if let Some(b) = self.tokens.peek().filter(|b| b.text == "{") {
                                            self.constructors.insert(b.offset);
                                        }
                                    }
                                    _ => {}
                                }
                                break;
                            }
                        }
                        "," => {}
                        _ if x.kind == "identifier"
                            || (self.accesses.is_some() && x.kind == "number") => {}
                        _ => break,
                    }
                }
            }
            let qualified = !self.structural || self.qualified_calls.contains(&t.offset);
            let module = if qualified && t.kind == "identifier" && self.take_if(".") {
                let module = t;
                t = self.name()?;
                self.symbol("(")?;
                Some(module)
            } else {
                None
            };
            if module.is_some() || (t.kind == "identifier" && self.take_if("(")) {
                let mut args = Vec::new();
                let mut height = 1;
                if !self.take_if(")") {
                    loop {
                        let (arg, child) = self.sized_expression(0, depth + 1)?;
                        height = height.max(child + 1);
                        if height > 64 {
                            return Err(t.error("expression nesting exceeds 64 levels"));
                        }
                        args.push(arg);
                        if !self.take_if(",") {
                            break;
                        }
                    }
                    self.symbol(")")?;
                }
                if module.is_some_and(|m| m.text == "UnseenSource") {
                    if t.text != "read" {
                        return Err(t.error("unknown UnseenSource operation"));
                    }
                    let [arg]: [Expression; 1] = args
                        .try_into()
                        .map_err(|_| t.error("UnseenSource.read requires one owned source"))?;
                    (Expression::Acquire(t, Box::new(arg)), height)
                } else {
                    if let (None, Some(owner), Some(s)) = (module, self.owner, &mut self.templates)
                    {
                        s.local_calls.push((owner, t));
                    }
                    (Expression::Call(module, t, args), height)
                }
            } else {
                (Expression::Atom(t), atom_height)
            }
        };

        while self.structural {
            if self.take_if(".") {
                left = Expression::Field(Box::new(left), self.name()?);
            } else if self
                .tokens
                .peek()
                .is_some_and(|t| self.constructors.contains(&t.offset))
            {
                self.symbol("{")?;
                let mut fields = vec![];
                while !self.take_if("}") {
                    let name = self.name()?;
                    self.symbol(":")?;
                    let (value, h) = self.sized_expression(0, depth + 1)?;
                    height = height.max(h);
                    fields.push((name, value));
                }
                left = Expression::Construct(Box::new(left), fields);
            } else {
                break;
            }
            height += 1;
            if height > 64 {
                return Err(Diagnostic(
                    self.end,
                    1,
                    "composite expression too deep".into(),
                ));
            }
        }
        while let Some(&op) = self.tokens.peek() {
            let precedence = match op.text {
                "&&" if self.structural => 0,
                _ if op.comparison() => 1,
                "+" | "-" => 2,
                "*" | "/" | "%" => 3,
                _ => break,
            };
            if precedence < minimum {
                break;
            }
            self.tokens.next();
            let (right, child) = self.sized_expression(precedence + 1, depth + 1)?;
            height = height.max(child) + 1;
            if height > 64 {
                return Err(op.error("expression nesting exceeds 64 levels"));
            }

            left = Expression::Binary(op, Box::new(left), Box::new(right));
        }
        Ok((left, height))
    }
    fn borrow_kind(&mut self) -> Option<BorrowKind> {
        if self.take_if("show") {
            Some(BorrowKind::Shared)
        } else if self.take_if("lend") {
            Some(BorrowKind::Exclusive)
        } else {
            None
        }
    }

    fn atom(&mut self) -> Result<Token<'a>, Diagnostic> {
        let predicate = self.predicate;
        let token = self.expect("integer or identifier", |t| {
            matches!(t.kind, "number" | "identifier")
                || t.boolean()
                || (predicate && t.kind == "keyword" && t.text == "itself")
        })?;
        if token.kind == "number" {
            token.integer()?;
        }
        Ok(token)
    }

    fn list(
        &mut self,
        end: &str,
        item: fn(&mut Self) -> Result<Token<'a>, Diagnostic>,
    ) -> Result<Vec<Token<'a>>, Diagnostic> {
        let mut items = Vec::new();
        if !self.take_if(end) {
            loop {
                items.push(item(self)?);
                if !self.take_if(",") {
                    break;
                }
            }
            self.symbol(end)?;
        }
        Ok(items)
    }
}

pub(crate) fn has_templates(tokens: &[Token]) -> bool {
    tokens.windows(3).any(|w| {
        w[0].kind == "keyword"
            && matches!(w[0].text, "bundle" | "either" | "function")
            && w[2].text == "<"
    })
}

pub fn parse(tokens: Vec<Token<'_>>, end: usize) -> Result<Program<'_>, Diagnostic> {
    parse_module(tokens, end, false).map(|(p, _)| p)
}

pub(crate) fn parse_module(
    tokens: Vec<Token<'_>>,
    end: usize,
    generic: bool,
) -> Result<(Program<'_>, Templates<'_>), Diagnostic> {
    // An empty initializer has no first field to distinguish it from
    // an empty statement block. Only a declared bundle name can start it.
    let empty: std::collections::HashSet<_> = tokens
        .windows(4)
        .filter(|w| {
            w[0].kind == "keyword" && w[0].text == "bundle" && w[2].text == "{" && w[3].text == "}"
        })
        .map(|w| w[1].text)
        .collect();
    let mut p = Parser {
        accesses: None,
        templates: generic.then(Templates::default),
        owner: None,
        qualified_calls: tokens
            .windows(4)
            .filter(|w| w[1].text == "." && w[3].text == "(")
            .map(|w| w[0].offset)
            .collect(),
        constructors: tokens
            .windows(3)
            .filter(|w| w[0].text == "{" && w[1].kind == "identifier" && w[2].text == ":")
            .map(|w| w[0].offset)
            .chain(
                tokens
                    .windows(3)
                    .filter(|w| empty.contains(w[0].text) && w[1].text == "{" && w[2].text == "}")
                    .map(|w| w[1].offset),
            )
            .collect(),
        structural: tokens
            .iter()
            .any(|t| t.kind == "keyword" && matches!(t.text, "bundle" | "either")),
        predicate: false,
        tokens: tokens.iter().copied().peekable(),
        end,
        enclosing_loop: None,
    };
    let mut program = Program::default();
    while let Some(t) = p.tokens.next() {
        match (t.kind, t.text) {
            ("keyword", "bundle" | "either") => {
                program.composites.push(p.composite(t.text == "either")?)
            }
            ("keyword", "linear") => {
                p.symbol("resource")?;
                program.resources.push(p.name()?);
            }
            ("keyword", "import") => program.imports.push(p.name()?),
            ("keyword", "function") => program.functions.push(p.function(false)?),
            ("keyword", "export") => {
                p.symbol("function")?;
                program.functions.push(p.function(true)?);
            }
            ("keyword", "type") => program.types.push(p.refinement()?),
            _ => {
                return Err(t.error(format!(
                    "expected a declaration or import, found '{}'",
                    t.text
                )))
            }
        }
    }
    Ok((program, p.templates.unwrap_or_default()))
}

pub(crate) fn conditional<'a>(
    condition: Expression<'a>,
    yes: Box<Block<'a>>,
    no: Box<Block<'a>>,
) -> Result<Exit<'a>, Diagnostic> {
    if let Expression::Binary(op, lhs, rhs) = &condition {
        if let Expression::Atom(name) = &**lhs {
            if op.comparison() && name.kind == "identifier" {
                let bound = match &**rhs {
                    Expression::Atom(b) if b.kind == "number" => Some(b.integer()?),
                    Expression::Negate(_, inner) => match &**inner {
                        Expression::Atom(b) if b.kind == "number" => Some(
                            b.integer()?
                                .checked_neg()
                                .ok_or_else(|| b.error("guard literal out of range"))?,
                        ),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(bound) = bound {
                    return Ok(Exit::If {
                        name: *name,
                        op: *op,
                        bound,
                        yes,
                        no,
                    });
                }
            }
        }
    }
    Ok(Exit::When { condition, yes, no })
}
