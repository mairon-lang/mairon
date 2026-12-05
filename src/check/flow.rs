use super::*;

// Conservative return provenance. Confidentiality is enforced separately by
// the typed checker. A refinement proof never clears an origin.
#[derive(Clone, Copy, Default)]
pub(super) struct Origins {
    pub arguments: bool,
    pub external: bool,
    pub assumption: bool,
}

impl Origins {
    fn join(self, other: Self) -> Self {
        Self {
            arguments: self.arguments || other.arguments,
            external: self.external || other.external,
            assumption: self.assumption || other.assumption,
        }
    }
}

pub(super) fn summaries(typed: &typed::TypedProject<'_>) -> HashMap<usize, Origins> {
    let mut order: Vec<_> = typed.functions.iter().collect();
    order.sort_unstable_by_key(|f| std::cmp::Reverse(typed.bounds[&f.syntax.name.offset].0));
    let mut state = Analysis {
        symbols: &typed.symbols,
        locals: HashMap::new(),
        results: HashMap::new(),
    };
    for f in order {
        state.locals.clear();
        for (name, _) in &f.syntax.parameters {
            state.locals.insert(
                name.offset,
                Origins {
                    arguments: true,
                    ..Origins::default()
                },
            );
        }
        let result = state.block(&f.syntax.body);
        state.results.insert(f.syntax.name.offset, result);
    }
    state.results
}

struct Analysis<'a> {
    symbols: &'a HashMap<usize, usize>,
    locals: HashMap<usize, Origins>,
    results: HashMap<usize, Origins>,
}

impl Analysis<'_> {
    fn local(&self, t: Token<'_>) -> Origins {
        self.locals[&self.symbols[&t.offset]]
    }

    fn expr(&self, expr: &Expression<'_>) -> Origins {
        match expr {
            Expression::Atom(t) if t.kind == "number" || t.boolean() => Origins::default(),
            Expression::Atom(t) | Expression::Borrow(t, _) => self.local(*t),
            Expression::Acquire(_, arg) => Origins {
                external: true,
                ..self.expr(arg)
            },
            Expression::Binary(_, a, b) => self.expr(a).join(self.expr(b)),
            Expression::Call(None, t, args) if t.text == "Unseen" => self.expr(&args[0]),
            Expression::Call(_, t, args) => {
                let mut flow = self.results[&self.symbols[&t.offset]];
                if flow.arguments {
                    flow.arguments = false;
                    for arg in args {
                        flow = flow.join(self.expr(arg));
                    }
                }
                flow
            }
        }
    }

    fn block(&mut self, block: &Block<'_>) -> Origins {
        for stmt in &block.statements {
            match stmt {
                Statement::Bind { name, value, .. } => {
                    let flow = self.expr(value);
                    self.locals.insert(name.offset, flow);
                }
                Statement::Close(..) => (),
            }
        }
        match &block.exit {
            Exit::Return(value) => self.expr(value),
            Exit::Shadow(_, value) => Origins {
                assumption: true,
                ..self.expr(value)
            },
            Exit::When { condition, yes, no } => self
                .expr(condition)
                .join(self.block(yes))
                .join(self.block(no)),
            Exit::If { name, yes, no, .. } => {
                self.local(*name).join(self.block(yes)).join(self.block(no))
            }
            Exit::Open {
                name,
                permit,
                success,
                failure,
                ..
            } => {
                let flow = Origins {
                    external: true,
                    ..self.local(*permit)
                };
                self.locals.insert(name.offset, flow);
                flow.join(self.block(success)).join(self.block(failure))
            }
        }
    }
}
