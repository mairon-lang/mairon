pub(crate) mod image;
mod machine;
use crate::check::native::{Arithmetic, Block, Comparison, Exit, Expr, Program, Scalar};

/// x86-64 B8 id. Writing EAX also clears the upper half of RAX.
pub fn load_public_result(value: u16) -> [u8; 5] {
    let [lo, hi] = value.to_le_bytes();
    [0xb8, lo, hi, 0, 0]
}

pub fn constant_expression(expr: &Expr, proof: &mut Vec<u8>) -> Result<Option<u16>, String> {
    match expr {
        Expr::Constant(v) => {
            proof.push(0);
            proof.extend_from_slice(&v.to_le_bytes());
            Ok(Some(*v))
        }
        Expr::Binary(op, l, r) => {
            let Some(a) = constant_expression(l, proof)? else {
                return Ok(None);
            };
            let Some(b) = constant_expression(r, proof)? else {
                return Ok(None);
            };
            let (code, value) = match op {
                Arithmetic::Add => (1, a.checked_add(b)),
                Arithmetic::Subtract => (2, a.checked_sub(b)),
                Arithmetic::Multiply => (3, a.checked_mul(b)),
                Arithmetic::Divide => (4, a.checked_div(b)),
                Arithmetic::Remainder => (5, a.checked_rem(b)),
            };
            proof.push(code);
            Ok(Some(value.ok_or("undefined native constant expression")?))
        }
        _ => Ok(None),
    }
}

fn rust_type(s: Scalar) -> &'static str {
    match s {
        Scalar::Word => "u16",
        Scalar::Bool => "bool",
    }
}

pub fn lower(program: &Program) -> String {
    let mut out = String::from("#![forbid(unsafe_code)]\n#![allow(dead_code, unused_variables)]\n");
    for f in program.functions() {
        let params = f
            .parameters
            .iter()
            .map(|(id, ty)| format!("v{id}: {}", rust_type(*ty)))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "fn f{}({params}) -> {} {{\n",
            f.id,
            rust_type(f.result)
        ));
        emit_block(&mut out, &f.body);
        out.push_str("}\n");
    }
    out.push_str(&format!(
        "fn main() {{ println!(\"{{}}\", f{}()); }}\n",
        program.entry()
    ));
    out
}

fn emit_block(out: &mut String, block: &Block) {
    for (id, value) in &block.bindings {
        out.push_str(&format!("let v{id} = {};\n", expression(value)));
    }
    match &block.exit {
        Exit::Return(value) => out.push_str(&expression(value)),
        Exit::When { condition, yes, no } => {
            out.push_str(&format!("if {} {{\n", expression(condition)));
            emit_block(out, yes);
            out.push_str("} else {\n");
            emit_block(out, no);
            out.push('}');
        }
        Exit::If {
            local,
            comparison,
            bound,
            yes,
            no,
        } => {
            let op = match comparison {
                Comparison::Equal => "==",
                Comparison::Unequal => "!=",
                Comparison::Less => "<",
                Comparison::LessEqual => "<=",
                Comparison::Greater => ">",
                Comparison::GreaterEqual => ">=",
            };
            out.push_str(&format!("if u64::from(v{local}) {op} {bound}u64 {{\n"));
            emit_block(out, yes);
            out.push_str("} else {\n");
            emit_block(out, no);
            out.push('}');
        }
    }
    out.push('\n');
}

fn expression(expr: &Expr) -> String {
    match expr {
        Expr::Constant(n) => format!("{n}u16"),
        Expr::Bool(value) => value.to_string(),
        Expr::Compare(op, a, b) => {
            let op = match op {
                Comparison::Equal => "==",
                Comparison::Unequal => "!=",
                Comparison::Less => "<",
                Comparison::LessEqual => "<=",
                Comparison::Greater => ">",
                Comparison::GreaterEqual => ">=",
            };
            format!("({} {op} {})", expression(a), expression(b))
        }
        Expr::Local(id) => format!("v{id}"),
        Expr::Call(id, args) => format!(
            "f{id}({})",
            args.iter().map(expression).collect::<Vec<_>>().join(", ")
        ),
        Expr::Binary(op, a, b) => {
            let method = match op {
                Arithmetic::Add => "checked_add",
                Arithmetic::Subtract => "checked_sub",
                Arithmetic::Multiply => "checked_mul",
                Arithmetic::Divide => "checked_div",
                Arithmetic::Remainder => "checked_rem",
            };
            format!(
                "({}).{method}({}).expect(\"verified Mairon arithmetic\")",
                expression(a),
                expression(b)
            )
        }
    }
}
