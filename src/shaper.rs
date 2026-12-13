mod functions;
pub(crate) mod image;
mod machine;
use crate::check::native::{
    Arithmetic, Block, Comparison, Exit, Expr, IntRep, NumFamily, Program, Scalar,
};
pub(crate) use functions::{EncodeError, FunctionLayout, Functions, MAX_CODE_SIZE};

/// Load a verified 64-bit public result into RAX.
/// Uses 5-byte `MOV EAX, imm32` for `0..=u32::MAX` (zero-extends to RAX),
/// or 10-byte `MOVABS RAX, imm64` for negative or >32-bit values.
pub fn load_public_result(value: i128, rep: IntRep) -> Vec<u8> {
    if value >= 0 && value <= i128::from(u32::MAX) {
        let mut out = vec![0xb8];
        out.extend_from_slice(&(value as u32).to_le_bytes());
        out
    } else {
        let bits: u64 = if rep.signed() {
            (value as i64) as u64
        } else {
            value as u64
        };
        let mut out = vec![0x48, 0xb8];
        out.extend_from_slice(&bits.to_le_bytes());
        out
    }
}

fn rust_type(s: Scalar) -> &'static str {
    match s {
        Scalar::Num(NumFamily::Natural) | Scalar::Num(NumFamily::Integer) => "i128",
        Scalar::Bool => "bool",
        Scalar::Unit => "()",
    }
}

pub fn lower(program: &Program) -> Result<String, String> {
    if program.has_continuations() || program.uses_unit() {
        return Err("native conditional continuations and unit require an x86-64 target".into());
    }
    let mut out = String::from("#![forbid(unsafe_code)]\n#![allow(dead_code, unused_variables)]\n");
    for f in program.functions() {
        let params = f
            .parameters
            .iter()
            .map(|(id, ty)| format!("v{id}: {}", rust_type(ty.scalar())))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(
            "fn f{}({params}) -> {} {{\n",
            f.id,
            rust_type(f.result.scalar())
        ));
        emit_block(&mut out, &f.body);
        out.push_str("}\n");
    }
    out.push_str(&format!(
        "fn main() {{ println!(\"{{}}\", f{}()); }}\n",
        program.entry()
    ));
    Ok(out)
}

fn emit_block(out: &mut String, block: &Block) {
    for (id, value) in &block.bindings {
        out.push_str(&format!("let v{id} = {};\n", expression(value)));
    }
    match &block.exit {
        Exit::Cycle { .. }
        | Exit::Loop { .. }
        | Exit::Repeat
        | Exit::Transfer { .. }
        | Exit::Resume
        | Exit::Join { .. } => {
            unreachable!("checked bootstrap subset")
        }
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
            out.push_str(&format!("if v{local} {op} {bound}i128 {{\n"));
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
        Expr::Unit => "()".into(),
        Expr::Constant(n) => format!("{n}i128"),
        Expr::Bool(value) => value.to_string(),
        Expr::Negate(inner) => format!(
            "({}).checked_neg().expect(\"verified Mairon negation\")",
            expression(inner)
        ),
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
        Expr::Call(id, _, args) => format!(
            "f{id}({})",
            args.iter().map(expression).collect::<Vec<_>>().join(", ")
        ),
        Expr::Binary(op, a, b) => {
            let method = match op {
                Arithmetic::Add => "checked_add",
                Arithmetic::Subtract => "checked_sub",
                Arithmetic::Multiply => "checked_mul",
                Arithmetic::Divide => "checked_div_euclid",
                Arithmetic::Remainder => "checked_rem_euclid",
            };
            format!(
                "({}).{method}({}).expect(\"verified Mairon arithmetic\")",
                expression(a),
                expression(b)
            )
        }
    }
}
