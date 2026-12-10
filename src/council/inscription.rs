// Fixed-size, little-endian v1 envelope. The final SHA-256 covers every
// preceding byte, including the version, claim, public literal and padding.
// The literal-identity rule has no premises. Its conclusion is checked by
// decoding the named leaf in the bound PE/ELF image, independently of Shaper.
use sha2::{Digest, Sha256};
use std::io::{Read, Write};

const MAGIC: &[u8; 8] = b"MAIINSCR";
const HEADER: usize = 24;
const FOOTER: usize = HEADER + 32;
const MAX_SIZE: usize = 1 << 20;
const PAGE: usize = 4096;

pub fn read(reader: impl Read) -> Result<Vec<u8>, String> {
    let mut image = Vec::new();
    reader
        .take(MAX_SIZE as u64 + 1)
        .read_to_end(&mut image)
        .map_err(|e| e.to_string())?;
    if image.len() > MAX_SIZE {
        return Err("inscribed image exceeds validation limit".into());
    }
    Ok(image)
}

pub fn append(
    file: &mut std::fs::File,
    word: &super::CheckedWord,
    proof: &[u8],
    rule: Rule,
) -> Result<(), String> {
    let image = read(&mut *file)?;
    let base = image.len().next_multiple_of(PAGE);
    if base + FOOTER + proof.len() > MAX_SIZE {
        return Err("inscribed image exceeds validation limit".into());
    }
    rule.check_image(&image, cfg!(windows), word.value(), proof)?;
    let mut header = [0; HEADER];
    header[..8].copy_from_slice(MAGIC);
    header[8..14].copy_from_slice(&[1, 1, 1, 1, if cfg!(windows) { 1 } else { 2 }, 2]);
    if rule == Rule::PublicProgram {
        header[8] = 6;
    } else if rule == Rule::Machine {
        header[8] = 7;
    }
    header[11] = rule as u8;
    header[14..16].copy_from_slice(&word.value().to_le_bytes());
    header[16..].copy_from_slice(&(image.len() as u64).to_le_bytes());
    let padding = &[0; PAGE][..base - image.len()];
    let mut hash = Sha256::new();
    hash.update(&image);
    hash.update(padding);
    hash.update(proof);
    hash.update(header);
    file.write_all(padding)
        .and_then(|_| file.write_all(proof))
        .and_then(|_| file.write_all(&header))
        .and_then(|_| file.write_all(&hash.finalize()))
        .map_err(|e| e.to_string())
}

pub(crate) fn encode_machine_proof(
    source_digest: &[u8; 32],
    semantic_digest: &[u8; 32],
    layouts: &[crate::shaper::FunctionLayout],
    semantic_subject: &[u8],
) -> Result<Vec<u8>, String> {
    let layout_json = serde_json::to_vec(layouts).map_err(|e| e.to_string())?;
    let layout_len = u32::try_from(layout_json.len())
        .map_err(|_| "native function layout exceeds size budget")?;
    let mut proof = Vec::with_capacity(68 + layout_json.len() + semantic_subject.len());
    proof.extend_from_slice(source_digest);
    proof.extend_from_slice(semantic_digest);
    proof.extend_from_slice(&layout_len.to_le_bytes());
    proof.extend_from_slice(&layout_json);
    proof.extend_from_slice(semantic_subject);
    Ok(proof)
}

pub(crate) struct MachineProof<'a> {
    pub(crate) source_digest: &'a [u8],
    pub(crate) semantic_digest: &'a [u8],
    pub(crate) layouts: Vec<crate::shaper::FunctionLayout>,
    pub(crate) semantic_subject: &'a [u8],
}

pub(crate) fn parse_machine_proof(proof: &[u8]) -> Result<MachineProof<'_>, String> {
    if proof.len() < 68 {
        return Err("truncated machine Inscription proof".into());
    }
    let source_digest = &proof[0..32];
    let semantic_digest = &proof[32..64];
    let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    if layout_len == 0 || layout_len > 65_536 || 68 + layout_len > proof.len() {
        return Err("invalid native function layout extent".into());
    }
    let layout_bytes = &proof[68..68 + layout_len];
    let layouts: Vec<crate::shaper::FunctionLayout> =
        serde_json::from_slice(layout_bytes).map_err(|_| "malformed native function layout")?;
    if serde_json::to_vec(&layouts).map_err(|e| e.to_string())? != layout_bytes {
        return Err("noncanonical native function layout".into());
    }
    let semantic_subject = &proof[68 + layout_len..];
    Ok(MachineProof {
        source_digest,
        semantic_digest,
        layouts,
        semantic_subject,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Rule {
    Literal = 1,
    Arithmetic = 2,
    PublicProgram = 3,
    NativeAdd = 5,
    Machine = 6,
}
impl Rule {
    fn check_image(
        self,
        image: &[u8],
        windows: bool,
        value: u16,
        proof: &[u8],
    ) -> Result<(), String> {
        if self == Self::Machine {
            let parsed = parse_machine_proof(proof)?;
            let verified = super::public::replay_program(parsed.semantic_subject)?;
            if verified.result() != value || verified.semantic_digest() != parsed.semantic_digest {
                return Err("machine Inscription semantic binding mismatch".into());
            }
            let (leaf, field) = if windows { (1024, 0x1b8) } else { (8192, 208) };
            let raw = image
                .get(field..field + 4)
                .ok_or("truncated machine layout")?;
            let size = u32::from_le_bytes(raw.try_into().unwrap()) as usize;
            let expected_len = if windows {
                0x400 + size.next_multiple_of(512) + 0x200
            } else {
                leaf + size
            };
            if !(6..=crate::shaper::MAX_CODE_SIZE).contains(&size) || image.len() != expected_len {
                return Err("invalid machine leaf extent".into());
            }
            super::machine::verify_module(
                &image[leaf..leaf + size],
                windows,
                &verified,
                &parsed.layouts,
            )?;
            return Self::check_extended_layout(image, windows, leaf, size, value);
        }
        if self != Self::NativeAdd {
            return super::literal::check(image, windows, value);
        }
        let [0, lo, hi, tail @ ..] = proof else {
            return Err("invalid addition prefix".into());
        };
        if tail.is_empty() || tail.len() > 404 || !tail.len().is_multiple_of(4) {
            return Err("invalid addition chain length".into());
        }
        let size = 6 + 5 * (tail.len() / 4);
        let leaf = if windows { 1024 } else { 8192 };
        if image.len() != (if windows { 2048 } else { leaf + size })
            || image[leaf..leaf + 5] != [0xb8, *lo, *hi, 0, 0]
            || image[leaf + size - 1] != 0xc3
        {
            return Err("invalid addition entry or return".into());
        }
        let mut result = u16::from_le_bytes([*lo, *hi]);
        for (step, code) in tail
            .chunks(4)
            .zip(image[leaf + 5..leaf + size - 1].chunks(5))
        {
            let &[0, a, b, 1] = step else {
                return Err("invalid addition step".into());
            };
            if code != [5, a, b, 0, 0] {
                return Err("addition instruction disagrees with evidence".into());
            }
            result = result
                .checked_add(u16::from_le_bytes([a, b]))
                .ok_or("addition overflows u16")?;
        }
        if result != value {
            return Err("invalid addition result".into());
        }
        Self::check_extended_layout(image, windows, leaf, size, value)
    }
    fn check_extended_layout(
        image: &[u8],
        windows: bool,
        leaf: usize,
        size: usize,
        value: u16,
    ) -> Result<(), String> {
        // Check the extended mapping before reducing it to the independently
        // recognized literal layout. All other loader and startup bytes survive.
        let mut layout = image.to_vec();
        if windows {
            let raw_size = size.next_multiple_of(512);
            let extra = raw_size - 512;
            if layout[0x1b8..0x1bc] != (size as u32).to_le_bytes() {
                return Err("invalid machine leaf extent".into());
            }
            if layout[0x1c0..0x1c4] != (raw_size as u32).to_le_bytes() {
                return Err("invalid PE raw code size".into());
            }
            if layout[0x9c..0xa0] != ((0x200 + raw_size) as u32).to_le_bytes() {
                return Err("invalid PE SizeOfCode".into());
            }
            if layout[0x1ec..0x1f0] != ((0x600 + extra) as u32).to_le_bytes() {
                return Err("invalid PE .rdata file offset".into());
            }
            if layout[leaf + size..leaf + raw_size].iter().any(|&b| b != 0) {
                return Err("nonzero padding in PE code section".into());
            }
            if extra > 0 {
                let rdata = layout[0x600 + extra..0x800 + extra].to_vec();
                layout.truncate(0x800);
                layout[0x600..0x800].copy_from_slice(&rdata);
                layout[0x9c..0xa0].copy_from_slice(&0x400u32.to_le_bytes());
                layout[0x1c0..0x1c4].copy_from_slice(&512u32.to_le_bytes());
                layout[0x1ec..0x1f0].copy_from_slice(&0x600u32.to_le_bytes());
            }
            layout[0x1b8..0x1bc].copy_from_slice(&6u32.to_le_bytes());
            layout[leaf + 6..leaf + 512].fill(0);
        } else {
            for &offset in &[208usize, 216, 672] {
                let field = &mut layout[offset..offset + 8];
                if field != (size as u64).to_le_bytes() {
                    return Err("invalid addition leaf extent".into());
                }
                field.copy_from_slice(&6u64.to_le_bytes());
            }
            layout.truncate(leaf + 6);
        }
        let [lo, hi] = value.to_le_bytes();
        layout[leaf..leaf + 6].copy_from_slice(&[0xb8, lo, hi, 0, 0, 0xc3]);
        super::literal::check(&layout, windows, value)
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Machine => "closed-public-machine",
            Self::NativeAdd => "public-native-add",
            Self::Literal => "public-literal-entry",
            Self::Arithmetic => "closed-expression-entry",
            Self::PublicProgram => "closed-public-program",
        }
    }
}

pub struct Claim<'a> {
    pub rule: Rule,
    pub proof: &'a [u8],
    pub value: u16,
    pub windows: bool,
}

pub fn replay(bytes: &[u8]) -> Result<Claim<'_>, String> {
    if bytes.len() > MAX_SIZE {
        return Err("inscribed image exceeds validation limit".into());
    }
    let base = bytes
        .len()
        .checked_sub(FOOTER)
        .ok_or("missing Inscription")?;
    let footer = &bytes[base..];
    let version = match footer[11] {
        3 => 6,
        6 => 7,
        _ => 1,
    };
    if &footer[..8] != MAGIC || footer[8..11] != [version, 1, 1] || footer[13] != 2 {
        return Err("missing or unsupported public-entry Inscription".into());
    }
    let windows = match footer[12] {
        1 => true,
        2 => false,
        _ => return Err("unsupported Inscription target".into()),
    };
    let value = u16::from_le_bytes(footer[14..16].try_into().unwrap());
    let len = usize::try_from(u64::from_le_bytes(footer[16..24].try_into().unwrap()))
        .map_err(|_| "invalid Inscription image size")?;
    if len > base {
        return Err("invalid Inscription image size".into());
    }
    let aligned = len.next_multiple_of(PAGE);
    if aligned > base || bytes[len..aligned].iter().any(|b| *b != 0) {
        return Err("invalid Inscription layout".into());
    }
    let proof = &bytes[aligned..base];
    let rule = match footer[11] {
        1 if proof.is_empty() => Rule::Literal,
        2 if !proof.is_empty() && replay_expression(proof)? == value => Rule::Arithmetic,
        6 => {
            let parsed = parse_machine_proof(proof)?;
            let verified = super::public::replay_program(parsed.semantic_subject)?;
            if verified.result() != value || verified.semantic_digest() != parsed.semantic_digest {
                return Err("public derivation disagrees with Inscription".into());
            }
            Rule::Machine
        }
        5 if replay_expression(proof)? == value => Rule::NativeAdd,
        3 if super::public::replay(proof.get(32..).ok_or("missing source binding")?)? == value => {
            Rule::PublicProgram
        }
        _ => return Err("public derivation disagrees with Inscription".into()),
    };
    if bytes[..len].windows(MAGIC.len()).any(|w| w == MAGIC) {
        return Err("ambiguous Inscription".into());
    }
    if Sha256::digest(&bytes[..base + HEADER])[..] != footer[HEADER..] {
        return Err("Inscription digest mismatch".into());
    }
    rule.check_image(&bytes[..len], windows, value, proof)?;
    Ok(Claim {
        rule,
        value,
        windows,
        proof,
    })
}

type SourceModules<'a> = (
    &'a [crate::parser::Program<'a>],
    &'a [std::collections::HashMap<String, usize>],
    [u8; 32],
);

pub fn verify(
    path: &std::path::Path,
    source: Option<SourceModules<'_>>,
) -> Result<serde_json::Value, String> {
    let file = crate::staging::locked_file(path, false).map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("verification requires a regular executable file".into());
    }
    let bytes = read(file)?;
    if bytes.len() >= FOOTER && bytes[bytes.len() - FOOTER + 11] == 4 {
        let (claim, steps) = super::credential::replay_read_discard(&bytes)?;
        let mut record = serde_json::json!({
            "outcome": "hosted-read-discard-verified",
            "target": if claim.windows() { "windows-x64" } else { "linux-x86-64" },
            "protected_steps": steps.len(),
            "requires_host": true,
            "effect_scope": "single-protected-read-and-erase",
            "result_on_success": claim.result(),
            "confidentiality": {
                "model": "hosted-architectural-erasure-v2",
                "storage": "single-host-protected-page",
                "payload_registers": [],
                "authorized_disclosures": [],
                "secret_operand_timing_qualified": false
            },
            "artifact_sha256": format!("{:x}", Sha256::digest(&bytes))
        });
        if let Some((programs, _, digest)) = source {
            if claim.source_digest() != digest {
                return Err("hosted source snapshot differs from the artifact binding".into());
            }
            super::source::check_hosted(programs, claim.result(), steps)?;
            record["source_correspondence"] = "hosted-read-discard-source-v1".into();
        }
        return Ok(record);
    }
    let claim = replay(&bytes)?;
    let mut record = serde_json::json!({"outcome":format!("{}-verified",claim.rule.name()),"target":if claim.windows {"windows-x64"} else {"linux-x86-64"},"result":claim.value,"artifact_sha256":format!("{:x}",Sha256::digest(&bytes))});
    record["effect_scope"] = "closed-public-computation".into();
    if claim.rule == Rule::Machine {
        let parsed = parse_machine_proof(claim.proof)?;
        let semantic_hex: String = parsed
            .semantic_digest
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        record["abi"] = if claim.windows {
            "microsoft-x64"
        } else {
            "system-v-amd64"
        }
        .into();
        record["semantic_sha256"] = semantic_hex.into();
        record["native_functions"] = parsed.layouts.len().into();
        record["function_correspondence"] = "universal-symbolic-v1".into();
        record["verification_coverage"] = serde_json::json!({
            "semantic_contracts": "independent-replay",
            "machine_correspondence": "universal-symbolic-per-function",
            "closed_entry_result": "independent-replay",
            "source_correspondence": false
        });
        record["trusted_assumptions"] = serde_json::json!([
            "council-implementation",
            "host-os-loader",
            "x86-64-processor",
            "sha256"
        ]);
    }
    if let Some((programs, imports, digest)) = source {
        if claim.rule == Rule::Machine {
            let parsed = parse_machine_proof(claim.proof)?;
            if parsed.source_digest != digest {
                return Err(
                    "source snapshot differs from the recorded refinement and program inputs"
                        .into(),
                );
            }
            record["interval_evidence"] =
                super::source::check(programs, imports, parsed.semantic_subject)?;
            record["source_correspondence"] = "resolved-public-project-v2".into();
            record["verification_coverage"]["source_correspondence"] = true.into();
            return Ok(record);
        }
        if claim.rule == Rule::PublicProgram {
            let (binding, semantic) = claim.proof.split_at(32);
            if binding != digest {
                return Err(
                    "source snapshot differs from the recorded refinement and program inputs"
                        .into(),
                );
            }
            record["interval_evidence"] = super::source::check(programs, imports, semantic)?;
            record["source_correspondence"] = "resolved-public-project-v2".into();
            return Ok(record);
        }
        let [program] = programs else {
            return Err("expression replay requires one source module".into());
        };
        match_source(program, &claim)?;
        record["source_correspondence"] = "closed-u16-expression-v1".into();
    }
    Ok(record)
}

fn match_source(program: &crate::parser::Program, claim: &Claim) -> Result<(), String> {
    use crate::parser::{Exit, Expression};
    let [main] = program.functions.as_slice() else {
        return Err("source replay requires one main function".into());
    };
    if !program.imports.is_empty()
        || !program.types.is_empty()
        || !program.resources.is_empty()
        || main.name.text != "main"
        || main.public
        || !main.parameters.is_empty()
        || main.result.name.text != "u16"
        || main.result.borrow.is_some()
        || main.result.inner.is_some()
        || !main.effects.is_empty()
        || !main.body.statements.is_empty()
    {
        return Err("unsupported source contract for expression replay".into());
    }
    let Exit::Return(expr) = &main.body.exit else {
        return Err("source replay requires a public return expression".into());
    };
    fn derive(expr: &Expression, out: &mut Vec<u8>) -> Result<(), String> {
        match expr {
            Expression::Atom(t) if t.kind == "number" => {
                let value = t
                    .integer()
                    .ok()
                    .and_then(|n| u16::try_from(n).ok())
                    .ok_or("invalid word literal")?;
                out.push(0);
                out.extend(value.to_le_bytes());
            }
            Expression::Binary(op, a, b) => {
                derive(a, out)?;
                derive(b, out)?;
                out.push(match op.text {
                    "+" => 1,
                    "-" => 2,
                    "*" => 3,
                    "/" => 4,
                    "%" => 5,
                    _ => return Err("unsupported source operator".into()),
                });
            }
            _ => return Err("unsupported source operand".into()),
        }
        Ok(())
    }
    let mut tape = Vec::new();
    derive(expr, &mut tape)?;
    let matches = match claim.rule {
        Rule::Literal => tape.len() == 3,
        Rule::NativeAdd | Rule::Arithmetic => tape == claim.proof,
        Rule::PublicProgram | Rule::Machine => false,
    };
    if !matches || replay_expression(&tape)? != claim.value {
        return Err("source expression disagrees with executable evidence".into());
    }
    Ok(())
}
pub(crate) fn match_expression(
    expr: &crate::check::native::Expr,
    proof: &[u8],
) -> Result<(), String> {
    use crate::check::native::{Arithmetic, Expr};
    fn consume(expr: &Expr, tape: &mut &[u8]) -> Result<(), String> {
        match expr {
            Expr::Constant(v) => {
                let [0, lo, hi, rest @ ..] = *tape else {
                    return Err("missing literal derivation".into());
                };
                if u16::from_le_bytes([*lo, *hi]) != *v {
                    return Err("derivation literal differs from source".into());
                }
                *tape = rest;
            }
            Expr::Binary(op, l, r) => {
                consume(l, tape)?;
                consume(r, tape)?;
                let expected = match op {
                    Arithmetic::Add => 1,
                    Arithmetic::Subtract => 2,
                    Arithmetic::Multiply => 3,
                    Arithmetic::Divide => 4,
                    Arithmetic::Remainder => 5,
                };
                let (code, rest) = tape.split_first().ok_or("missing derivation step")?;
                if *code != expected {
                    return Err("arithmetic derivation differs from source".into());
                }
                *tape = rest;
            }
            _ => return Err("unsupported expression in arithmetic derivation".into()),
        }
        Ok(())
    }
    let mut tape = proof;
    consume(expr, &mut tape)?;
    if !tape.is_empty() {
        return Err("trailing arithmetic derivation".into());
    }
    Ok(())
}

pub(crate) fn replay_expression(mut proof: &[u8]) -> Result<u16, String> {
    let mut stack = Vec::<u16>::new();
    while let Some((&opcode, rest)) = proof.split_first() {
        proof = rest;
        let result = if opcode == 0 {
            let [lo, hi, tail @ ..] = proof else {
                return Err("truncated public literal".into());
            };
            proof = tail;
            u16::from_le_bytes([*lo, *hi])
        } else {
            let b = u32::from(stack.pop().ok_or("missing right operand")?);
            let a = u32::from(stack.pop().ok_or("missing left operand")?);
            let n = match opcode {
                1 => a + b,
                2 => a.checked_sub(b).ok_or("negative intermediate")?,
                3 => a * b,
                4 => a.checked_div(b).ok_or("zero divisor")?,
                5 => a.checked_rem(b).ok_or("zero divisor")?,
                _ => return Err("unknown arithmetic proof rule".into()),
            };
            u16::try_from(n).map_err(|_| "intermediate exceeds u16")?
        };
        if stack.len() >= 64 {
            return Err("derivation stack exceeds expression depth".into());
        }
        stack.push(result);
    }
    match stack.as_slice() {
        [value] => Ok(*value),
        _ => Err("expected one arithmetic conclusion".into()),
    }
}

#[cfg(test)]
mod addition_tests {
    use super::Rule;

    #[test]
    fn replay_checks_each_operand_and_section_capacity() {
        for windows in [false, true] {
            let addends = vec![1; 101];
            let image = crate::shaper::image::addition(2, &addends, windows);
            let mut proof = vec![0, 2, 0];
            for _ in &addends {
                proof.extend([0, 1, 0, 1]);
            }
            assert!(Rule::NativeAdd
                .check_image(&image, windows, 103, &proof)
                .is_ok());
            // Same sum and extent, different first two ADD operands.
            proof[4] = 0;
            proof[8] = 2;
            assert!(Rule::NativeAdd
                .check_image(&image, windows, 103, &proof)
                .is_err());
            proof[4] = 1;
            proof[8] = 1;
            proof.extend([0, 0, 0, 1]);
            assert!(Rule::NativeAdd
                .check_image(&image, windows, 103, &proof)
                .is_err());
        }
    }
}
