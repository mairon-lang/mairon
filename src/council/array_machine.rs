//! Independent Council semantic replay and x86-64 machine-correspondence verifier
//! for fixed-length arrays and nominal aggregates (PublicFormat::Arrays / A1).
//!
//! Treats all embedded evidence, layout tables, and machine instructions as untrusted.
//! Independently replays all mathematical, ownership, generic, and layout obligations
//! without Z3 or original source files, then decodes and symbolically verifies every
//! byte of the actual executable against the verified semantic program.
use crate::{
    check::{
        self,
        native::{
            arrays::{
                decode_a1_subject, ArrayBlock, ArrayExit, ArrayExpr, ArrayFunction,
                ArrayNativeProgram, ArrayPathStep, ArrayProjectEvidence, ArrayStmt, NativeType,
                MAX_FRAME_BYTES,
            },
            Arithmetic, Comparison, IntRep, NumFamily,
        },
    },
    council::public::{EntryContract, EntryResult},
    lexer, parser,
    project::AdmittedProject,
    shaper::{FunctionLayout, MAX_CODE_SIZE},
};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};

pub(crate) const SEMANTIC_DIGEST_DOMAIN: &[u8] = b"mairon-semantic-program-v14";
pub(crate) const CORRESPONDENCE_RULE: &str = "universal-symbolic-v12";
const MAX_CUMULATIVE_STACK: u32 = 262_232;
const MAX_VERIFY_STEPS: usize = 32_768;

pub(crate) struct VerifiedArrayProgram {
    pub(crate) program: ArrayNativeProgram,
    pub(crate) contract: EntryContract,
}

pub(crate) fn semantic_digest(subject: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(SEMANTIC_DIGEST_DOMAIN);
    hash.update(subject);
    hash.finalize().into()
}

/// Independently decode and replay an `A1` semantic subject without Z3 or source files.
pub(crate) fn verify_subject(
    subject: &[u8],
    expected_source_digest: &[u8],
    expected_semantic_digest: &[u8],
) -> Result<VerifiedArrayProgram, String> {
    let digest = semantic_digest(subject);
    if digest.as_slice() != expected_semantic_digest {
        return Err("array semantic program digest mismatch".into());
    }
    let (evidence, program) = decode_a1_subject(subject)?;
    if program.source_digest.as_slice() != expected_source_digest {
        return Err("array program source digest mismatch".into());
    }
    replay_evidence(&evidence, &program)?;

    let entry_fn = program
        .functions
        .iter()
        .find(|f| f.id == program.entry)
        .ok_or("missing entry function in array program")?;
    let NativeType::Int { family, rep, .. } = entry_fn.result else {
        return Err("array entry requires a public numerical return".into());
    };
    let expected_rep = IntRep::for_bounds(program.entry_return_bounds)
        .ok_or("array entry return bounds exceed 64-bit representation")?;
    if rep != expected_rep {
        return Err("array entry representation disagrees with verified bounds".into());
    }
    let contract = EntryContract::Number(family, Some((rep, program.entry_return_bounds)));

    Ok(VerifiedArrayProgram { program, contract })
}

/// Independently validate embedded project evidence, replay all source semantics
/// without Z3, and independently check correspondence against the untrusted
/// `ArrayNativeProgram` without calling Forge's lowering producer.
fn replay_evidence(
    evidence: &ArrayProjectEvidence,
    claimed: &ArrayNativeProgram,
) -> Result<(), String> {
    if evidence.modules.is_empty() || evidence.modules.len() > crate::budget::MODULES {
        return Err("invalid array project module count".into());
    }
    let mut total_bytes = 0usize;
    let mut total_tokens = 0usize;
    let mut expected_start = 0usize;
    let mut token_vecs: Vec<Vec<lexer::Token<'_>>> = Vec::with_capacity(evidence.modules.len());
    let mut has_array_syntax = false;

    for m in &evidence.modules {
        if m.start != expected_start {
            return Err("non-canonical array module source offset".into());
        }
        total_bytes = total_bytes
            .checked_add(m.source.len())
            .filter(|&b| b <= crate::budget::SOURCE_BYTES)
            .ok_or("array project evidence exceeds source byte budget")?;
        let canonical = lexer::public_spelling(&m.source).map_err(|e| e.2.text)?;
        if canonical != m.source {
            return Err("embedded array module source is not canonical public spelling".into());
        }
        let end = m
            .start
            .checked_add(m.source.len())
            .ok_or("array module end offset overflow")?;
        expected_start = end
            .checked_add(1)
            .filter(|&s| s <= crate::budget::SOURCE_BYTES + 1)
            .ok_or("array project offset space exceeds source budget")?;

        let mut tokens = lexer::lex(&m.source).map_err(|e| e.2.text)?;
        if parser::arrays::detect(&tokens).is_some() {
            has_array_syntax = true;
        }
        total_tokens = total_tokens
            .checked_add(tokens.len())
            .filter(|&t| t <= crate::budget::TOKENS)
            .ok_or("array project evidence exceeds token budget")?;
        for tok in &mut tokens {
            tok.offset = tok
                .offset
                .checked_add(m.start)
                .ok_or("array token offset overflow")?;
        }
        token_vecs.push(tokens);
    }
    if !has_array_syntax {
        return Err("array project evidence contains no array module syntax".into());
    }

    // Parse all modules and independently validate import declarations, aliases,
    // BFS discovery order, reachability, and recorded module names.
    let mut parsed_modules: Vec<(parser::Program<'_>, parser::Templates<'_>)> =
        Vec::with_capacity(evidence.modules.len());
    let mut expected_names = vec![std::collections::BTreeSet::new(); evidence.modules.len()];
    let mut discovered_order = vec![false; evidence.modules.len()];
    discovered_order[0] = true;
    let mut next_new = 1usize;

    for (i, m) in evidence.modules.iter().enumerate() {
        if !discovered_order[i] {
            return Err("unreachable module present in array project evidence".into());
        }
        let tokens = &token_vecs[i];
        let end = m.start + m.source.len();
        let (original, templates) =
            parser::arrays::parse_templates(tokens, end).map_err(|e| e.2.text)?;
        let mut seen_aliases = HashSet::new();
        if original.imports.len() != m.imports.len() {
            return Err("embedded array import table disagrees with source imports".into());
        }
        for imp in &original.imports {
            if !seen_aliases.insert(imp.text) {
                return Err("duplicate import alias in array module".into());
            }
            let &target = m
                .imports
                .get(imp.text)
                .ok_or("missing import edge in array project evidence")?;
            if target >= evidence.modules.len() {
                return Err("array import target out of range".into());
            }
            if !discovered_order[target] {
                if target != next_new {
                    return Err("array module evidence violates canonical discovery order".into());
                }
                discovered_order[target] = true;
                next_new += 1;
            }
            expected_names[target].insert(imp.text.to_owned());
        }
        parsed_modules.push((original, templates));
    }
    if next_new != evidence.modules.len() {
        return Err("unreachable module present in array project evidence".into());
    }
    for (m, expected) in evidence.modules.iter().zip(&expected_names) {
        let expected_vec: Vec<String> = expected.iter().cloned().collect();
        if m.names != expected_vec {
            return Err("embedded array module names disagree with import aliases".into());
        }
    }

    if parsed_modules.len() > 1 {
        parser::arrays::capacity(parsed_modules.iter().map(|(p, _)| p)).map_err(|e| e.2.text)?;
    }

    // Expand generics under shared project-wide specialization, work, token, and byte budgets.
    let mut spec_budget = check::typed::generics::Specializations::default();
    let mut remaining_tokens = crate::budget::TOKENS.saturating_sub(total_tokens);
    let mut expand_slots = crate::instance::MAX_SPECIALIZATIONS;
    let mut expand_fuel = crate::budget::GENERIC_WORK;
    let mut expand_tokens = crate::budget::TOKENS;
    let mut expand_bytes = crate::budget::SOURCE_BYTES;

    let mut expansions: Vec<Option<crate::council::generic::arrays::Expansion<'_>>> =
        Vec::with_capacity(evidence.modules.len());
    let mut raw_programs: Vec<Option<parser::Program<'_>>> =
        Vec::with_capacity(evidence.modules.len());

    for (i, (original, templates)) in parsed_modules.into_iter().enumerate() {
        let tokens = &token_vecs[i];
        if templates.parameters.is_empty() {
            expansions.push(None);
            raw_programs.push(Some(original));
        } else {
            let rows = check::typed::generics::array_instances_in_project(
                &original,
                &templates,
                tokens.len(),
                &mut remaining_tokens,
                &mut spec_budget,
            )
            .map_err(|e| e.2.text)?;
            let exp = crate::council::generic::arrays::expand_in_project(
                tokens,
                &original,
                &templates,
                &rows,
                &mut expand_slots,
                &mut expand_fuel,
                &mut expand_tokens,
                &mut expand_bytes,
            )
            .map_err(|e| e.2.text)?;
            expansions.push(Some(exp.in_module(i, evidence.modules.len())));
            raw_programs.push(None);
        }
    }

    let mut programs: Vec<parser::Program<'_>> = Vec::with_capacity(evidence.modules.len());
    for (i, raw) in raw_programs.into_iter().enumerate() {
        if let Some(p) = raw {
            programs.push(p);
        } else {
            let p = expansions[i]
                .as_ref()
                .unwrap()
                .parse()
                .map_err(|e| e.2.text)?;
            programs.push(p);
        }
    }

    if programs.len() > 1 && expansions.iter().any(Option::is_some) {
        parser::arrays::capacity(programs.iter()).map_err(|e| e.2.text)?;
    }
    let imports: Vec<HashMap<String, usize>> = evidence
        .modules
        .iter()
        .map(|m| m.imports.iter().map(|(k, &v)| (k.clone(), v)).collect())
        .collect();
    let approved = vec![false; programs.len()];
    let admitted = AdmittedProject::new(&programs, &imports, &approved, claimed.source_digest)
        .map_err(|e| e.2.text)?;
    let typed = check::typed::TypedProject::resolve(&programs, &imports, claimed.source_digest)
        .map_err(|e| e.2.text)?;
    let mut coverage = crate::council::semantic::numeric::check(&typed).map_err(|e| e.2.text)?;
    coverage.require_complete().map_err(|e| e.2.text)?;
    coverage.require_binding_proofs().map_err(|e| e.2.text)?;
    crate::council::semantic::replay(&typed, &admitted, &[]).map_err(|e| e.2.text)?;
    let flows = check::flow::summaries(&typed);
    crate::council::semantic::verify_flows(&typed, &flows).map_err(|e| e.2.text)?;

    super::array_correspondence::validate_program(&typed, &coverage, claimed)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Reg {
    Rax,
    Rcx,
    Rdx,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
}

impl Reg {
    fn from_modrm(rex_r: bool, bits: u8, windows: bool) -> Result<Self, String> {
        let reg = match (rex_r, bits) {
            (false, 0) => Self::Rax,
            (false, 1) => Self::Rcx,
            (false, 2) => Self::Rdx,
            (false, 6) => Self::Rsi,
            (false, 7) => Self::Rdi,
            (true, 0) => Self::R8,
            (true, 1) => Self::R9,
            (true, 2) => Self::R10,
            (true, 3) => Self::R11,
            _ => return Err("unsupported or callee-saved register in array function".into()),
        };
        if windows && matches!(reg, Self::Rsi | Self::Rdi) {
            return Err("callee-saved RSI/RDI forbidden on Windows x64".into());
        }
        Ok(reg)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Inst {
    SubRsp(u32),
    AddRsp(u32),
    ProbeRsp,
    Ret,
    MovImm32(u32),
    MovImm64(u64),
    MovEcxImm32(u32),
    LoadRsp { reg: Reg, disp: u32, rep: IntRep },
    StoreRsp { reg: Reg, disp: u32, rep: IntRep },
    LeaRsp { reg: Reg, disp: u32 },
    AddR10Imm(u32),
    AddR10Rax,
    MovR11R10,
    MovRcxRax,
    LoadR10(IntRep),
    StoreR10(IntRep),
    CopyLoop,
    NegRax,
    AddRaxRcx,
    SubRaxRcx,
    ImulRaxRcx,
    UDivRaxRcx,
    URemRaxRcx,
    SEuclidDiv,
    SEuclidRem,
    CmpSetcc { op: Comparison, signed: bool },
    TestEaxJz(isize),
    Jmp(isize),
    SelfJmp,
    Call(isize),
}

fn decode_rsp_modrm(bytes: &[u8], pos: usize) -> Result<(u8, u32, usize), String> {
    if pos + 2 > bytes.len() {
        return Err("truncated RSP ModRM encoding".into());
    }
    let modrm = bytes[pos];
    let sib = bytes[pos + 1];
    if sib != 0x24 || (modrm & 0x07) != 0x04 {
        return Err("unsupported memory addressing mode (expected [RSP + disp])".into());
    }
    let reg_bits = (modrm >> 3) & 0x07;
    match modrm >> 6 {
        0 => Ok((reg_bits, 0, pos + 2)),
        1 => {
            if pos + 3 > bytes.len() {
                return Err("truncated disp8".into());
            }
            let d = bytes[pos + 2] as i8;
            if d < 0 {
                return Err("negative stack displacement rejected".into());
            }
            Ok((reg_bits, d as u32, pos + 3))
        }
        2 => {
            if pos + 6 > bytes.len() {
                return Err("truncated disp32".into());
            }
            let d = i32::from_le_bytes(bytes[pos + 2..pos + 6].try_into().unwrap());
            if d < 0 {
                return Err("negative stack displacement rejected".into());
            }
            Ok((reg_bits, d as u32, pos + 6))
        }
        _ => Err("unsupported ModRM mode".into()),
    }
}

type DecodedFunction = (Vec<(usize, Inst)>, HashMap<usize, usize>);

fn decode_function(bytes: &[u8], windows: bool) -> Result<DecodedFunction, String> {
    let mut out = Vec::new();
    let mut pos_to_idx = HashMap::new();
    let mut pc = 0usize;
    while pc < bytes.len() {
        let start = pc;
        let rem = &bytes[pc..];
        let (inst, next) = decode_one(rem, pc, windows)?;
        pos_to_idx.insert(start, out.len());
        out.push((start, inst));
        pc = next;
    }
    Ok((out, pos_to_idx))
}

fn decode_one(rem: &[u8], pc: usize, windows: bool) -> Result<(Inst, usize), String> {
    // Match multi-instruction verified idioms before single-instruction opcodes.
    const COPY_LOOP_18: [u8; 18] = [
        0x41, 0x0f, 0xb6, 0x03, // MOVZX EAX, byte [R11]
        0x41, 0x88, 0x02, // MOV byte [R10], AL
        0x49, 0xff, 0xc3, // INC R11
        0x49, 0xff, 0xc2, // INC R10
        0x48, 0xff, 0xc9, // DEC RCX
        0x75, 0xee, // JNZ -18
    ];
    if rem.starts_with(&COPY_LOOP_18) {
        return Ok((Inst::CopyLoop, pc + 18));
    }

    const S_EUCLID_DIV_23: [u8; 23] = [
        0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x85, 0xd2, 0x79, 0x0d, 0x48, 0x85, 0xc9, 0x78, 0x05,
        0x48, 0xff, 0xc8, 0xeb, 0x03, 0x48, 0xff, 0xc0,
    ];
    if rem.starts_with(&S_EUCLID_DIV_23) {
        return Ok((Inst::SEuclidDiv, pc + 23));
    }
    const S_EUCLID_REM_26: [u8; 26] = [
        0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x85, 0xd2, 0x79, 0x0d, 0x48, 0x85, 0xc9, 0x78, 0x05,
        0x48, 0x01, 0xca, 0xeb, 0x03, 0x48, 0x29, 0xca, 0x48, 0x89, 0xd0,
    ];
    if rem.starts_with(&S_EUCLID_REM_26) {
        return Ok((Inst::SEuclidRem, pc + 26));
    }

    if rem.starts_with(&[0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x48, 0x89, 0xd0]) {
        return Ok((Inst::URemRaxRcx, pc + 8));
    }
    if rem.starts_with(&[0x31, 0xd2, 0x48, 0xf7, 0xf1]) {
        return Ok((Inst::UDivRaxRcx, pc + 5));
    }

    // CMP RAX, RCX; SETcc AL; MOVZX EAX, AL
    if rem.len() >= 9
        && rem[0..3] == [0x48, 0x39, 0xc8]
        && rem[3] == 0x0f
        && rem[5] == 0xc0
        && rem[6..9] == [0x0f, 0xb6, 0xc0]
    {
        let (op, signed) = match rem[4] {
            0x94 => (Comparison::Equal, false),
            0x95 => (Comparison::Unequal, false),
            0x92 => (Comparison::Less, false),
            0x96 => (Comparison::LessEqual, false),
            0x97 => (Comparison::Greater, false),
            0x93 => (Comparison::GreaterEqual, false),
            0x9c => (Comparison::Less, true),
            0x9e => (Comparison::LessEqual, true),
            0x9f => (Comparison::Greater, true),
            0x9d => (Comparison::GreaterEqual, true),
            _ => return Err("unsupported SETcc condition code".into()),
        };
        return Ok((Inst::CmpSetcc { op, signed }, pc + 9));
    }

    // TEST EAX, EAX; JZ rel32
    if rem.len() >= 8 && rem[0..4] == [0x85, 0xc0, 0x0f, 0x84] {
        let rel = i32::from_le_bytes(rem[4..8].try_into().unwrap()) as isize;
        let target = (pc as isize + 8) + rel;
        return Ok((Inst::TestEaxJz(target), pc + 8));
    }

    // Guard-page probe: MOV byte [RSP], 0
    if rem.starts_with(&[0xc6, 0x04, 0x24, 0x00]) {
        return Ok((Inst::ProbeRsp, pc + 4));
    }

    if rem.len() >= 4 && rem[0..3] == [0x48, 0x83, 0xec] {
        let v = rem[3] as i8;
        if v <= 0 {
            return Err("invalid SUB RSP imm8".into());
        }
        return Ok((Inst::SubRsp(v as u32), pc + 4));
    }
    if rem.len() >= 7 && rem[0..3] == [0x48, 0x81, 0xec] {
        let v = u32::from_le_bytes(rem[3..7].try_into().unwrap());
        return Ok((Inst::SubRsp(v), pc + 7));
    }
    if rem.len() >= 4 && rem[0..3] == [0x48, 0x83, 0xc4] {
        let v = rem[3] as i8;
        if v <= 0 {
            return Err("invalid ADD RSP imm8".into());
        }
        return Ok((Inst::AddRsp(v as u32), pc + 4));
    }
    if rem.len() >= 7 && rem[0..3] == [0x48, 0x81, 0xc4] {
        let v = u32::from_le_bytes(rem[3..7].try_into().unwrap());
        return Ok((Inst::AddRsp(v), pc + 7));
    }

    if rem[0] == 0xc3 {
        return Ok((Inst::Ret, pc + 1));
    }
    if rem.starts_with(&[0xeb, 0xfe]) {
        return Ok((Inst::SelfJmp, pc + 2));
    }
    if rem[0] == 0xe9 && rem.len() >= 5 {
        let rel = i32::from_le_bytes(rem[1..5].try_into().unwrap()) as isize;
        return Ok((Inst::Jmp((pc as isize + 5) + rel), pc + 5));
    }
    if rem[0] == 0xe8 && rem.len() >= 5 {
        let rel = i32::from_le_bytes(rem[1..5].try_into().unwrap()) as isize;
        return Ok((Inst::Call((pc as isize + 5) + rel), pc + 5));
    }

    if rem[0] == 0xb8 && rem.len() >= 5 {
        return Ok((
            Inst::MovImm32(u32::from_le_bytes(rem[1..5].try_into().unwrap())),
            pc + 5,
        ));
    }
    if rem.len() >= 10 && rem[0..2] == [0x48, 0xb8] {
        return Ok((
            Inst::MovImm64(u64::from_le_bytes(rem[2..10].try_into().unwrap())),
            pc + 10,
        ));
    }
    if rem[0] == 0xb9 && rem.len() >= 5 {
        return Ok((
            Inst::MovEcxImm32(u32::from_le_bytes(rem[1..5].try_into().unwrap())),
            pc + 5,
        ));
    }

    if rem.len() >= 7 && rem[0..3] == [0x49, 0x81, 0xc2] {
        return Ok((
            Inst::AddR10Imm(u32::from_le_bytes(rem[3..7].try_into().unwrap())),
            pc + 7,
        ));
    }
    if rem.starts_with(&[0x49, 0x01, 0xc2]) {
        return Ok((Inst::AddR10Rax, pc + 3));
    }
    if rem.starts_with(&[0x4d, 0x89, 0xd3]) {
        return Ok((Inst::MovR11R10, pc + 3));
    }
    if rem.starts_with(&[0x48, 0x89, 0xc1]) {
        return Ok((Inst::MovRcxRax, pc + 3));
    }
    if rem.starts_with(&[0x48, 0xf7, 0xd8]) {
        return Ok((Inst::NegRax, pc + 3));
    }
    if rem.starts_with(&[0x48, 0x01, 0xc8]) {
        return Ok((Inst::AddRaxRcx, pc + 3));
    }
    if rem.starts_with(&[0x48, 0x29, 0xc8]) {
        return Ok((Inst::SubRaxRcx, pc + 3));
    }
    if rem.starts_with(&[0x48, 0x0f, 0xaf, 0xc1]) {
        return Ok((Inst::ImulRaxRcx, pc + 4));
    }

    if rem.starts_with(&[0x41, 0x0f, 0xb6, 0x02]) {
        return Ok((Inst::LoadR10(IntRep::U8), pc + 4));
    }
    if rem.starts_with(&[0x49, 0x0f, 0xbe, 0x02]) {
        return Ok((Inst::LoadR10(IntRep::I8), pc + 4));
    }
    if rem.starts_with(&[0x41, 0x0f, 0xb7, 0x02]) {
        return Ok((Inst::LoadR10(IntRep::U16), pc + 4));
    }
    if rem.starts_with(&[0x49, 0x0f, 0xbf, 0x02]) {
        return Ok((Inst::LoadR10(IntRep::I16), pc + 4));
    }
    if rem.starts_with(&[0x41, 0x8b, 0x02]) {
        return Ok((Inst::LoadR10(IntRep::U32), pc + 3));
    }
    if rem.starts_with(&[0x49, 0x63, 0x02]) {
        return Ok((Inst::LoadR10(IntRep::I32), pc + 3));
    }
    if rem.starts_with(&[0x49, 0x8b, 0x02]) {
        return Ok((Inst::LoadR10(IntRep::U64), pc + 3));
    }
    if rem.starts_with(&[0x41, 0x88, 0x02]) {
        return Ok((Inst::StoreR10(IntRep::U8), pc + 3));
    }
    if rem.starts_with(&[0x66, 0x41, 0x89, 0x02]) {
        return Ok((Inst::StoreR10(IntRep::U16), pc + 4));
    }
    if rem.starts_with(&[0x41, 0x89, 0x02]) {
        return Ok((Inst::StoreR10(IntRep::U32), pc + 3));
    }
    if rem.starts_with(&[0x49, 0x89, 0x02]) {
        return Ok((Inst::StoreR10(IntRep::U64), pc + 3));
    }

    let mut i = 0usize;
    let mut op16 = false;
    if rem[i] == 0x66 {
        op16 = true;
        i += 1;
        if i >= rem.len() {
            return Err("truncated 0x66 prefix".into());
        }
    }
    let mut rex = 0u8;
    if (rem[i] & 0xf0) == 0x40 {
        rex = rem[i];
        i += 1;
        if i >= rem.len() {
            return Err("truncated REX prefix".into());
        }
    }
    let rex_w = (rex & 0x08) != 0;
    let rex_r = (rex & 0x04) != 0;
    if (rex & 0x03) != 0 {
        return Err("unsupported REX.X/REX.B bits on RSP instruction".into());
    }
    match rem[i] {
        0x8d if rex_w && !op16 => {
            let (rb, disp, end) = decode_rsp_modrm(rem, i + 1)?;
            let reg = Reg::from_modrm(rex_r, rb, windows)?;
            Ok((Inst::LeaRsp { reg, disp }, pc + end))
        }
        0x8b if !op16 => {
            let (rb, disp, end) = decode_rsp_modrm(rem, i + 1)?;
            let reg = Reg::from_modrm(rex_r, rb, windows)?;
            let rep = if rex_w { IntRep::U64 } else { IntRep::U32 };
            Ok((Inst::LoadRsp { reg, disp, rep }, pc + end))
        }
        0x63 if rex_w && !op16 => {
            let (rb, disp, end) = decode_rsp_modrm(rem, i + 1)?;
            let reg = Reg::from_modrm(rex_r, rb, windows)?;
            Ok((
                Inst::LoadRsp {
                    reg,
                    disp,
                    rep: IntRep::I32,
                },
                pc + end,
            ))
        }
        0x0f if !op16 && i + 1 < rem.len() => {
            let rep = match (rex_w, rem[i + 1]) {
                (false, 0xb6) => IntRep::U8,
                (true, 0xbe) => IntRep::I8,
                (false, 0xb7) => IntRep::U16,
                (true, 0xbf) => IntRep::I16,
                _ => return Err("unsupported 0x0f load opcode".into()),
            };
            let (rb, disp, end) = decode_rsp_modrm(rem, i + 2)?;
            let reg = Reg::from_modrm(rex_r, rb, windows)?;
            Ok((Inst::LoadRsp { reg, disp, rep }, pc + end))
        }
        0x88 if !rex_w && !op16 => {
            let (rb, disp, end) = decode_rsp_modrm(rem, i + 1)?;
            if rb >= 4 && rex == 0 {
                return Err("missing REX prefix for SIL/DIL 8-bit store".into());
            }
            let reg = Reg::from_modrm(rex_r, rb, windows)?;
            Ok((
                Inst::StoreRsp {
                    reg,
                    disp,
                    rep: IntRep::U8,
                },
                pc + end,
            ))
        }
        0x89 => {
            let rep = match (op16, rex_w) {
                (true, false) => IntRep::U16,
                (false, false) => IntRep::U32,
                (false, true) => IntRep::U64,
                _ => return Err("invalid store prefix combination".into()),
            };
            let (rb, disp, end) = decode_rsp_modrm(rem, i + 1)?;
            let reg = Reg::from_modrm(rex_r, rb, windows)?;
            Ok((Inst::StoreRsp { reg, disp, rep }, pc + end))
        }
        _ => Err(format!(
            "unsupported x86-64 opcode 0x{:02x} at offset {pc}",
            rem[i]
        )),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VerifiedSlot {
    ZeroSized,
    Scalar { offset: u32, rep: IntRep },
    LocalRegion { offset: u32, size: u32 },
    ParamPtr { offset: u32, size: u32 },
}

struct FnVerifier<'a> {
    windows: bool,
    fn_sigs: &'a HashMap<usize, &'a ArrayFunction>,
    fn_offsets: &'a HashMap<usize, usize>,
    insts: Vec<(usize, Inst)>,
    fn_start: usize,
    fn_end: usize,
    frame_size: u32,
    outgoing_area: u32,
    idx: usize,
    steps: usize,
    sret_slot: Option<u32>,
    sret_initialized: bool,
    slots: HashMap<usize, VerifiedSlot>,
    /// All allocated non-overlapping binding regions in `[outgoing_area, frame_size)`.
    binding_ranges: Vec<(u32, u32, usize, bool)>,
    /// Simultaneously live temporary regions `[start, end)` in `[outgoing_area, frame_size)`.
    live_temps: Vec<(u32, u32)>,
    epilogue_pos: Option<usize>,
    loop_stack: Vec<(usize, Option<usize>)>,
    callees: Vec<usize>,
}

impl<'a> FnVerifier<'a> {
    fn shadow_space(&self) -> u32 {
        if self.windows {
            32
        } else {
            0
        }
    }

    fn param_regs(&self) -> &'static [Reg] {
        if self.windows {
            &[Reg::Rcx, Reg::Rdx, Reg::R8, Reg::R9]
        } else {
            &[Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9]
        }
    }

    fn step(&mut self) -> Result<&Inst, String> {
        self.steps = self
            .steps
            .checked_add(1)
            .filter(|&s| s <= MAX_VERIFY_STEPS)
            .ok_or("array machine verification step budget exhausted")?;
        let (_, inst) = self
            .insts
            .get(self.idx)
            .ok_or("unexpected end of decoded instructions")?;
        self.idx += 1;
        Ok(inst)
    }

    fn cur_pos(&self) -> Result<usize, String> {
        if self.idx == self.insts.len() {
            Ok(self.fn_end - self.fn_start)
        } else {
            Ok(self.insts[self.idx].0)
        }
    }

    fn check_frame_bounds(&self, off: u32, size: u32) -> Result<(), String> {
        let end = off
            .checked_add(size)
            .ok_or("stack offset arithmetic overflow")?;
        if off < self.outgoing_area || end > self.frame_size {
            return Err("memory access escapes local stack frame region".into());
        }
        Ok(())
    }

    fn register_binding_range(
        &mut self,
        off: u32,
        size: u32,
        binding: usize,
        writable: bool,
    ) -> Result<(), String> {
        if size == 0 {
            return Ok(());
        }
        self.check_frame_bounds(off, size)?;
        let end = off + size;
        for &(boff, bend, _, _) in &self.binding_ranges {
            if off < bend && boff < end {
                return Err("overlapping physical storage regions for distinct bindings".into());
            }
        }
        self.binding_ranges.push((off, end, binding, writable));
        Ok(())
    }

    fn check_temp_disjoint(&self, off: u32, size: u32) -> Result<(), String> {
        if size == 0 {
            return Ok(());
        }
        self.check_frame_bounds(off, size)?;
        let end = off + size;
        for &(boff, bend, _, _) in &self.binding_ranges {
            if off < bend && boff < end {
                return Err("temporary storage overlaps live binding or snapshot region".into());
            }
        }
        for &(toff, tend) in &self.live_temps {
            if off < tend && toff < end {
                return Err("overlapping live temporary storage regions".into());
            }
        }
        Ok(())
    }

    fn reserve_temp(&mut self, off: u32, size: u32) -> Result<(), String> {
        if size == 0 {
            return Ok(());
        }
        self.check_temp_disjoint(off, size)?;
        self.live_temps.push((off, off + size));
        Ok(())
    }

    fn release_temps_to(&mut self, mark: usize) {
        self.live_temps.truncate(mark);
    }

    fn is_writable(&self, binding: usize) -> bool {
        self.binding_ranges
            .iter()
            .any(|&(_, _, b, w)| b == binding && w)
    }

    fn verify_prologue(&mut self, f: &ArrayFunction) -> Result<(), String> {
        let frame_size = self.frame_size;
        if frame_size > 0 {
            match *self.step()? {
                Inst::SubRsp(amt) if amt == frame_size => {}
                _ => return Err("missing or mismatched SUB RSP prologue".into()),
            }
            match *self.step()? {
                Inst::ProbeRsp => {}
                _ => return Err("missing mandatory guard-page probe after SUB RSP".into()),
            }
        }

        let res_layout = f.result.layout()?;
        let mut abi_idx = 0usize;
        if f.result.is_aggregate() && res_layout.size > 0 {
            let sret_off = self.verify_abi_save(abi_idx, IntRep::U64)?;
            self.register_binding_range(sret_off, 8, usize::MAX, false)?;
            self.sret_slot = Some(sret_off);
            abi_idx += 1;
        }

        for p in &f.parameters {
            let l = p.ty.layout()?;
            if l.size == 0 {
                self.slots.insert(p.id, VerifiedSlot::ZeroSized);
            } else if let Some(rep) = p.ty.scalar_rep() {
                let off = self.verify_abi_save(abi_idx, rep)?;
                self.register_binding_range(off, rep.bytes(), p.id, false)?;
                self.slots
                    .insert(p.id, VerifiedSlot::Scalar { offset: off, rep });
                abi_idx += 1;
            } else {
                let off = self.verify_abi_save(abi_idx, IntRep::U64)?;
                self.register_binding_range(off, 8, p.id, false)?;
                self.slots.insert(
                    p.id,
                    VerifiedSlot::ParamPtr {
                        offset: off,
                        size: l.size,
                    },
                );
                abi_idx += 1;
            }
        }
        Ok(())
    }

    fn verify_abi_save(&mut self, abi_idx: usize, rep: IntRep) -> Result<u32, String> {
        let regs = self.param_regs();
        if abi_idx < regs.len() {
            let expected_reg = regs[abi_idx];
            match *self.step()? {
                Inst::StoreRsp {
                    reg,
                    disp,
                    rep: wrep,
                } if reg == expected_reg && wrep.bytes() == rep.bytes() => Ok(disp),
                _ => Err("mismatched register parameter save in prologue".into()),
            }
        } else {
            let stack_idx = (abi_idx - regs.len()) as u32;
            let expected_src = self.frame_size + 8 + self.shadow_space() + stack_idx * 8;
            match *self.step()? {
                Inst::LoadRsp {
                    reg: Reg::Rax,
                    disp,
                    rep: lrep,
                } if disp == expected_src && lrep == rep_load_norm(rep) => {}
                _ => return Err("mismatched stack parameter load in prologue".into()),
            }
            match *self.step()? {
                Inst::StoreRsp {
                    reg: Reg::Rax,
                    disp,
                    rep: wrep,
                } if wrep.bytes() == rep.bytes() => Ok(disp),
                _ => Err("mismatched stack parameter store in prologue".into()),
            }
        }
    }

    fn verify_block(&mut self, block: &ArrayBlock, fn_result: &NativeType) -> Result<(), String> {
        for stmt in &block.stmts {
            self.live_temps.clear();
            match stmt {
                ArrayStmt::Bind {
                    binding,
                    writable,
                    ty,
                    value,
                    ..
                } => {
                    let l = ty.layout()?;
                    if l.size == 0 {
                        self.verify_zero_sized(value)?;
                        self.slots.insert(*binding, VerifiedSlot::ZeroSized);
                    } else if let Some(rep) = ty.scalar_rep() {
                        self.verify_scalar(value)?;
                        let disp = match *self.step()? {
                            Inst::StoreRsp {
                                reg: Reg::Rax,
                                disp,
                                rep: wrep,
                            } if wrep.bytes() == rep.bytes() => disp,
                            _ => return Err("mismatched scalar Bind store".into()),
                        };
                        if let Some(&prev) = self.slots.get(binding) {
                            match prev {
                                VerifiedSlot::Scalar { offset, rep: prep }
                                    if offset == disp && prep == rep => {}
                                _ => return Err("inconsistent repeated Bind slot".into()),
                            }
                        } else {
                            self.register_binding_range(disp, rep.bytes(), *binding, *writable)?;
                            self.slots
                                .insert(*binding, VerifiedSlot::Scalar { offset: disp, rep });
                        }
                    } else if let Some(&prev) = self.slots.get(binding) {
                        let VerifiedSlot::LocalRegion { offset, size } = prev else {
                            return Err("inconsistent repeated aggregate Bind region".into());
                        };
                        if size != l.size {
                            return Err("inconsistent repeated aggregate Bind region".into());
                        }
                        let dst_off = self.verify_aggregate_init(value, ty, Some(offset), false)?;
                        if dst_off != offset {
                            return Err("inconsistent repeated aggregate Bind region".into());
                        }
                    } else {
                        // Reserve the inferred destination in `live_temps` during construction so
                        // intervening temporaries cannot overwrite partially initialized bytes,
                        // then immediately promote it to a permanent binding region.
                        let mark = self.live_temps.len();
                        let dst_off = self.verify_aggregate_init(value, ty, None, true)?;
                        self.release_temps_to(mark);
                        self.register_binding_range(dst_off, l.size, *binding, *writable)?;
                        self.slots.insert(
                            *binding,
                            VerifiedSlot::LocalRegion {
                                offset: dst_off,
                                size: l.size,
                            },
                        );
                    }
                }
                ArrayStmt::SetWhole {
                    binding, ty, value, ..
                } => {
                    let loc = *self
                        .slots
                        .get(binding)
                        .ok_or("SetWhole on unknown binding")?;
                    if !matches!(loc, VerifiedSlot::ZeroSized) && !self.is_writable(*binding) {
                        return Err("SetWhole targets immutable binding or live snapshot".into());
                    }
                    match loc {
                        VerifiedSlot::ZeroSized => self.verify_zero_sized(value)?,
                        VerifiedSlot::Scalar { offset, rep } => {
                            self.verify_scalar(value)?;
                            match *self.step()? {
                                Inst::StoreRsp {
                                    reg: Reg::Rax,
                                    disp,
                                    rep: wrep,
                                } if disp == offset && wrep.bytes() == rep.bytes() => {}
                                _ => return Err("mismatched scalar SetWhole store".into()),
                            }
                        }
                        VerifiedSlot::LocalRegion { offset, size } => {
                            if let ArrayExpr::Local { binding: src_b, .. } = value {
                                if src_b == binding {
                                    continue;
                                }
                                let actual =
                                    self.verify_aggregate_init(value, ty, Some(offset), false)?;
                                if actual != offset {
                                    return Err("SetWhole wrote to wrong physical region".into());
                                }
                            } else {
                                // Non-trivial aggregate replacement must stage into a disjoint
                                // temporary so the RHS observes the preceding state of `binding`.
                                let mark = self.live_temps.len();
                                let tmp_off = self.verify_aggregate_init(value, ty, None, true)?;
                                match *self.step()? {
                                    Inst::LeaRsp {
                                        reg: Reg::R10,
                                        disp,
                                    } if disp == offset => {}
                                    _ => {
                                        return Err(
                                            "expected LEA R10, [RSP + dst] for staged SetWhole"
                                                .into(),
                                        )
                                    }
                                }
                                match *self.step()? {
                                    Inst::LeaRsp {
                                        reg: Reg::R11,
                                        disp,
                                    } if disp == tmp_off => {}
                                    _ => {
                                        return Err(
                                            "expected LEA R11, [RSP + tmp] for staged SetWhole"
                                                .into(),
                                        )
                                    }
                                }
                                self.verify_copy_loop(size)?;
                                self.release_temps_to(mark);
                            }
                        }
                        VerifiedSlot::ParamPtr { .. } => {
                            return Err("cannot write to immutable parameter region".into())
                        }
                    }
                }
                ArrayStmt::SetPath {
                    binding,
                    owner_ty,
                    steps,
                    value_ty,
                    value,
                    ..
                } => {
                    let owner_loc = *self
                        .slots
                        .get(binding)
                        .ok_or("SetPath on unknown binding")?;
                    if !matches!(
                        owner_loc,
                        VerifiedSlot::LocalRegion { .. } | VerifiedSlot::ZeroSized
                    ) {
                        return Err("SetPath targets non-writable region".into());
                    }
                    if !matches!(owner_loc, VerifiedSlot::ZeroSized) && !self.is_writable(*binding)
                    {
                        return Err("SetPath targets immutable binding or live snapshot".into());
                    }
                    let mark = self.live_temps.len();
                    let mut idx_temps = Vec::new();
                    for step in steps {
                        if let ArrayPathStep::Index {
                            index, index_rep, ..
                        } = step
                        {
                            self.verify_scalar(index)?;
                            let disp = match *self.step()? {
                                Inst::StoreRsp {
                                    reg: Reg::Rax,
                                    disp,
                                    rep,
                                } if rep.bytes() == index_rep.bytes() => disp,
                                _ => return Err("mismatched SetPath index temp store".into()),
                            };
                            self.reserve_temp(disp, index_rep.bytes())?;
                            idx_temps.push((disp, *index_rep));
                        }
                    }
                    let vl = value_ty.layout()?;
                    if vl.size == 0 {
                        self.verify_zero_sized(value)?;
                        self.release_temps_to(mark);
                        continue;
                    }
                    if let Some(vrep) = value_ty.scalar_rep() {
                        self.verify_scalar(value)?;
                        let vt = match *self.step()? {
                            Inst::StoreRsp {
                                reg: Reg::Rax,
                                disp,
                                rep,
                            } if rep.bytes() == vrep.bytes() => disp,
                            _ => return Err("mismatched SetPath value temp store".into()),
                        };
                        self.reserve_temp(vt, vrep.bytes())?;
                        self.verify_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps)?;
                        match *self.step()? {
                            Inst::LoadRsp {
                                reg: Reg::Rax,
                                disp,
                                rep,
                            } if disp == vt && rep == rep_load_norm(vrep) => {}
                            _ => return Err("mismatched SetPath value temp reload".into()),
                        }
                        match *self.step()? {
                            Inst::StoreR10(rep) if rep.bytes() == vrep.bytes() => {}
                            _ => return Err("mismatched SetPath scalar store width".into()),
                        }
                    } else {
                        let tmp_off = self.verify_aggregate_init(value, value_ty, None, true)?;
                        self.verify_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps)?;
                        match *self.step()? {
                            Inst::LeaRsp {
                                reg: Reg::R11,
                                disp,
                            } if disp == tmp_off => {}
                            _ => return Err("mismatched SetPath aggregate staging LEA".into()),
                        }
                        self.verify_copy_loop(vl.size)?;
                    }
                    self.release_temps_to(mark);
                }
                ArrayStmt::Branch {
                    condition, yes, no, ..
                } => {
                    self.verify_scalar(condition)?;
                    let else_target = match *self.step()? {
                        Inst::TestEaxJz(t) => t,
                        _ => return Err("expected TEST EAX, EAX; JZ for branch".into()),
                    };
                    self.verify_block(yes, fn_result)?;
                    let after_target = if matches!(yes.exit, ArrayExit::Resume) {
                        match *self.step()? {
                            Inst::Jmp(t) => Some(t),
                            _ => return Err("expected JMP after resuming then-branch".into()),
                        }
                    } else {
                        None
                    };
                    if self.cur_pos()? as isize != else_target {
                        return Err("branch else target disagrees with decoded layout".into());
                    }
                    self.verify_block(no, fn_result)?;
                    if let Some(target) = after_target {
                        if self.cur_pos()? as isize != target {
                            return Err("branch join target disagrees with decoded layout".into());
                        }
                    }
                }
                ArrayStmt::Loop {
                    condition, body, ..
                } => {
                    let header_pos = self.cur_pos()?;
                    self.verify_scalar(condition)?;
                    let exit_target = match *self.step()? {
                        Inst::TestEaxJz(t) => t,
                        _ => return Err("expected TEST EAX, EAX; JZ for loop guard".into()),
                    };
                    if exit_target < 0 {
                        return Err("invalid loop exit target".into());
                    }
                    self.loop_stack
                        .push((header_pos, Some(exit_target as usize)));
                    self.verify_block(body, fn_result)?;
                    if matches!(body.exit, ArrayExit::Resume) {
                        match *self.step()? {
                            Inst::Jmp(t) if t == header_pos as isize => {}
                            _ => return Err("loop backedge must target exact loop header".into()),
                        }
                    }
                    self.loop_stack.pop();
                    if self.cur_pos()? as isize != exit_target {
                        return Err("loop exit target disagrees with decoded layout".into());
                    }
                }
            }
        }

        self.live_temps.clear();
        match &block.exit {
            ArrayExit::Return(expr) => {
                let rlayout = fn_result.layout()?;
                if fn_result.is_scalar() {
                    self.verify_scalar(expr)?;
                } else if rlayout.size > 0 {
                    let sret_off = self
                        .sret_slot
                        .ok_or("missing sret slot on aggregate return")?;
                    let mark = self.live_temps.len();
                    let tmp_off = self.verify_aggregate_init(expr, fn_result, None, true)?;
                    match *self.step()? {
                        Inst::LoadRsp {
                            reg: Reg::R10,
                            disp,
                            rep: IntRep::U64,
                        } if disp == sret_off => {}
                        _ => return Err("expected load of sret pointer into R10".into()),
                    }
                    match *self.step()? {
                        Inst::LeaRsp {
                            reg: Reg::R11,
                            disp,
                        } if disp == tmp_off => {}
                        _ => return Err("expected LEA of staged return value into R11".into()),
                    }
                    self.verify_copy_loop(rlayout.size)?;
                    self.release_temps_to(mark);
                    self.sret_initialized = true;
                } else {
                    self.verify_zero_sized(expr)?;
                }
                match *self.step()? {
                    Inst::Jmp(t) if t >= 0 => {
                        let ep = t as usize;
                        if let Some(prev) = self.epilogue_pos {
                            if prev != ep {
                                return Err("return jump disagrees with function epilogue".into());
                            }
                        } else {
                            self.epilogue_pos = Some(ep);
                        }
                    }
                    _ => return Err("expected JMP to function epilogue on return".into()),
                }
            }
            ArrayExit::Break(_) => {
                let (_, exit) = *self.loop_stack.last().ok_or("break outside loop")?;
                let exit = exit.ok_or("missing loop exit target")?;
                match *self.step()? {
                    Inst::Jmp(t) if t == exit as isize => {}
                    _ => return Err("break jump must target enclosing loop exit".into()),
                }
            }
            ArrayExit::Continue(_) => {
                let (header, _) = *self.loop_stack.last().ok_or("continue outside loop")?;
                match *self.step()? {
                    Inst::Jmp(t) if t == header as isize => {}
                    _ => return Err("continue jump must target enclosing loop header".into()),
                }
            }
            ArrayExit::Resume => {}
            ArrayExit::Unreachable => match *self.step()? {
                Inst::SelfJmp => {}
                _ => return Err("expected checked self-jump for unreachable continuation".into()),
            },
        }
        Ok(())
    }

    fn verify_zero_sized(&mut self, expr: &ArrayExpr) -> Result<(), String> {
        match expr {
            ArrayExpr::ArrayLit { items, .. } => {
                for item in items {
                    self.verify_zero_sized(item)?;
                }
            }
            ArrayExpr::Build { fields, .. } => {
                for (_, val) in fields {
                    self.verify_zero_sized(val)?;
                }
            }
            ArrayExpr::ReadPath { steps, .. } => {
                for s in steps {
                    if let ArrayPathStep::Index { index, .. } = s {
                        self.verify_scalar(index)?;
                    }
                }
            }
            ArrayExpr::Call { callee, args, .. } => {
                self.verify_call(*callee, args, None)?;
            }
            ArrayExpr::Local { .. } => {}
            _ => {}
        }
        Ok(())
    }

    fn verify_aggregate_init(
        &mut self,
        expr: &ArrayExpr,
        ty: &NativeType,
        expected_dst: Option<u32>,
        is_temp: bool,
    ) -> Result<u32, String> {
        let layout = ty.layout()?;
        match expr {
            ArrayExpr::Local { binding, .. } => {
                let src_loc = *self
                    .slots
                    .get(binding)
                    .ok_or("unknown source aggregate binding")?;
                match src_loc {
                    VerifiedSlot::LocalRegion {
                        offset: src_off,
                        size,
                    } => {
                        if size != layout.size {
                            return Err("aggregate local copy size mismatch".into());
                        }
                        if Some(src_off) == expected_dst {
                            return Ok(src_off);
                        }
                        let dst_off = match *self.step()? {
                            Inst::LeaRsp {
                                reg: Reg::R10,
                                disp,
                            } => disp,
                            _ => {
                                return Err(
                                    "expected LEA R10, [RSP + dst] for aggregate copy".into()
                                )
                            }
                        };
                        if let Some(exp) = expected_dst {
                            if dst_off != exp {
                                return Err("aggregate copy destination offset mismatch".into());
                            }
                        } else if is_temp {
                            self.reserve_temp(dst_off, size)?;
                        }
                        if dst_off == src_off {
                            return Err("self-overlapping aggregate copy rejected".into());
                        }
                        match *self.step()? {
                            Inst::LeaRsp {
                                reg: Reg::R11,
                                disp,
                            } if disp == src_off => {}
                            _ => {
                                return Err(
                                    "expected LEA R11, [RSP + src] for aggregate copy".into()
                                )
                            }
                        }
                        self.verify_copy_loop(size)?;
                        Ok(dst_off)
                    }
                    VerifiedSlot::ParamPtr {
                        offset: ptr_off,
                        size,
                    } => {
                        if size != layout.size {
                            return Err("param aggregate copy size mismatch".into());
                        }
                        let dst_off = match *self.step()? {
                            Inst::LeaRsp {
                                reg: Reg::R10,
                                disp,
                            } => disp,
                            _ => return Err("expected LEA R10 for param aggregate copy".into()),
                        };
                        if let Some(exp) = expected_dst {
                            if dst_off != exp {
                                return Err("param aggregate copy destination mismatch".into());
                            }
                        } else if is_temp {
                            self.reserve_temp(dst_off, size)?;
                        }
                        match *self.step()? {
                            Inst::LoadRsp {
                                reg: Reg::R11,
                                disp,
                                rep: IntRep::U64,
                            } if disp == ptr_off => {}
                            _ => return Err("expected MOV R11, [RSP + param_ptr]".into()),
                        }
                        self.verify_copy_loop(size)?;
                        Ok(dst_off)
                    }
                    _ => Err("expected aggregate slot in aggregate copy".into()),
                }
            }
            ArrayExpr::ArrayLit { items, .. } => {
                let NativeType::Array { count, element } = ty else {
                    return Err("expected Array type for ArrayLit".into());
                };
                if items.len() as u128 != *count {
                    return Err("array initializer length disagrees with declared dimension".into());
                }
                let el = element.layout()?;
                let stride = el.size;
                let mut inferred_dst = expected_dst;
                for (i, item) in items.iter().enumerate() {
                    let elem_rel = (i as u32)
                        .checked_mul(stride)
                        .ok_or("array element offset overflow")?;
                    if el.size == 0 {
                        self.verify_zero_sized(item)?;
                    } else if let Some(rep) = element.scalar_rep() {
                        self.verify_scalar(item)?;
                        let disp = match *self.step()? {
                            Inst::StoreRsp {
                                reg: Reg::Rax,
                                disp,
                                rep: wrep,
                            } if wrep.bytes() == rep.bytes() => disp,
                            _ => return Err("mismatched ArrayLit element store".into()),
                        };
                        let base = disp
                            .checked_sub(elem_rel)
                            .ok_or("invalid ArrayLit element displacement")?;
                        if let Some(prev) = inferred_dst {
                            if prev != base {
                                return Err(
                                    "ArrayLit elements not stored contiguously at verified stride"
                                        .into(),
                                );
                            }
                        } else {
                            if is_temp {
                                self.reserve_temp(base, layout.size)?;
                            }
                            inferred_dst = Some(base);
                        }
                    } else {
                        let child_mark = self.live_temps.len();
                        let exp = inferred_dst.map(|b| b + elem_rel);
                        let actual = self.verify_aggregate_init(
                            item,
                            element,
                            exp,
                            exp.is_none() && is_temp,
                        )?;
                        let base = actual
                            .checked_sub(elem_rel)
                            .ok_or("invalid nested ArrayLit displacement")?;
                        if let Some(prev) = inferred_dst {
                            if prev != base {
                                return Err("nested ArrayLit elements misaligned".into());
                            }
                        } else {
                            if is_temp {
                                self.release_temps_to(child_mark);
                                self.reserve_temp(base, layout.size)?;
                            }
                            inferred_dst = Some(base);
                        }
                    }
                }
                inferred_dst.ok_or_else(|| "empty non-zero-sized ArrayLit".into())
            }
            ArrayExpr::Build {
                variant, fields, ..
            } => {
                let mut inferred_dst = expected_dst;
                if let Some(v_idx) = variant {
                    let tag_rep = layout.tag_rep.ok_or("missing Either tag rep")?;
                    self.verify_imm(*v_idx as i128, tag_rep)?;
                    let disp = match *self.step()? {
                        Inst::StoreRsp {
                            reg: Reg::Rax,
                            disp,
                            rep,
                        } if rep.bytes() == tag_rep.bytes() => disp,
                        _ => return Err("mismatched Either tag store".into()),
                    };
                    if let Some(prev) = inferred_dst {
                        if prev != disp {
                            return Err("Either tag stored at wrong offset".into());
                        }
                    } else {
                        if is_temp {
                            self.reserve_temp(disp, layout.size)?;
                        }
                        inferred_dst = Some(disp);
                    }
                }
                for (fid, val) in fields {
                    let foff = layout
                        .field_offset(*variant, *fid)
                        .ok_or("unknown field in Build")?;
                    let fty = match (ty, variant) {
                        (NativeType::Bundle { fields, .. }, None) => {
                            fields.iter().find(|(id, _)| id == fid).map(|(_, t)| t)
                        }
                        (NativeType::Either { variants, .. }, Some(vi)) => variants
                            .iter()
                            .find(|(idx, _)| idx == vi)
                            .and_then(|(_, fs)| fs.iter().find(|(id, _)| id == fid))
                            .map(|(_, t)| t),
                        _ => None,
                    }
                    .ok_or("missing field type in Build")?;
                    let fl = fty.layout()?;
                    if fl.size == 0 {
                        self.verify_zero_sized(val)?;
                    } else if let Some(rep) = fty.scalar_rep() {
                        self.verify_scalar(val)?;
                        let disp = match *self.step()? {
                            Inst::StoreRsp {
                                reg: Reg::Rax,
                                disp,
                                rep: wrep,
                            } if wrep.bytes() == rep.bytes() => disp,
                            _ => return Err("mismatched Build field store".into()),
                        };
                        let base = disp
                            .checked_sub(foff)
                            .ok_or("invalid Build field displacement")?;
                        if let Some(prev) = inferred_dst {
                            if prev != base {
                                return Err("Build field stored at wrong offset".into());
                            }
                        } else {
                            if is_temp {
                                self.reserve_temp(base, layout.size)?;
                            }
                            inferred_dst = Some(base);
                        }
                    } else {
                        let child_mark = self.live_temps.len();
                        let exp = inferred_dst.map(|b| b + foff);
                        let actual =
                            self.verify_aggregate_init(val, fty, exp, exp.is_none() && is_temp)?;
                        let base = actual
                            .checked_sub(foff)
                            .ok_or("invalid nested Build field displacement")?;
                        if let Some(prev) = inferred_dst {
                            if prev != base {
                                return Err("nested Build field stored at wrong offset".into());
                            }
                        } else {
                            if is_temp {
                                self.release_temps_to(child_mark);
                                self.reserve_temp(base, layout.size)?;
                            }
                            inferred_dst = Some(base);
                        }
                    }
                }
                inferred_dst.ok_or_else(|| "cannot infer destination for Build".into())
            }
            ArrayExpr::ReadPath {
                binding,
                owner_ty,
                steps,
                ..
            } => {
                let owner_loc = *self.slots.get(binding).ok_or("unknown ReadPath owner")?;
                let idx_mark = self.live_temps.len();
                let mut idx_temps = Vec::new();
                for step in steps {
                    if let ArrayPathStep::Index {
                        index, index_rep, ..
                    } = step
                    {
                        self.verify_scalar(index)?;
                        let disp = match *self.step()? {
                            Inst::StoreRsp {
                                reg: Reg::Rax,
                                disp,
                                rep,
                            } if rep.bytes() == index_rep.bytes() => disp,
                            _ => return Err("mismatched ReadPath index temp store".into()),
                        };
                        self.reserve_temp(disp, index_rep.bytes())?;
                        idx_temps.push((disp, *index_rep));
                    }
                }
                self.verify_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps)?;
                self.release_temps_to(idx_mark);
                match *self.step()? {
                    Inst::MovR11R10 => {}
                    _ => return Err("expected MOV R11, R10 for aggregate ReadPath".into()),
                }
                let dst_off = match *self.step()? {
                    Inst::LeaRsp {
                        reg: Reg::R10,
                        disp,
                    } => disp,
                    _ => return Err("expected LEA R10, [RSP + dst] for aggregate ReadPath".into()),
                };
                if let Some(exp) = expected_dst {
                    if dst_off != exp {
                        return Err("aggregate ReadPath destination mismatch".into());
                    }
                } else if is_temp {
                    self.reserve_temp(dst_off, layout.size)?;
                }
                self.verify_copy_loop(layout.size)?;
                Ok(dst_off)
            }
            ArrayExpr::Call { callee, args, .. } => self
                .verify_call(*callee, args, Some((expected_dst, is_temp)))?
                .ok_or_else(|| "missing sret destination for aggregate call".into()),
            _ => Err("unexpected scalar expression in aggregate verification".into()),
        }
    }

    fn verify_scalar(&mut self, expr: &ArrayExpr) -> Result<(), String> {
        match expr {
            ArrayExpr::Constant { value, rep, .. } => self.verify_imm(*value, *rep),
            ArrayExpr::Bool(b) => self.verify_imm(i128::from(*b), IntRep::U8),
            ArrayExpr::Local { binding, .. } => match self.slots.get(binding) {
                Some(&VerifiedSlot::Scalar { offset, rep }) => match *self.step()? {
                    Inst::LoadRsp {
                        reg: Reg::Rax,
                        disp,
                        rep: lrep,
                    } if disp == offset && lrep == rep_load_norm(rep) => Ok(()),
                    _ => Err("mismatched scalar local load (offset, width, or signedness)".into()),
                },
                _ => Err("scalar read of uninitialized or non-scalar binding".into()),
            },
            ArrayExpr::Negate { operand, .. } => {
                self.verify_scalar(operand)?;
                match *self.step()? {
                    Inst::NegRax => Ok(()),
                    _ => Err("expected NEG RAX".into()),
                }
            }
            ArrayExpr::Binary {
                op,
                family,
                left,
                right,
                ..
            } => {
                let mark = self.live_temps.len();
                self.verify_scalar(left)?;
                let lt = match *self.step()? {
                    Inst::StoreRsp {
                        reg: Reg::Rax,
                        disp,
                        rep: IntRep::U64,
                    } => disp,
                    _ => return Err("expected 64-bit left operand temp store".into()),
                };
                self.reserve_temp(lt, 8)?;
                self.verify_scalar(right)?;
                match *self.step()? {
                    Inst::MovRcxRax => {}
                    _ => return Err("expected MOV RCX, RAX".into()),
                }
                match *self.step()? {
                    Inst::LoadRsp {
                        reg: Reg::Rax,
                        disp,
                        rep: IntRep::U64,
                    } if disp == lt => {}
                    _ => return Err("expected reload of left operand temp".into()),
                }
                self.release_temps_to(mark);
                let ok = matches!(
                    (op, family, self.step()?),
                    (Arithmetic::Add, _, Inst::AddRaxRcx)
                        | (Arithmetic::Subtract, _, Inst::SubRaxRcx)
                        | (Arithmetic::Multiply, _, Inst::ImulRaxRcx)
                        | (Arithmetic::Divide, NumFamily::Natural, Inst::UDivRaxRcx)
                        | (Arithmetic::Divide, NumFamily::Integer, Inst::SEuclidDiv)
                        | (Arithmetic::Remainder, NumFamily::Natural, Inst::URemRaxRcx)
                        | (Arithmetic::Remainder, NumFamily::Integer, Inst::SEuclidRem)
                );
                if !ok {
                    return Err("decoded arithmetic instruction disagrees with semantic op".into());
                }
                Ok(())
            }
            ArrayExpr::Compare {
                op,
                signed,
                left,
                right,
            } => {
                let mark = self.live_temps.len();
                self.verify_scalar(left)?;
                let lt = match *self.step()? {
                    Inst::StoreRsp {
                        reg: Reg::Rax,
                        disp,
                        rep: IntRep::U64,
                    } => disp,
                    _ => return Err("expected comparison left temp store".into()),
                };
                self.reserve_temp(lt, 8)?;
                self.verify_scalar(right)?;
                match *self.step()? {
                    Inst::MovRcxRax => {}
                    _ => return Err("expected MOV RCX, RAX in comparison".into()),
                }
                match *self.step()? {
                    Inst::LoadRsp {
                        reg: Reg::Rax,
                        disp,
                        rep: IntRep::U64,
                    } if disp == lt => {}
                    _ => return Err("expected reload of comparison left temp".into()),
                }
                self.release_temps_to(mark);
                let expected_signed = match op {
                    Comparison::Equal | Comparison::Unequal => false,
                    _ => *signed,
                };
                match *self.step()? {
                    Inst::CmpSetcc {
                        op: dop,
                        signed: ds,
                    } if dop == *op && ds == expected_signed => Ok(()),
                    _ => Err("decoded comparison disagrees with semantic op or signedness".into()),
                }
            }
            ArrayExpr::Call { callee, args, .. } => {
                self.verify_call(*callee, args, None)?;
                Ok(())
            }
            ArrayExpr::ReadPath {
                binding,
                owner_ty,
                steps,
                result_ty,
                ..
            } => {
                let rep = result_ty
                    .scalar_rep()
                    .ok_or("expected scalar ReadPath result")?;
                let owner_loc = *self.slots.get(binding).ok_or("unknown ReadPath owner")?;
                let mark = self.live_temps.len();
                let mut idx_temps = Vec::new();
                for step in steps {
                    if let ArrayPathStep::Index {
                        index, index_rep, ..
                    } = step
                    {
                        self.verify_scalar(index)?;
                        let disp = match *self.step()? {
                            Inst::StoreRsp {
                                reg: Reg::Rax,
                                disp,
                                rep,
                            } if rep.bytes() == index_rep.bytes() => disp,
                            _ => return Err("mismatched ReadPath index temp store".into()),
                        };
                        self.reserve_temp(disp, index_rep.bytes())?;
                        idx_temps.push((disp, *index_rep));
                    }
                }
                self.verify_path_addr_r10(owner_loc, owner_ty, steps, &idx_temps)?;
                self.release_temps_to(mark);
                match *self.step()? {
                    Inst::LoadR10(lrep) if lrep == rep_load_norm(rep) => Ok(()),
                    _ => Err("mismatched ReadPath load width or signedness".into()),
                }
            }
            ArrayExpr::PathLength {
                indices,
                count,
                rep,
            } => {
                for idx in indices {
                    self.verify_scalar(idx)?;
                }
                self.verify_imm(*count as i128, *rep)
            }
            ArrayExpr::TestVariant {
                input,
                input_ty,
                variant,
                equal,
            } => {
                let layout = input_ty.layout()?;
                let tag_rep = layout.tag_rep.ok_or("TestVariant requires Either")?;
                let mark = self.live_temps.len();
                match input.as_ref() {
                    ArrayExpr::Local { binding, .. } => {
                        let loc = *self
                            .slots
                            .get(binding)
                            .ok_or("unknown TestVariant binding")?;
                        self.verify_base_addr_r10(loc)?;
                    }
                    ArrayExpr::ReadPath {
                        binding,
                        owner_ty,
                        steps,
                        ..
                    } => {
                        let loc = *self.slots.get(binding).ok_or("unknown TestVariant owner")?;
                        let mut idx_temps = Vec::new();
                        for step in steps {
                            if let ArrayPathStep::Index {
                                index, index_rep, ..
                            } = step
                            {
                                self.verify_scalar(index)?;
                                let disp = match *self.step()? {
                                    Inst::StoreRsp {
                                        reg: Reg::Rax,
                                        disp,
                                        rep,
                                    } if rep.bytes() == index_rep.bytes() => disp,
                                    _ => return Err("mismatched TestVariant index store".into()),
                                };
                                self.reserve_temp(disp, index_rep.bytes())?;
                                idx_temps.push((disp, *index_rep));
                            }
                        }
                        self.verify_path_addr_r10(loc, owner_ty, steps, &idx_temps)?;
                    }
                    other => {
                        let tmp_off = self.verify_aggregate_init(other, input_ty, None, true)?;
                        match *self.step()? {
                            Inst::LeaRsp {
                                reg: Reg::R10,
                                disp,
                            } if disp == tmp_off => {}
                            _ => return Err("expected LEA R10 for TestVariant temporary".into()),
                        }
                    }
                }
                match *self.step()? {
                    Inst::LoadR10(lrep) if lrep == rep_load_norm(tag_rep) => {}
                    _ => return Err("mismatched Either tag load width".into()),
                }
                self.release_temps_to(mark);
                match *self.step()? {
                    Inst::MovEcxImm32(v) if v == *variant as u32 => {}
                    _ => return Err("mismatched Either variant ordinal in TestVariant".into()),
                }
                let expected_op = if *equal {
                    Comparison::Equal
                } else {
                    Comparison::Unequal
                };
                match *self.step()? {
                    Inst::CmpSetcc { op, signed: false } if op == expected_op => Ok(()),
                    _ => Err("mismatched comparison in TestVariant".into()),
                }
            }
            _ => Err("unexpected aggregate expression in scalar context".into()),
        }
    }

    fn verify_call(
        &mut self,
        callee_id: usize,
        args: &[ArrayExpr],
        sret_expected: Option<(Option<u32>, bool)>,
    ) -> Result<Option<u32>, String> {
        let callee = *self.fn_sigs.get(&callee_id).ok_or("unknown call target")?;
        if args.len() != callee.parameters.len() {
            return Err("call argument count mismatch".into());
        }
        self.callees.push(callee_id);

        let arg_mark = self.live_temps.len();
        enum ExpectedArg {
            Sret(Option<u32>, bool),
            Scalar { offset: u32, rep: IntRep },
            Aggregate { offset: u32, size: u32 },
        }
        let mut expected = Vec::new();
        if let Some((exp_sret, is_temp)) = sret_expected {
            expected.push(ExpectedArg::Sret(exp_sret, is_temp));
        }
        for (arg, param) in args.iter().zip(&callee.parameters) {
            let l = param.ty.layout()?;
            if l.size == 0 {
                self.verify_zero_sized(arg)?;
            } else if let Some(rep) = param.ty.scalar_rep() {
                self.verify_scalar(arg)?;
                let disp = match *self.step()? {
                    Inst::StoreRsp {
                        reg: Reg::Rax,
                        disp,
                        rep: wrep,
                    } if wrep.bytes() == rep.bytes() => disp,
                    _ => return Err("mismatched call scalar argument temp store".into()),
                };
                self.reserve_temp(disp, rep.bytes())?;
                expected.push(ExpectedArg::Scalar { offset: disp, rep });
            } else {
                let tmp_off = self.verify_aggregate_init(arg, &param.ty, None, true)?;
                expected.push(ExpectedArg::Aggregate {
                    offset: tmp_off,
                    size: l.size,
                });
            }
        }

        let regs = self.param_regs();
        let mut actual_sret: Option<(u32, bool)> = None;
        let mut arg_ranges: Vec<(u32, u32)> = Vec::new();

        for (i, item) in expected.iter().enumerate().skip(regs.len()) {
            let stack_off = self.shadow_space() + ((i - regs.len()) as u32) * 8;
            if stack_off + 8 > self.outgoing_area {
                return Err("outgoing stack argument exceeds outgoing area".into());
            }
            match *item {
                ExpectedArg::Scalar { offset, rep } => {
                    match *self.step()? {
                        Inst::LoadRsp {
                            reg: Reg::Rax,
                            disp,
                            rep: lrep,
                        } if disp == offset && lrep == rep_load_norm(rep) => {}
                        _ => return Err("mismatched outgoing stack scalar load".into()),
                    }
                    match *self.step()? {
                        Inst::StoreRsp {
                            reg: Reg::Rax,
                            disp,
                            rep: IntRep::U64,
                        } if disp == stack_off => {}
                        _ => return Err("mismatched outgoing stack scalar store".into()),
                    }
                }
                ExpectedArg::Aggregate { offset, size } => {
                    match *self.step()? {
                        Inst::LeaRsp {
                            reg: Reg::Rax,
                            disp,
                        } if disp == offset => {}
                        _ => return Err("mismatched outgoing stack aggregate LEA".into()),
                    }
                    match *self.step()? {
                        Inst::StoreRsp {
                            reg: Reg::Rax,
                            disp,
                            rep: IntRep::U64,
                        } if disp == stack_off => {}
                        _ => return Err("mismatched outgoing stack aggregate ptr store".into()),
                    }
                    arg_ranges.push((offset, offset + size));
                }
                ExpectedArg::Sret(..) => return Err("sret must be ABI slot 0 (register)".into()),
            }
        }

        for (i, item) in expected.iter().enumerate().take(regs.len()) {
            let target_reg = regs[i];
            match *item {
                ExpectedArg::Sret(exp, is_temp) => {
                    let disp = match *self.step()? {
                        Inst::LeaRsp { reg, disp } if reg == target_reg => disp,
                        _ => return Err("mismatched sret register LEA".into()),
                    };
                    let res_size = callee.result.layout()?.size;
                    if let Some(e) = exp {
                        if disp != e {
                            return Err("sret pointer disagrees with expected destination".into());
                        }
                        self.check_frame_bounds(disp, res_size)?;
                    } else if is_temp {
                        self.check_temp_disjoint(disp, res_size)?;
                    } else {
                        self.check_frame_bounds(disp, res_size)?;
                    }
                    actual_sret = Some((disp, exp.is_none() && is_temp));
                }
                ExpectedArg::Scalar { offset, rep } => match *self.step()? {
                    Inst::LoadRsp {
                        reg,
                        disp,
                        rep: lrep,
                    } if reg == target_reg && disp == offset && lrep == rep_load_norm(rep) => {}
                    _ => return Err("mismatched register scalar argument load".into()),
                },
                ExpectedArg::Aggregate { offset, size } => {
                    match *self.step()? {
                        Inst::LeaRsp { reg, disp } if reg == target_reg && disp == offset => {}
                        _ => return Err("mismatched register aggregate argument LEA".into()),
                    }
                    arg_ranges.push((offset, offset + size));
                }
            }
        }

        // Ensure the sret destination is disjoint from every aggregate argument region.
        if let Some((sret_off, _)) = actual_sret {
            let sret_end = sret_off + callee.result.layout()?.size;
            for &(a_start, a_end) in &arg_ranges {
                if sret_off < a_end && a_start < sret_end {
                    return Err("sret destination aliases call argument region".into());
                }
            }
        }

        let expected_target = *self
            .fn_offsets
            .get(&callee_id)
            .ok_or("missing callee offset")?;
        match *self.step()? {
            Inst::Call(rel_target) => {
                let abs_target = (self.fn_start as isize) + rel_target;
                if abs_target != expected_target as isize {
                    return Err("CALL target redirected away from verified callee".into());
                }
            }
            _ => return Err("expected CALL instruction".into()),
        }
        self.release_temps_to(arg_mark);
        if let Some((sret_off, reserve)) = actual_sret {
            if reserve {
                self.reserve_temp(sret_off, callee.result.layout()?.size)?;
            }
            return Ok(Some(sret_off));
        }
        Ok(None)
    }

    fn verify_base_addr_r10(&mut self, loc: VerifiedSlot) -> Result<(), String> {
        match loc {
            VerifiedSlot::LocalRegion { offset, .. } => match *self.step()? {
                Inst::LeaRsp {
                    reg: Reg::R10,
                    disp,
                } if disp == offset => Ok(()),
                _ => Err("mismatched base address LEA R10 for local region".into()),
            },
            VerifiedSlot::ParamPtr { offset, .. } => match *self.step()? {
                Inst::LoadRsp {
                    reg: Reg::R10,
                    disp,
                    rep: IntRep::U64,
                } if disp == offset => Ok(()),
                _ => Err("mismatched base address MOV R10 for parameter region".into()),
            },
            _ => Err("expected aggregate slot for base address".into()),
        }
    }

    fn verify_path_addr_r10(
        &mut self,
        owner_loc: VerifiedSlot,
        owner_ty: &NativeType,
        steps: &[ArrayPathStep],
        idx_temps: &[(u32, IntRep)],
    ) -> Result<(), String> {
        self.verify_base_addr_r10(owner_loc)?;
        let mut cur_ty = owner_ty;
        let mut cur_extent = owner_ty.layout()?.size;
        let mut idx_pos = 0usize;
        for step in steps {
            match step {
                ArrayPathStep::Index {
                    count, element_ty, ..
                } => {
                    let NativeType::Array {
                        count: decl_count,
                        element,
                    } = cur_ty
                    else {
                        return Err("Index step on non-array type".into());
                    };
                    if count != decl_count || element.as_ref() != element_ty {
                        return Err("Index step disagrees with array shape".into());
                    }
                    let el = element_ty.layout()?;
                    let stride = el.size;
                    let (t_off, t_rep) = idx_temps[idx_pos];
                    idx_pos += 1;
                    if stride > 0 {
                        // Checked address containment: count * stride <= cur_extent.
                        let n = u32::try_from(*count)
                            .map_err(|_| "index count exceeds native layout capacity")?;
                        let span = n.checked_mul(stride).ok_or("array address span overflow")?;
                        if span > cur_extent {
                            return Err("indexed element access escapes enclosing region".into());
                        }
                        match *self.step()? {
                            Inst::LoadRsp {
                                reg: Reg::Rax,
                                disp,
                                rep,
                            } if disp == t_off && rep == rep_load_norm(t_rep) => {}
                            _ => {
                                return Err("mismatched index reload for address calculation".into())
                            }
                        }
                        if stride > 1 {
                            match *self.step()? {
                                Inst::MovEcxImm32(s) if s == stride => {}
                                _ => {
                                    return Err(
                                        "decoded element stride disagrees with layout".into()
                                    )
                                }
                            }
                            match *self.step()? {
                                Inst::ImulRaxRcx => {}
                                _ => {
                                    return Err(
                                        "expected 64-bit IMUL RAX, RCX for index scaling".into()
                                    )
                                }
                            }
                        }
                        match *self.step()? {
                            Inst::AddR10Rax => {}
                            _ => return Err("expected ADD R10, RAX for indexed address".into()),
                        }
                    }
                    cur_ty = element_ty;
                    cur_extent = stride;
                }
                ArrayPathStep::Field {
                    variant,
                    field,
                    field_ty,
                    ..
                } => {
                    let cur_layout = cur_ty.layout()?;
                    let foff = cur_layout
                        .field_offset(*variant, *field)
                        .ok_or("unknown field in path address")?;
                    let fl = field_ty.layout()?;
                    if foff.checked_add(fl.size).is_none_or(|end| end > cur_extent) {
                        return Err("field access escapes enclosing composite region".into());
                    }
                    if foff > 0 {
                        match *self.step()? {
                            Inst::AddR10Imm(d) if d == foff => {}
                            _ => return Err("decoded field offset disagrees with layout".into()),
                        }
                    }
                    cur_ty = field_ty;
                    cur_extent = fl.size;
                }
            }
        }
        Ok(())
    }

    fn verify_copy_loop(&mut self, expected_len: u32) -> Result<(), String> {
        if expected_len == 0 {
            return Ok(());
        }
        match *self.step()? {
            Inst::MovEcxImm32(n) if n == expected_len => {}
            _ => {
                return Err(
                    "aggregate copy extent disagrees with independently computed layout".into(),
                )
            }
        }
        match *self.step()? {
            Inst::CopyLoop => Ok(()),
            _ => Err("expected verified bounded byte-copy loop".into()),
        }
    }

    fn verify_imm(&mut self, value: i128, rep: IntRep) -> Result<(), String> {
        if value >= 0 && value <= i128::from(u32::MAX) {
            match *self.step()? {
                Inst::MovImm32(v) if i128::from(v) == value => Ok(()),
                _ => Err("decoded 32-bit immediate disagrees with semantic constant".into()),
            }
        } else {
            let expected: u64 = if rep.signed() {
                (value as i64) as u64
            } else {
                value as u64
            };
            match *self.step()? {
                Inst::MovImm64(v) if v == expected => Ok(()),
                _ => Err("decoded 64-bit immediate disagrees with semantic constant".into()),
            }
        }
    }

    fn verify_epilogue(&mut self, f: &ArrayFunction) -> Result<(), String> {
        let ep = self.cur_pos()?;
        if let Some(target) = self.epilogue_pos {
            if target != ep {
                return Err("epilogue offset disagrees with return jumps".into());
            }
        }
        if f.result.is_aggregate() && f.result.layout()?.size > 0 && !self.sret_initialized {
            return Err("aggregate result region not initialized on returning edge".into());
        }
        let frame_size = self.frame_size;
        if frame_size > 0 {
            match *self.step()? {
                Inst::AddRsp(amt) if amt == frame_size => {}
                _ => return Err("mismatched ADD RSP in function epilogue".into()),
            }
        }
        match *self.step()? {
            Inst::Ret => {}
            _ => return Err("missing RET in function epilogue".into()),
        }
        if self.idx != self.insts.len() {
            return Err("unverified trailing bytes in decoded array function".into());
        }
        Ok(())
    }
}

fn rep_load_norm(rep: IntRep) -> IntRep {
    match rep {
        IntRep::I64 => IntRep::U64,
        other => other,
    }
}

fn required_outgoing_area(
    f: &ArrayFunction,
    windows: bool,
    fn_sigs: &HashMap<usize, &ArrayFunction>,
) -> Result<(bool, u32), String> {
    let reg_count = if windows { 4 } else { 6 };
    let shadow: u32 = if windows { 32 } else { 0 };
    let mut has_call = false;
    let mut max_stack = 0u32;

    fn visit_block(
        b: &ArrayBlock,
        reg_count: usize,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
        has_call: &mut bool,
        max_stack: &mut u32,
    ) -> Result<(), String> {
        for s in &b.stmts {
            match s {
                ArrayStmt::Bind { value, .. } | ArrayStmt::SetWhole { value, .. } => {
                    visit_expr(value, reg_count, fn_sigs, has_call, max_stack)?;
                }
                ArrayStmt::SetPath { steps, value, .. } => {
                    for st in steps {
                        if let ArrayPathStep::Index { index, .. } = st {
                            visit_expr(index, reg_count, fn_sigs, has_call, max_stack)?;
                        }
                    }
                    visit_expr(value, reg_count, fn_sigs, has_call, max_stack)?;
                }
                ArrayStmt::Branch {
                    condition, yes, no, ..
                } => {
                    visit_expr(condition, reg_count, fn_sigs, has_call, max_stack)?;
                    visit_block(yes, reg_count, fn_sigs, has_call, max_stack)?;
                    visit_block(no, reg_count, fn_sigs, has_call, max_stack)?;
                }
                ArrayStmt::Loop {
                    condition, body, ..
                } => {
                    visit_expr(condition, reg_count, fn_sigs, has_call, max_stack)?;
                    visit_block(body, reg_count, fn_sigs, has_call, max_stack)?;
                }
            }
        }
        if let ArrayExit::Return(e) = &b.exit {
            visit_expr(e, reg_count, fn_sigs, has_call, max_stack)?;
        }
        Ok(())
    }

    fn visit_expr(
        e: &ArrayExpr,
        reg_count: usize,
        fn_sigs: &HashMap<usize, &ArrayFunction>,
        has_call: &mut bool,
        max_stack: &mut u32,
    ) -> Result<(), String> {
        match e {
            ArrayExpr::Negate { operand, .. } => {
                visit_expr(operand, reg_count, fn_sigs, has_call, max_stack)?;
            }
            ArrayExpr::Binary { left, right, .. } | ArrayExpr::Compare { left, right, .. } => {
                visit_expr(left, reg_count, fn_sigs, has_call, max_stack)?;
                visit_expr(right, reg_count, fn_sigs, has_call, max_stack)?;
            }
            ArrayExpr::Call { callee, args, .. } => {
                *has_call = true;
                let sig = *fn_sigs.get(callee).ok_or("unknown callee")?;
                let rl = sig.result.layout()?;
                let mut slots = usize::from(sig.result.is_aggregate() && rl.size > 0);
                for p in &sig.parameters {
                    if p.ty.layout()?.size > 0 {
                        slots += 1;
                    }
                }
                *max_stack = (*max_stack).max(slots.saturating_sub(reg_count) as u32);
                for a in args {
                    visit_expr(a, reg_count, fn_sigs, has_call, max_stack)?;
                }
            }
            ArrayExpr::ArrayLit { items, .. } => {
                for item in items {
                    visit_expr(item, reg_count, fn_sigs, has_call, max_stack)?;
                }
            }
            ArrayExpr::Build { fields, .. } => {
                for (_, v) in fields {
                    visit_expr(v, reg_count, fn_sigs, has_call, max_stack)?;
                }
            }
            ArrayExpr::ReadPath { steps, .. } => {
                for st in steps {
                    if let ArrayPathStep::Index { index, .. } = st {
                        visit_expr(index, reg_count, fn_sigs, has_call, max_stack)?;
                    }
                }
            }
            ArrayExpr::PathLength { indices, .. } => {
                for idx in indices {
                    visit_expr(idx, reg_count, fn_sigs, has_call, max_stack)?;
                }
            }
            ArrayExpr::TestVariant { input, .. } => {
                visit_expr(input, reg_count, fn_sigs, has_call, max_stack)?;
            }
            ArrayExpr::Constant { .. } | ArrayExpr::Bool(_) | ArrayExpr::Local { .. } => {}
        }
        Ok(())
    }

    visit_block(&f.body, reg_count, fn_sigs, &mut has_call, &mut max_stack)?;
    if has_call {
        let area = shadow
            .checked_add(max_stack.checked_mul(8).ok_or("outgoing area overflow")?)
            .ok_or_else(|| "outgoing area overflow".to_owned())?;
        Ok((true, area))
    } else {
        Ok((false, 0))
    }
}

/// Independently decode and verify every function in the executable's code section
/// against the verified `ArrayNativeProgram`.
pub(crate) fn verify_module(
    code: &[u8],
    layouts: &[FunctionLayout],
    verified: &VerifiedArrayProgram,
    windows: bool,
) -> Result<(), String> {
    let program = &verified.program;
    if code.len() < 6 || code.len() > MAX_CODE_SIZE {
        return Err("array machine code length out of bounds".into());
    }
    if layouts.len() != program.functions.len() || layouts.is_empty() {
        return Err("function layout count disagrees with array program".into());
    }

    let mut fn_sigs = HashMap::new();
    let mut fn_offsets = HashMap::new();
    let mut frame_sizes = HashMap::new();
    let mut cursor = 0usize;
    for (layout, func) in layouts.iter().zip(&program.functions) {
        if layout.id != func.id {
            return Err("function layout order or ID disagrees with array program".into());
        }
        if layout.offset as usize != cursor || layout.size == 0 {
            return Err("non-contiguous or empty function layout in array module".into());
        }
        let end = cursor
            .checked_add(layout.size as usize)
            .filter(|&e| e <= code.len())
            .ok_or("function layout exceeds code section")?;
        if layout.frame_size > MAX_FRAME_BYTES
            || (layout.frame_size != 0 && layout.frame_size % 16 != 8)
        {
            return Err("invalid stack frame alignment or capacity".into());
        }
        fn_sigs.insert(func.id, func);
        fn_offsets.insert(func.id, cursor);
        frame_sizes.insert(func.id, layout.frame_size);
        cursor = end;
    }
    if cursor != code.len() {
        return Err("unverified trailing code bytes in array module".into());
    }
    if layouts[0].id != program.entry {
        return Err("entry function must be placed at offset 0".into());
    }

    let mut call_edges: HashMap<usize, Vec<usize>> = HashMap::new();
    for (layout, func) in layouts.iter().zip(&program.functions) {
        let start = layout.offset as usize;
        let end = start + layout.size as usize;
        let (insts, pos_to_idx) = decode_function(&code[start..end], windows)?;
        // Every intra-function branch must land on a decoded instruction boundary.
        for (_, inst) in &insts {
            if let Inst::TestEaxJz(t) | Inst::Jmp(t) = *inst {
                if t < 0 || !pos_to_idx.contains_key(&(t as usize)) {
                    return Err("branch target splits an instruction or escapes function".into());
                }
            }
        }
        let (has_call, outgoing_area) = required_outgoing_area(func, windows, &fn_sigs)?;
        if outgoing_area > layout.frame_size {
            return Err("required outgoing argument area exceeds verified stack frame".into());
        }
        if has_call && layout.frame_size == 0 {
            return Err(
                "calling function with zero frame violates 16-byte ABI stack alignment".into(),
            );
        }
        let mut verifier = FnVerifier {
            windows,
            fn_sigs: &fn_sigs,
            fn_offsets: &fn_offsets,
            insts,
            fn_start: start,
            fn_end: end,
            frame_size: layout.frame_size,
            outgoing_area,
            idx: 0,
            steps: 0,
            sret_slot: None,
            sret_initialized: false,
            slots: HashMap::new(),
            binding_ranges: Vec::new(),
            live_temps: Vec::new(),
            epilogue_pos: None,
            loop_stack: Vec::new(),
            callees: Vec::new(),
        };
        verifier.verify_prologue(func)?;
        verifier.verify_block(&func.body, &func.result)?;
        verifier.verify_epilogue(func)?;
        call_edges.insert(func.id, verifier.callees);
    }

    // Independently check acyclicity, max call depth (<= 64 frames, entry = frame 1),
    // and cumulative call-chain stack consumption across all functions.
    let mut active = HashSet::new();
    let mut memo = HashMap::new();
    let entry_stub = if windows { 88 } else { 96 };
    let (entry_bytes, entry_frames) = check_stack(
        program.entry,
        &frame_sizes,
        &call_edges,
        &mut active,
        &mut memo,
    )?;
    if entry_frames > 64 {
        return Err("decoded call chain exceeds 64-frame limit".into());
    }
    for func in &program.functions {
        let (_, frames) = check_stack(func.id, &frame_sizes, &call_edges, &mut active, &mut memo)?;
        if frames > 64 {
            return Err("decoded call chain exceeds 64-frame limit".into());
        }
    }
    let total = entry_bytes
        .checked_add(entry_stub + 8)
        .ok_or("cumulative stack calculation overflow")?;
    if total > MAX_CUMULATIVE_STACK {
        return Err("decoded call-chain stack exceeds 262232-byte budget".into());
    }
    Ok(())
}

/// Compute `(max_cumulative_stack_bytes, max_call_chain_frames)` for `id`,
/// counting `id` itself as 1 frame. Memoizing both values ensures a shared callee
/// reached via a shorter path cannot mask a deeper path exceeding 64 frames.
fn check_stack(
    id: usize,
    frames: &HashMap<usize, u32>,
    edges: &HashMap<usize, Vec<usize>>,
    active: &mut HashSet<usize>,
    memo: &mut HashMap<usize, (u32, usize)>,
) -> Result<(u32, usize), String> {
    if !active.insert(id) {
        return Err("cyclic decoded call graph".into());
    }
    if let Some(&v) = memo.get(&id) {
        active.remove(&id);
        return Ok(v);
    }
    let own = *frames.get(&id).ok_or("missing function frame")?;
    let mut child_max_bytes = 0u32;
    let mut child_max_frames = 0usize;
    if let Some(callees) = edges.get(&id) {
        for &c in callees {
            let (sub_bytes, sub_frames) = check_stack(c, frames, edges, active, memo)?;
            let with_ret = sub_bytes
                .checked_add(8)
                .ok_or("cumulative stack overflow")?;
            child_max_bytes = child_max_bytes.max(with_ret);
            child_max_frames = child_max_frames.max(sub_frames);
        }
    }
    active.remove(&id);
    let total_bytes = own
        .checked_add(child_max_bytes)
        .ok_or("cumulative stack overflow")?;
    let total_frames = child_max_frames
        .checked_add(1)
        .ok_or("call depth overflow")?;
    if total_frames > 64 {
        return Err("decoded call chain exceeds 64-frame limit".into());
    }
    memo.insert(id, (total_bytes, total_frames));
    Ok((total_bytes, total_frames))
}

pub(crate) fn program_has_loops(program: &ArrayNativeProgram) -> bool {
    fn block_has_loop(b: &ArrayBlock) -> bool {
        b.stmts.iter().any(|s| match s {
            ArrayStmt::Loop { .. } => true,
            ArrayStmt::Branch { yes, no, .. } => block_has_loop(yes) || block_has_loop(no),
            _ => false,
        })
    }
    program.functions.iter().any(|f| block_has_loop(&f.body))
}

/// Entry point used by `council::inscription` for `PublicFormat::Arrays` (`A1`) artifacts.
pub(crate) fn replay_array_machine(
    code: &[u8],
    proof: &[u8],
    windows: bool,
    result: EntryResult,
) -> Result<VerifiedArrayProgram, String> {
    if result != EntryResult::Unclaimed {
        return Err("native array artifacts require unclaimed entry behavior in header".into());
    }
    let parsed = crate::council::inscription::parse_machine_proof(proof)?;
    let verified = verify_subject(
        parsed.semantic_subject,
        parsed.source_digest,
        parsed.semantic_digest,
    )?;
    verify_module(code, &parsed.layouts, &verified, windows)?;
    Ok(verified)
}

#[cfg(test)]
mod tests {
    use super::check_stack;
    use std::collections::{HashMap, HashSet};

    #[test]
    fn shared_callee_memoization_preserves_longest_call_chain_depth() {
        // Build a call graph where node 0 calls shared leaf `leaf` directly (depth 2)
        // AND calls a long chain 0 -> 1 -> ... -> leaf.
        let build = |chain_len: usize| {
            let mut frames = HashMap::new();
            let mut edges = HashMap::new();
            let leaf = chain_len;
            for i in 0..=leaf {
                frames.insert(i, 24u32);
            }
            // Visit `leaf` FIRST on the short path from 0, then the long path 0 -> 1 -> ... -> leaf.
            edges.insert(0, vec![leaf, 1]);
            for i in 1..leaf {
                edges.insert(i, vec![i + 1]);
            }
            edges.insert(leaf, vec![]);
            (frames, edges)
        };

        // 64 total frames (0..=63): accepted.
        let (frames_ok, edges_ok) = build(63);
        let mut active = HashSet::new();
        let mut memo = HashMap::new();
        let (_, depth_ok) = check_stack(0, &frames_ok, &edges_ok, &mut active, &mut memo).unwrap();
        assert_eq!(depth_ok, 64);

        // 65 total frames (0..=64) reaching shared `leaf` previously memoized via short path: rejected!
        let (frames_bad, edges_bad) = build(64);
        let mut active = HashSet::new();
        let mut memo = HashMap::new();
        let err = check_stack(0, &frames_bad, &edges_bad, &mut active, &mut memo).unwrap_err();
        assert!(err.contains("64-frame"));
    }
}
