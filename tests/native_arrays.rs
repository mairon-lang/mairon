//! End-to-end native execution, standalone verification, capacity/scaling,
//! cross-module, and adversarial mutation regressions for fixed-length arrays.
mod common;

use sha2::{Digest, Sha256};
use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

fn temp_dir(label: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "mairon-native-arrays-{label}-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn forge_bin() -> &'static str {
    env!("CARGO_BIN_EXE_forge")
}

/// Nonexistent path passed via `MAIRON_Z3` to prove standalone verification never
/// invokes Z3 (`src/solver.rs` rejects any runtime `MAIRON_Z3` override before
/// touching the compiled-in trusted Z3 binary).
fn unavailable_z3_path() -> PathBuf {
    std::env::temp_dir().join("mairon-unavailable-z3-for-standalone-verify")
}

fn assert_machine_records(
    bytes: &[u8],
    standalone: &serde_json::Value,
    bound: &serde_json::Value,
    manifest: &serde_json::Value,
    array_project: bool,
) {
    assert_eq!(
        standalone["artifact_sha256"],
        format!("{:x}", Sha256::digest(bytes))
    );
    assert_eq!(
        standalone["verification_coverage"]["source_correspondence"],
        false
    );
    assert!(standalone.get("source_correspondence").is_none());
    let mut expected = standalone.clone();
    if array_project {
        assert_eq!(
            standalone["function_correspondence"],
            "universal-symbolic-v12"
        );
        expected["source_correspondence"] = "resolved-public-array-project-v1".into();
    } else {
        expected["source_correspondence"] = "resolved-public-project-v2".into();
        assert_eq!(
            bound["interval_evidence"]["rule"],
            "bounded-integer-interval-v1"
        );
        expected["interval_evidence"] = bound["interval_evidence"].clone();
    }
    expected["verification_coverage"]["source_correspondence"] = true.into();
    expected["source_sha256"] = manifest[0]["sha256"].clone();
    expected["source_modules"] = manifest.clone();
    assert_eq!(bound, &expected);
}

/// Build a single-module Mairon array program, execute the native binary,
/// assert its stdout equals `expected`, verify standalone `forge verify` (with
/// NO source file and NO Z3), and verify `forge verify --source`.
fn build_run_and_verify(label: &str, source: &str, expected: &str) -> (Vec<u8>, serde_json::Value) {
    let dir = temp_dir(label);
    let mai = dir.join("main.mai");
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    fs::write(&mai, source).unwrap();

    let build = Command::new(forge_bin())
        .args(["--json", "build"])
        .arg(&mai)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{label}: build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let build_json: serde_json::Value = serde_json::from_slice(&build.stdout).unwrap();
    assert_eq!(build_json["validation_boundary"], "x86-64-public-machine");
    assert!(
        build_json.get("constant_evaluation").is_none(),
        "{label}: array program must not fall back to constant evaluation"
    );

    let run = Command::new(&exe).output().unwrap();
    assert!(
        run.status.success(),
        "{label}: execution failed with status {:?}",
        run.status
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        expected,
        "{label}: unexpected native execution output"
    );

    let verify_src = Command::new(forge_bin())
        .env("MAIRON_Z3", unavailable_z3_path())
        .args(["--json", "verify"])
        .arg(&exe)
        .arg("--source")
        .arg(&mai)
        .output()
        .unwrap();
    assert!(
        verify_src.status.success(),
        "{label}: verify --source failed:\n{}",
        String::from_utf8_lossy(&verify_src.stderr)
    );
    let src_json: serde_json::Value = serde_json::from_slice(&verify_src.stdout).unwrap();
    assert_eq!(
        src_json["function_correspondence"],
        "universal-symbolic-v12"
    );
    assert_eq!(
        src_json["verification_coverage"]["source_correspondence"],
        true
    );

    let manifest = serde_json::json!([{
        "path": mai.canonicalize().unwrap(),
        "sha256": format!("{:x}", Sha256::digest(source)),
        "start": 0, "imports": {}
    }]);
    // Standalone verification must succeed without original source files or Z3.
    assert!(mai.exists());
    fs::remove_file(&mai).unwrap();
    assert!(!mai.exists());
    let verify_standalone = Command::new(forge_bin())
        .env("MAIRON_Z3", unavailable_z3_path())
        .env_remove("FORGE_TRUSTED_Z3")
        .env_remove("FORGE_TRUSTED_Z3_SHA256")
        .args(["--json", "verify"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        verify_standalone.status.success(),
        "{label}: standalone verify failed:\n{}",
        String::from_utf8_lossy(&verify_standalone.stderr)
    );
    let standalone_json: serde_json::Value =
        serde_json::from_slice(&verify_standalone.stdout).unwrap();
    assert_eq!(
        standalone_json["function_correspondence"],
        "universal-symbolic-v12"
    );

    let bytes = fs::read(&exe).unwrap();
    assert_machine_records(&bytes, &standalone_json, &src_json, &manifest, true);
    let _ = fs::remove_dir_all(&dir);
    (bytes, standalone_json)
}

fn verify_bytes(bytes: &[u8]) -> std::process::Output {
    let dir = temp_dir("mut");
    let exe = dir.join(format!("mutated{}", std::env::consts::EXE_SUFFIX));
    fs::write(&exe, bytes).unwrap();
    let out = Command::new(forge_bin())
        .env("MAIRON_Z3", unavailable_z3_path())
        .env_remove("FORGE_TRUSTED_Z3")
        .env_remove("FORGE_TRUSTED_Z3_SHA256")
        .args(["--json", "verify"])
        .arg(&exe)
        .output()
        .unwrap();
    let _ = fs::remove_dir_all(&dir);
    out
}

/// Recompute the Inscription SHA-256 footer after mutating image or proof bytes,
/// so rejection demonstrates semantic or machine-correspondence failure rather
/// than a stale checksum.
fn resign_inscription(image: &mut [u8]) {
    let len = image.len();
    let digest = Sha256::digest(&image[..len - 32]);
    image[len - 32..].copy_from_slice(&digest);
}

/// Extract `(leaf_offset, leaf_size, proof_start, proof_end)` from a valid inscribed binary.
fn locate_parts(image: &[u8]) -> (usize, usize, usize, usize) {
    let base = image.len() - 64;
    let footer = &image[base..];
    let windows = footer[12] == 1;
    let orig_len = u64::from_le_bytes(footer[24..32].try_into().unwrap()) as usize;
    let proof_start = orig_len.next_multiple_of(4096);
    let (leaf, field) = if windows { (1024, 0x1b8) } else { (8192, 208) };
    let leaf_size = u32::from_le_bytes(image[field..field + 4].try_into().unwrap()) as usize;
    (leaf, leaf_size, proof_start, base)
}

/// Rebuild a MachineProof inside an inscribed image with mutated `layouts` or `subject`,
/// updating `semantic_digest`, `layout_len`, and the Inscription SHA-256 footer.
fn rebuild_with_mutated_proof(
    original: &[u8],
    new_layouts_json: Option<Vec<u8>>,
    new_subject: Option<Vec<u8>>,
) -> Vec<u8> {
    let (_, _, proof_start, base) = locate_parts(original);
    let proof = &original[proof_start..base];
    let source_digest = &proof[0..32];
    let old_layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    let old_layout = &proof[68..68 + old_layout_len];
    let old_subject = &proof[68 + old_layout_len..];

    let layout_bytes = new_layouts_json.unwrap_or_else(|| old_layout.to_vec());
    let subject_bytes = new_subject.unwrap_or_else(|| old_subject.to_vec());

    let mut sem_hash = Sha256::new();
    sem_hash.update(b"mairon-semantic-program-v14");
    sem_hash.update(&subject_bytes);
    let sem_digest = sem_hash.finalize();

    let mut out = original[..proof_start].to_vec();
    out.extend_from_slice(source_digest);
    out.extend_from_slice(&sem_digest);
    out.extend_from_slice(&(layout_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&layout_bytes);
    out.extend_from_slice(&subject_bytes);
    out.extend_from_slice(&original[base..]);
    resign_inscription(&mut out);
    out
}

fn build_multi_module(label: &str, files: &[(&str, &str)], entry: &str, expected: &str) -> Vec<u8> {
    let dir = temp_dir(label);
    for (name, content) in files {
        fs::write(dir.join(name), content).unwrap();
        let parsed = Command::new(forge_bin())
            .arg("parse")
            .arg(dir.join(name))
            .output()
            .unwrap();
        assert!(
            parsed.status.success(),
            "{label} {name}: {}",
            String::from_utf8_lossy(&parsed.stderr)
        );
    }
    let mai = dir.join(entry);
    let check = Command::new(forge_bin())
        .args(["--json", "check"])
        .arg(&mai)
        .output()
        .unwrap();
    assert!(
        check.status.success(),
        "{label}: {}",
        String::from_utf8_lossy(&check.stderr)
    );
    let receipt: serde_json::Value = serde_json::from_slice(&check.stdout).unwrap();
    assert_eq!(receipt["modules"].as_array().unwrap().len(), files.len());
    let exe = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));

    let build = Command::new(forge_bin())
        .args(["--json", "build"])
        .arg(&mai)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{label}: multi-module build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&exe).output().unwrap();
    assert!(run.status.success());
    assert_eq!(run.stdout, format!("{expected}\n").as_bytes());

    let v_src = Command::new(forge_bin())
        .env("MAIRON_Z3", unavailable_z3_path())
        .args(["--json", "verify"])
        .arg(&exe)
        .arg("--source")
        .arg(&mai)
        .output()
        .unwrap();
    assert!(
        v_src.status.success(),
        "{label}: multi-module verify --source failed:\n{}",
        String::from_utf8_lossy(&v_src.stderr)
    );

    // Standalone verification without source or Z3.
    for (name, _) in files {
        let p = dir.join(name);
        assert!(
            p.exists(),
            "{label}: source file {name} missing before removal"
        );
        fs::remove_file(&p).unwrap();
        assert!(
            !p.exists(),
            "{label}: source file {name} still exists after removal"
        );
    }
    let v_std = Command::new(forge_bin())
        .env("MAIRON_Z3", unavailable_z3_path())
        .env_remove("FORGE_TRUSTED_Z3")
        .env_remove("FORGE_TRUSTED_Z3_SHA256")
        .args(["--json", "verify"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        v_std.status.success(),
        "{label}: multi-module standalone verify failed:\n{}",
        String::from_utf8_lossy(&v_std.stderr)
    );
    let bytes = fs::read(&exe).unwrap();
    assert_machine_records(
        &bytes,
        &serde_json::from_slice(&v_std.stdout).unwrap(),
        &serde_json::from_slice(&v_src.stdout).unwrap(),
        &receipt["modules"],
        receipt["schema"] == "forge.array-check.v1",
    );
    let _ = fs::remove_dir_all(&dir);
    bytes
}

#[test]
fn array_source_binding_requires_the_complete_project_and_matching_evidence_family() {
    let main = "import lib function main()->natural{bind xs to lib.get() return xs.length}";
    let lib = "export function get()->Array<bool,2>{return [false,true]}";
    let image = build_multi_module(
        "source-binding",
        &[("main.mai", main), ("lib.mai", lib)],
        "main.mai",
        "2",
    );
    let dir = temp_dir("source-mismatch");
    let entry = dir.join("main.mai");
    let artifact = dir.join("program");
    fs::write(&artifact, &image).unwrap();
    fs::write(dir.join("lib.mai"), lib).unwrap();
    fs::write(dir.join("other.mai"), lib).unwrap();
    let reject = |text: &str, reason: &str| {
        fs::write(&entry, text).unwrap();
        let out = Command::new(forge_bin())
            .env("MAIRON_Z3", unavailable_z3_path())
            .args(["--json", "verify"])
            .arg(&artifact)
            .arg("--source")
            .arg(&entry)
            .output()
            .unwrap();
        assert!(!out.status.success());
        let error: serde_json::Value = serde_json::from_slice(&out.stderr).unwrap();
        assert_eq!(error["message"], reason);
    };
    let mismatch = "source snapshot differs from the recorded array artifact binding";
    reject("function main()->natural{bind a to [1] return 2}", mismatch);
    reject(&format!("// changed\n{main}"), mismatch);
    reject(&main.replace("lib", "other"), mismatch);
    fs::write(dir.join("lib.mai"), lib.replace("false", "true")).unwrap();
    reject(main, mismatch);
    fs::write(dir.join("lib.mai"), lib).unwrap();

    fs::remove_file(&artifact).unwrap();
    let scalar = dir.join("scalar.mai");
    fs::write(&scalar, "function main()->natural{return 2}").unwrap();
    assert!(Command::new(forge_bin())
        .arg("build")
        .arg(&scalar)
        .arg("-o")
        .arg(&artifact)
        .output()
        .unwrap()
        .status
        .success());
    reject(
        main,
        "array source requires native array Inscription evidence",
    );

    fs::write(&artifact, &image[..32]).unwrap();
    reject(main, "missing Inscription");
    fs::write(&artifact, vec![0; (1 << 20) + 1]).unwrap();
    reject(main, "inscribed image exceeds validation limit");
    let mut invalid = image;
    *invalid.last_mut().unwrap() ^= 1;
    fs::write(&artifact, invalid).unwrap();
    reject(main, "Inscription digest mismatch");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn length_selections_preserve_receiver_types_and_versions() {
    let identity = "function identity<T>(value:T)->T{return value}";
    for (label, body, expected) in [
        ("receiver-substitution", "type N=natural where itself<=99
            bundle R{length:N}
            function get<T>(x:T)->natural{return x.length}
            function main()->natural{
                bind a to [true,false] bind r to R{length:7}
                return get(r)*10+get(a)
            }", "72"),
        ("signed-flag", "bundle Box<T>{length:T}
            function main()->integer{
                bind s to Box<integer>{length:-35}
                bind flags to [Box<bool>{length:true}]
                if identity(flags[0].length){return identity(identity(s.length))}
                return 4
            }", "-35"),
        ("array-field", "bundle Row{length:Array<natural,2> values:Array<bool,3>}
            function main()->natural{
                start r at Row{length:[7,4] values:[true,false,true]}
                bind records to [r]
                set r.length[0] to identity(9)
                return identity(r.length[0])+10*r.length.length+100*records[0].length.length+1000*r.values.length
            }", "3229"),
        ("array-substitution", "type N=natural where itself<=99
            bundle Box<T>{length:T}
            function get<T>(b:Box<T>)->T{return b.length}
            function main()->natural{
                bind r to Box<Array<N,2>>{length:[8,5]}
                bind values:Array<N,2> to get(r)
                return identity(values[1])+identity(r.length.length)
            }", "7"),
        ("nominal-field", "type Score=natural where itself<=99
            bundle Item{value:Score} bundle Box<T>{length:T}
            function same<T>(a:T,b:T)->T{return a}
            function main()->natural{
                bind r to Box<Item>{length:Item{value:13}}
                bind v:Item to same(r.length,Item{value:4})
                bind a to [v.value]
                return a[0]
            }", "13"),
        ("refined-field", "type Score=natural where itself<=99
            bundle Record{length:Score}
            function same<T>(a:T,b:T)->T{return a}
            function main()->natural{
                bind r to Record{length:13}
                bind n:Score to 4
                bind a to [r.length,n]
                return same(identity(r.length),n)+a[1]
            }", "17"),
        ("indexed-replacement", "bundle R{length:integer}
            function main()->integer{
                start a at [R{length:-9}]
                bind s to a
                set a[0].length to identity(-11)
                return identity(a[0].length)+s[0].length
            }", "-20"),
        ("guarded-payload", "type N=natural where itself<=99
            either E{length{length:Array<N,2>} Empty}
            function take<T>(n:T,e:E)->natural{
                if e==E.length{return e.length[1]+e.length.length}
                return 0
            }
            function main()->natural{return take(true,E.length{length:[6,31]})}", "33"),
        ("empty-alternative", "either E{length Empty}
            function make<T>(n:T)->E{return E.length}
            function main()->natural{
                bind a to [18] bind e to make(true)
                if e==E.length{return identity(a[0])}
                return 0
            }", "18"),
        ("generic-alternative", "type N=natural where itself<=99
            either E<T>{length{length:T} Empty}
            function main()->natural{
                bind a to [3] bind e to E<N>.length{length:13}
                if e==E<N>.length{return identity(e.length)}
                return 0
            }", "13"),
    ] {
        let source = format!("{identity}\n{body}");
        build_multi_module(label, &[("main.mai", &source)], "main.mai", expected);
    }
    let indexed = "bundle R{length:natural}
        function main()->natural{bind a to [R{length:7}] return a[0].length}";
    build_multi_module("indexed-field", &[("main.mai", indexed)], "main.mai", "7");
}

#[test]
fn imported_arrays_preserve_local_generic_field_selection() {
    let local = "bundle R{length:natural} function id<T>(v:T)->T{return v}
        export function read()->natural{bind r to R{length:7} return id(r.length)}";
    let table = "export function count()->natural{bind a to [8,4,9] return a.length}";
    for imports in ["import local import table", "import table import local"] {
        let main =
            format!("{imports} function main()->natural{{return local.read()+table.count()}}");
        build_multi_module(
            "imported-length-field",
            &[
                ("main.mai", &main),
                ("local.mai", local),
                ("table.mai", table),
            ],
            "main.mai",
            "10",
        );
    }
}

fn array_subject(image: &[u8]) -> (&[u8], &str) {
    let (_, _, start, end) = locate_parts(image);
    let proof = &image[start..end];
    let layout = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    let subject = &proof[68 + layout..];
    let evidence = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
    let (prefix, body) = subject.split_at(6 + evidence);
    (prefix, std::str::from_utf8(body).unwrap())
}

fn reject_native_edit(image: &[u8], pointer: &str, replacement: serde_json::Value, reason: &str) {
    let (prefix, program) = array_subject(image);
    let mut wanted: serde_json::Value = serde_json::from_str(program).unwrap();
    let slot = wanted
        .pointer_mut(pointer)
        .unwrap_or_else(|| panic!("{pointer}"));
    assert_ne!(*slot, replacement, "{pointer}");
    let original = slot.to_string();
    *slot = replacement;
    let changed = slot.to_string();
    // Preserve canonical member order and verify that only the requested leaf changed.
    let edited = program
        .match_indices(&original)
        .find_map(|(i, token)| {
            let mut candidate = program.to_owned();
            candidate.replace_range(i..i + token.len(), &changed);
            (serde_json::from_str::<serde_json::Value>(&candidate).ok()? == wanted)
                .then_some(candidate)
        })
        .unwrap_or_else(|| panic!("no isolated edit at {pointer}"));
    let subject = [prefix, edited.as_bytes()].concat();
    let rejected = verify_bytes(&rebuild_with_mutated_proof(image, None, Some(subject)));
    assert_eq!(rejected.status.code(), Some(1));
    let message = String::from_utf8_lossy(&rejected.stderr);
    assert!(message.contains(reason), "{pointer} {message}");
}

fn returned_program(label: &str, source: &str, expected: &str) -> serde_json::Value {
    let image = build_multi_module(label, &[("main.mai", source)], "main.mai", expected);
    serde_json::from_str(array_subject(&image).1).unwrap()
}

const ALLOCATION: &str = "bundle Allocation {
    available:natural
    allocated:natural
} where itself.available + itself.allocated == 100

function make()->Allocation {
    return Allocation {
        available:70
        allocated:30
    }
}

function main()->natural {
    bind values to [1]
    bind allocation to make()

    return allocation.available + allocation.allocated
}";

const ALLOCATIONS: &str = "type Total=natural where itself==100
    bundle P{x:natural y:natural} where itself.x+itself.y==100
    function make(flag:bool)->P {
        if flag{return P{x:70 y:30}}
        return P{x:20 y:80}
    }";

#[test]
fn bundle_loop_sweep_is_local_to_the_written_array_version() {
    let source = "type N=natural where itself<=9
        type Bit=natural where itself<=1
        bundle Table{left:Array<N,2> right:Array<N,2>}
        function last()->Bit{
            start t at Table{left:[9,9] right:[8,8]}
            bind old to t
            start i at 0
            while i<2 {set t.left[i] to i set i to i+1}
            return t.left[1]
        }
        function main()->natural{return last()}";
    let (image, _) = build_run_and_verify("bundle-sweep", source, "1");
    let native: serde_json::Value = serde_json::from_str(array_subject(&image).1).unwrap();
    let functions = native["functions"].as_array().unwrap();
    let index = functions
        .iter()
        .position(|f| f["id"] == source.find("last(").unwrap())
        .unwrap();
    let stmts = &functions[index]["body"]["stmts"];
    let read = format!("/functions/{index}/body/exit/Return/ReadPath");
    reject_native_edit(
        &image,
        &format!("{read}/steps/0/Field/field"),
        stmts[0]["Bind"]["ty"]["Bundle"]["fields"][1][0].clone(),
        "Bundle field step disagrees",
    );
    reject_native_edit(
        &image,
        &format!("{read}/binding"),
        stmts[1]["Bind"]["binding"].clone(),
        "record ReadPath owner or version",
    );
    reject_native_edit(
        &image,
        &format!("{read}/version"),
        stmts[0]["Bind"]["version"].clone(),
        "record ReadPath owner or version",
    );
    let dir = temp_dir("bundle-sweep-path");
    let file = dir.join("main.mai");
    for wrong in ["old.left[1]", "t.right[1]"] {
        fs::write(&file, source.replace("t.left[1]", wrong)).unwrap();
        let out = Command::new(forge_bin())
            .arg("check")
            .arg(&file)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{wrong}");
        let message = String::from_utf8_lossy(&out.stderr);
        assert!(message.contains("return"), "{message}");
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn bundle_loop_transfers_preserve_snapshots_and_sibling_fields() {
    let source = "type N=natural where itself<=9
        bundle Pair{x:N y:N}where itself.x+itself.y==9
        bundle Frame{data:Array<N,2> slot:N count:natural sample:N}
        function flip(p:Pair)->Pair{return Pair{x:p.y y:p.x}}
        function run(n:N)->natural{
            start p at Pair{x:2 y:7}
            start q at Pair{x:1 y:8}
            start a at Frame{data:[3,4] slot:1 count:0 sample:0}
            bind initial to a
            start i at 0
            while i<n{
                set i to i+1
                if i==2 {continue}
                if i==3 {if n==5 {break}}
                bind old to p
                set p to Pair{x:p.y y:p.x}
                if i==3 {set a.sample to p.x set p to old continue}
                set q to flip(q)
                set a.data[a.slot] to p.x
                set a.count to 5
                if i==4 {break}
            }
            return a.sample*1000000000+p.x*100000000+p.y*10000000+q.x*1000000+q.y*100000+a.slot*10000+a.data[0]*1000+initial.data[1]*100+a.data[a.slot]*10+a.count
        }
        function main()->natural{return run(0)}";
    // Digits: intermediate sample, p.x, p.y, q.x, q.y, slot, untouched cell,
    // snapshot, written cell, count. A leading zero is omitted.
    for (limit, expected) in [
        (0, "271813440"),
        (2, "728113475"),  // continue before either swap
        (3, "2728113475"), // swap, sample, restore, continue before flipping q
        (5, "728113475"),  // break before the third visit's swap
        (7, "2271813425"), // break after publishing the fourth visit
    ] {
        build_run_and_verify(
            "bundle-transfers",
            &source.replace("run(0)", &format!("run({limit})")),
            expected,
        );
    }
}

#[test]
fn bundle_loop_specializations_and_replacement_order() {
    let source = "type Byte=natural where itself<=255
        type Wide=natural where itself<=65535
        type Other=natural where itself<=65535
        bundle Row<T>{data:Array<T,2> flag:bool}
        function main()->natural{
            start a at Row<Byte>{data:[1,2] flag:false}
            start b at Row<Wide>{data:[300,400] flag:true}
            bind saved to b
            start i at 0
            while i<3{
                set a to Row<Byte>{data:[a.data[1],a.data[0]] flag:true}
                set b.data to [b.data[1],b.data[0]]
                if i==0 {set b to saved}
                set i to i+1
            }
            bind other to Row<Other>{data:[300,400] flag:true}
            if a.flag {if b.flag {return a.data[0]+b.data[0]+saved.data[0]}}
            return 0
        }";
    let (image, _) = build_run_and_verify("bundle-order", source, "602");
    build_run_and_verify(
        "bundle-no-restore",
        &source.replace("if i==0 {set b to saved}", ""),
        "702",
    );
    let program: serde_json::Value = serde_json::from_str(array_subject(&image).1).unwrap();
    let stmts = &program["functions"][0]["body"]["stmts"];
    let body = &stmts[4]["Loop"]["body"]["stmts"];
    let branch = "/functions/0/body/stmts/4/Loop/body/stmts/2/Branch";
    reject_native_edit(
        &image,
        &format!("{branch}/yes/stmts/0/SetWhole/previous"),
        stmts[1]["Bind"]["version"].clone(),
        "SetWhole identity or version",
    );
    reject_native_edit(
        &image,
        &format!("{branch}/joins/0/incoming/0"),
        body[1]["SetPath"]["version"].clone(),
        "Branch join disagrees",
    );
    reject_native_edit(
        &image,
        "/functions/0/body/stmts/4/Loop/carried/1/input",
        body[1]["SetPath"]["version"].clone(),
        "Loop carry disagrees",
    );
    reject_native_edit(
        &image,
        "/functions/0/body/stmts/1/Bind/ty/Bundle/declaration",
        stmts[5]["Bind"]["ty"]["Bundle"]["declaration"].clone(),
        "bundle declaration or field count",
    );
}

#[test]
fn bundle_loop_widths_cover_entry_branch_and_returned_replacements() {
    for (initial, wide, bits) in [
        (1, 255_i64, 8),
        (1, 256, 16),
        (1, 65536, 32),
        (1, 5000000000, 64),
        (0, -129, 16),
        (0, -100000, 32),
        (0, -5000000000, 64),
        (65536, 1, 32),
    ] {
        let family = if wide < 0 { "integer" } else { "natural" };
        let source = format!(
            "type Count=natural where itself<=2
            bundle Frame{{value:{family} data:Array<{family},1> tag:{family}}}
            function baseline()->Frame{{return Frame{{value:{initial} data:[{initial}] tag:7}}}}
            function make()->Frame{{return Frame{{value:{initial} data:[{wide}] tag:7}}}}
            function run(n:Count)->{family}{{
                start a at baseline()
                start i at 0
                while i<n{{
                    if i==0 {{set a to Frame{{value:{wide} data:[{initial}] tag:a.tag}}}}
                    else {{set a to make()}}
                    set i to i+1
                }}
                return a.value*2+a.data[0]+a.tag
            }}
            function main()->{family}{{return run(0)+run(1)+run(2)}}"
        );
        // Only the direct branch widens the scalar; only the call widens the array.
        let expected = 6 * initial + 3 * wide + 21;
        let (image, _) = build_run_and_verify("bundle-width", &source, &expected.to_string());
        let (prefix, program) = array_subject(&image);
        let native: serde_json::Value = serde_json::from_str(program).unwrap();
        let run = native["functions"]
            .as_array()
            .unwrap()
            .iter()
            .position(|f| f["id"] == source.find("run(").unwrap())
            .unwrap();
        let stmts = &native["functions"][run]["body"]["stmts"];
        let binding = &stmts[0]["Bind"];
        let carry = stmts[2]["Loop"]["carried"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["binding"] == binding["binding"])
            .unwrap();
        assert_eq!(carry["ty"], binding["ty"]);
        let fields = &carry["ty"]["Bundle"]["fields"];
        let scalar = &fields[0][1]["Int"];
        let element = &fields[1][1]["Array"]["element"]["Int"];
        for leaf in [scalar, element] {
            let rep = leaf["rep"].as_str().unwrap();
            let width = rep[1..].parse::<u32>().unwrap();
            assert_eq!(width, bits, "{initial} -> {wide}: {leaf}");
            let signed = rep.starts_with('I');
            let capacity = 1_i128 << (width - u32::from(signed));
            for value in [initial, wide] {
                assert!(
                    (if signed { -capacity } else { 0 }..capacity).contains(&i128::from(value)),
                    "{value} in {rep}"
                );
            }
        }
        assert_eq!(
            fields[2][1]["Int"]["rep"].as_str().unwrap().get(1..),
            Some("8")
        );
        if wide == 65536 {
            reject_native_edit(
                &image,
                &format!("/functions/{run}/body/stmts/2/Loop/body/stmts/0/Branch/no/stmts/0/SetWhole/value/Call/callee"),
                binding["value"]["Call"]["callee"].clone(),
                "Call target or argument count",
            );
            // Narrow only this field's storage throughout its nominal layout.
            // The initializer fits; the reachable branch's expression does not.
            let original = format!(
                r#"[{},{{"Int":{{"family":"Natural","rep":"{}""#,
                fields[0][0],
                scalar["rep"].as_str().unwrap()
            );
            let narrowed = format!(
                r#"[{},{{"Int":{{"family":"Natural","rep":"U16""#,
                fields[0][0]
            );
            let edited = program.replace(&original, &narrowed);
            assert_ne!(edited, program);
            let subject = [prefix, edited.as_bytes()].concat();
            let rejected = verify_bytes(&rebuild_with_mutated_proof(&image, None, Some(subject)));
            assert_eq!(rejected.status.code(), Some(1));
            let message = String::from_utf8_lossy(&rejected.stderr);
            assert!(
                message
                    .contains("destination representation cannot hold verified expression bounds"),
                "{message}"
            );
        }
    }
}

#[test]
fn bundle_loop_rejects_invalid_transitions_before_publication() {
    let dir = temp_dir("bundle-obligations");
    let file = dir.join("main.mai");
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    let source = "type N=natural where itself<=2
        bundle State{a:Array<N,2> x:N y:N}where itself.x+itself.y==2
        function main()->natural{
            start p at State{a:[1,2] x:0 y:2}
            start i at 0
            while i<2{
                if i==1 {set p to State{a:[2,1] x:2 y:0}}
                set i to i+1
            }
            return p.a[0]
        }";
    let calculator = include_str!("../examples/pdf-calculator/main.mai");
    for (text, reason) in [
        (source.replace("x:0 y:2", "x:1 y:2"), "bundle predicate"),
        (source.replace("x:2 y:0", "x:2 y:1"), "bundle predicate"),
        (
            source.replace("set i to", "set p.x to 1 set i to"),
            "bundle predicate",
        ),
        (source.replace("p.a[0]", "p.a[p.x]"), "index"),
        (
            calculator.replace("if result == Step<Number>.Full { return 101 }", ""),
            "active alternative",
        ),
    ] {
        fs::write(&file, text).unwrap();
        for action in ["check", "build"] {
            let mut command = Command::new(forge_bin());
            command.args(["--json", action]).arg(&file);
            if action == "build" {
                command.arg("-o").arg(&exe);
            }
            let out = command.output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{action}: {reason}");
            let message = String::from_utf8_lossy(&out.stderr);
            assert!(
                message.contains("bounds") && message.contains(reason),
                "{message}"
            );
            assert!(!exe.exists());
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn guarded_bundle_construction_tracks_versions_and_capacity() {
    let source = "type N=natural where itself<=48
        bundle Input{x:N y:N}
        bundle Span<T>{x:T y:T cap:T}where itself.y+itself.x<=itself.cap && itself.x<=itself.cap
        bundle Pair{x:N y:N}where itself.x+itself.y<49
        function make(input:Input,limit:N,flag:bool)->Span<N>{
            start x at input.x bind y to input.y
            if x>limit{return Span<N>{x:0 y:0 cap:0}}
            if flag {
                if limit-x<y{return Span<N>{x:0 y:0 cap:0}}
            } else {
                if x+y>limit{return Span<N>{x:0 y:0 cap:0}}
            }
            bind old to x set x to 48
            start result at Span<N>{x:0 y:0 cap:0}
            set result to Span<N>{cap:limit y:y x:old}
            return result
        }
        function total(p:Pair)->natural{return p.x+p.y}
        function main()->natural{
            bind a to [Input{x:20 y:28}]
            bind p to make(a[0],48,true)
            bind q to p
            if q.x+q.y>=49{return 0}
            return total(Pair{y:q.y x:q.x})
        }";
    build_multi_module("guarded-span", &[("main.mai", source)], "main.mai", "48");
}

#[test]
fn guarded_constructor_rejects_a_changed_array_native_program_bound() {
    let source = "type N=natural where itself<=48
        bundle P{x:N y:N}where itself.x+itself.y<=48
        function f(x:N,y:N)->P{
            if x+y>48{return P{x:0 y:0}}
            return P{x:x y:y}
        }
        function main()->natural{bind a to [1] bind p to f(21,27) return p.x}";
    let image = build_multi_module("guard-evidence", &[("main.mai", source)], "main.mai", "21");
    let (prefix, program) = array_subject(&image);
    let bound = r#""Constant":{"value":48,"#;
    assert_eq!(program.matches(bound).count(), 1);
    let edited = program.replace(bound, r#""Constant":{"value":49,"#);
    let subject = [prefix, edited.as_bytes()].concat();
    let rejected = verify_bytes(&rebuild_with_mutated_proof(&image, None, Some(subject)));
    assert_eq!(rejected.status.code(), Some(1));
    let reason = String::from_utf8_lossy(&rejected.stderr);
    assert!(reason.contains("disagrees with source"), "{reason}");
}

#[test]
fn predicate_fields_use_the_returned_layout() {
    let local = ALLOCATION.replace("to make()", "to Allocation{available:70 allocated:30}");
    returned_program("local-allocation", &local, "100");
    let native = returned_program("returned-allocation", ALLOCATION, "100");
    let main = &native["functions"][0]["body"];
    let make = &native["functions"][1];
    let ty = &make["result"];
    assert_eq!(
        ty["Bundle"]["declaration"],
        ALLOCATION.find("Allocation").unwrap()
    );
    assert_eq!(make["body"]["exit"]["Return"]["Build"]["ty"], *ty);
    let bind = &main["stmts"][1]["Bind"];
    let call = &bind["value"]["Call"];
    assert_eq!(bind["ty"], *ty);
    assert_eq!(call["callee"], make["id"]);
    assert_eq!(call["result_ty"], *ty);
    let sum = &main["exit"]["Return"]["Binary"];
    for (i, (side, name)) in [("left", "available:"), ("right", "allocated:")]
        .into_iter()
        .enumerate()
    {
        let field = &ty["Bundle"]["fields"][i];
        let path = &sum[side]["ReadPath"];
        assert_eq!(field[0], ALLOCATION.find(name).unwrap());
        assert_eq!(field[1]["Int"]["rep"], "U8");
        assert_eq!(path["binding"], bind["binding"]);
        assert_eq!(path["steps"][0]["Field"]["field"], field[0]);
        assert_eq!(path["result_ty"], field[1]);
    }
    assert_eq!(
        native["entry_return_bounds"],
        serde_json::json!({"lo":100,"hi":100})
    );
}

#[test]
fn predicate_identity_is_bound_to_each_call() {
    let source = format!(
        "{ALLOCATIONS}
        function main()->natural{{
            bind a to [1]
            bind first to make(true)
            bind second to make(false)
            bind t:Total to first.x+first.y
            bind u:Total to second.x+second.y
            return t+u+first.x+second.y
        }}"
    );
    let image = build_multi_module(
        "predicate-calls",
        &[("main.mai", &source)],
        "main.mai",
        "350",
    );
    let (prefix, program) = array_subject(&image);
    let mut wanted: serde_json::Value = serde_json::from_str(program).unwrap();
    let stmts = &mut wanted["functions"][0]["body"]["stmts"];
    let first = stmts[1]["Bind"]["binding"].as_u64().unwrap();
    let second = stmts[2]["Bind"]["binding"].as_u64().unwrap();
    assert_ne!(first, second);
    assert_eq!(stmts[1]["Bind"]["ty"], stmts[2]["Bind"]["ty"]);
    // Redirect just the right operand of the first Total to the second
    // result. Both layouts agree, but this would compute 70 + 80.
    let read = &mut stmts[3]["Bind"]["value"]["Binary"]["right"]["ReadPath"];
    assert_eq!(
        read["steps"][0]["Field"]["field"],
        source.find("y:natural").unwrap()
    );
    for key in ["binding", "version"] {
        assert_eq!(read[key], first);
        read[key] = second.into();
    }
    let owner = |id| format!(r#""binding":{id},"version":{id}"#);
    let edited = program
        .match_indices(&owner(first))
        .find_map(|(i, token)| {
            let mut candidate = program.to_owned();
            candidate.replace_range(i..i + token.len(), &owner(second));
            (serde_json::from_str::<serde_json::Value>(&candidate).unwrap() == wanted)
                .then_some(candidate)
        })
        .unwrap();
    let subject = [prefix, edited.as_bytes()].concat();
    let rejected = verify_bytes(&rebuild_with_mutated_proof(&image, None, Some(subject)));
    assert_eq!(rejected.status.code(), Some(1));
    let message = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        message.contains("claimed record ReadPath owner or version disagrees"),
        "{message}"
    );
}

#[test]
fn predicate_ordering_and_mixed_domains() {
    let source = "bundle Bounds{lower:natural upper:natural}
        where itself.lower<=itself.upper && itself.upper<=1000
        function bounds(f:bool)->Bounds{
            if f{return Bounds{lower:300 upper:301}}
            return Bounds{lower:10 upper:20}
        }
        function main()->natural{
            bind a to [1]
            start b at bounds(true)
            bind old to b
            set b.upper to 700
            return (old.upper-old.lower)+(b.upper-b.lower)
        }";
    let native = returned_program("ordered", source, "401");
    for field in native["functions"][1]["result"]["Bundle"]["fields"]
        .as_array()
        .unwrap()
    {
        assert_eq!(field[1]["Int"]["rep"], "U16");
    }
    let mixed = "type N=natural where itself<=1000 && itself!=5
        type Total=natural where itself==100
        bundle P{x:N y:natural}where itself.x+itself.y==100
        function make(f:bool)->P{if f{return P{x:70 y:30}}return P{x:20 y:80}}
        function main()->natural{
            bind a to [1] bind p to make(true)
            bind t:Total to p.x+p.y bind n:N to p.x return t+n
        }";
    let native = returned_program("mixed-contract", mixed, "170");
    let fields = &native["functions"][1]["result"]["Bundle"]["fields"];
    assert_eq!(fields[0][1]["Int"]["rep"], "U16");
    assert_eq!(fields[0][1]["Int"]["refinement"], mixed.find("N=").unwrap());
    assert_eq!(fields[1][1]["Int"]["rep"], "U8");
}

#[test]
fn predicate_snapshots_joins_and_nested_returns() {
    for (label, body, expected) in [
        (
            "snapshot",
            "function main()->natural{
            bind a to [1] start p at make(true) bind old to p set p to make(false)
            bind t:Total to old.x+old.y bind u:Total to p.x+p.y
            return t+u+old.x+p.y
        }",
            "350",
        ),
        (
            "joined",
            "function pick(f:bool)->P{
            start p at make(true) if f{set p to make(false)} return p
        }
        function main()->natural{
            bind a to [1] bind p to pick(true) bind t:Total to p.x+p.y return t+p.x
        }",
            "120",
        ),
        (
            "nested",
            "bundle Outer{p:P}
        function box()->Outer{return Outer{p:make(false)}}
        function main()->natural{
            bind a to [1] start o at box() bind old to o set o.p to make(true)
            bind t:Total to old.p.x+old.p.y bind u:Total to o.p.x+o.p.y
            return t+u+old.p.x+o.p.y
        }",
            "250",
        ),
        (
            "guarded",
            "either E{A{p:P} Empty}
        function box()->E{return E.A{p:make(false)}}
        function main()->natural{
            bind a to [1] bind e to box()
            if e==E.A{bind t:Total to e.p.x+e.p.y return t+e.p.y} return 0
        }",
            "180",
        ),
        (
            "absent-payload",
            "either E{A{p:P} Empty}
        function box()->E{return E.Empty}
        function main()->natural{
            bind a to [1] bind e to box()
            if e==E.A{return e.p.x} return 0
        }",
            "0",
        ),
        (
            "indices",
            "function pair()->Array<P,2>{return [make(true),make(false)]}
        function main()->natural{
            bind xs to pair()
            bind t:Total to xs[0].x+xs[0].y bind u:Total to xs[1].x+xs[1].y
            return t+u+xs[0].x+xs[1].y
        }",
            "350",
        ),
        (
            "iteration",
            "function pair()->Array<P,2>{return [make(true),make(false)]}
        function main()->natural{
            bind xs to pair() start i at 0 start total at 0
            while i<xs.length{set total to total+(xs[i].x+xs[i].y) set i to i+1}
            return total
        }",
            "200",
        ),
    ] {
        returned_program(label, &format!("{ALLOCATIONS} {body}"), expected);
    }
}

#[test]
fn predicate_generic_and_transitive_results() {
    let concrete = "type Total=natural where itself==100
        function choose<T>(n:T,f:bool)->P{
            if f{return P{length:70 y:30}} return P{length:20 y:80}
        }
        bundle P{length:natural y:natural}where itself.length+itself.y==100
        function relay()->P{return choose(7,true)}
        function main()->natural{
            bind a to [1] bind p to relay() bind q to choose(7,false)
            bind t:Total to p.length+p.y bind u:Total to q.length+q.y
            return t+u+p.length+q.y+a.length
        }";
    returned_program("generic-predicate", concrete, "351");
    let generic = "type Total=natural where itself==100
        bundle P<T>{x:T y:T}where itself.x+itself.y==100
        function make(f:bool)->P<natural>{
            if f{return P<natural>{x:70 y:30}}
            return P<natural>{x:20 y:80}
        }
        function main()->Total{bind a to [1] bind p to make(false) return p.x+p.y}";
    returned_program("specialized-predicate", generic, "100");
}

const RETURNED: &str = "either Result { Empty Full { value:natural } }
function make()->Result { return Result.Full { value:1000 } }
function main()->natural {
    bind values to [1]
    bind result to make()
    if result == Result.Full { return result.value }
    return 0
}";

fn inspect_return(program: &serde_json::Value, source: &str, rep: &str) {
    let main = &program["functions"][0];
    let make = &program["functions"][1];
    let ty = &make["result"];
    let variant = &ty["Either"]["variants"][1];
    let field = &variant[1][0];
    assert_eq!(ty["Either"]["declaration"], source.find("Result").unwrap());
    assert_eq!(variant[0], 1);
    assert_eq!(field[0], source.find("value:").unwrap());
    assert_eq!(field[1]["Int"]["rep"], rep);
    let build = &make["body"]["exit"]["Return"]["Build"];
    assert_eq!(build["ty"], *ty);
    assert_eq!(build["variant"], variant[0]);
    assert_eq!(build["fields"][0][0], field[0]);
    let stmts = &main["body"]["stmts"];
    let binding = &stmts[1]["Bind"];
    assert_eq!(binding["ty"], *ty);
    let call = &binding["value"]["Call"];
    assert_eq!(call["callee"], make["id"]);
    assert_eq!(call["result_ty"], *ty);
    let read = &stmts[2]["Branch"]["yes"]["exit"]["Return"]["ReadPath"];
    assert_eq!(read["binding"], binding["binding"]);
    assert_eq!(read["owner_ty"], *ty);
    assert_eq!(read["steps"][0]["Field"]["field"], field[0]);
    assert_eq!(read["result_ty"], field[1]);
    assert_eq!(main["result"]["Int"]["rep"], rep);
}

#[test]
fn returned_numeric_payload_widths() {
    for (n, rep) in [
        (42_i64, "U8"),
        (255, "U8"),
        (256, "U16"),
        (1000, "U16"),
        (200000, "U32"),
        (5000000000, "U64"),
        (-50, "I8"),
        (-128, "I8"),
        (-129, "I16"),
        (-500, "I16"),
        (-100000, "I32"),
        (-5000000000, "I64"),
    ] {
        let family = if n < 0 { "integer" } else { "natural" };
        let source = RETURNED
            .replace("natural", family)
            .replace("1000", &n.to_string());
        let program = returned_program(rep, &source, &n.to_string());
        inspect_return(&program, &source, rep);
        assert_eq!(program["entry_return_bounds"]["lo"], n.min(0));
        assert_eq!(program["entry_return_bounds"]["hi"], n.max(0));
    }
    let source = format!(
        "type Score=natural where itself<=1500 {}",
        RETURNED.replace("value:natural", "value:Score")
    );
    let program = returned_program("refined", &source, "1000");
    inspect_return(&program, &source, "U16");
    assert_eq!(
        program["functions"][1]["result"]["Either"]["variants"][1][1][0][1]["Int"]["refinement"],
        source.find("Score").unwrap()
    );
}

#[test]
fn returned_payload_correspondence() {
    // Execute the narrow arm. The other edge still requires wide storage.
    let source = RETURNED
        .replace(
            "make()->Result {",
            "make(flag:bool)->Result { if flag{return Result.Full{value:42}}",
        )
        .replace("make()", "make(true)")
        .replace("1000", "5000000000");
    let image = build_multi_module("wide", &[("main.mai", &source)], "main.mai", "42");
    let native: serde_json::Value = serde_json::from_str(array_subject(&image).1).unwrap();
    inspect_return(&native, &source, "U64");
    for (pointer, reason) in [
        (
            "/functions/0/body/stmts/2/Branch/yes/exit/Return/ReadPath/result_ty/Int/rep",
            "claimed integer representation cannot hold verified expression bounds",
        ),
        (
            "/functions/1/result/Either/variants/1/1/0/1/Int/rep",
            "claimed Call result type disagrees with callee signature",
        ),
        (
            "/functions/1/body/stmts/0/Branch/yes/exit/Return/Build/ty/Either/variants/1/1/0/1/Int/rep",
            "claimed aggregate expression layout disagrees with destination type",
        ),
        (
            "/functions/1/body/exit/Return/Build/ty/Either/variants/1/1/0/1/Int/rep",
            "claimed aggregate expression layout disagrees with destination type",
        ),
        (
            "/functions/1/body/exit/Return/Build/fields/0/1/Constant/rep",
            "claimed integer representation cannot hold verified expression bounds",
        ),
    ] {
        assert_eq!(native.pointer(pointer).unwrap(), "U64");
        reject_native_edit(&image, pointer, "U16".into(), reason);
    }
}

#[test]
fn returned_alternatives_and_joins() {
    let source = "either E{Full{x:natural} Empty}
function make(f:bool)->E{if f{return E.Full{x:42}} return E.Full{x:5000000000}}
function relay(f:bool)->E{return make(f)}
function main()->natural{bind a to [true] bind x to relay(true) bind y to relay(false) if x==E.Full{if y==E.Full{return x.x+y.x}} return 0}";
    let lines: Vec<_> = source.lines().collect();
    let reversed = [lines[0], lines[2], lines[1], lines[3]].join("\n");
    for program in [source, &reversed] {
        let native = returned_program("joined", program, "5000000042");
        for function in &native["functions"].as_array().unwrap()[1..] {
            assert_eq!(
                function["result"]["Either"]["variants"][0][1][0][1]["Int"]["rep"],
                "U64"
            );
        }
    }
    let native = returned_program(
        "alternatives",
        "either E{A{x:natural} B{y:natural} Never{z:natural}}
         function make(f:bool)->E{if f{return E.A{x:42}} return E.B{y:200000}}
         function main()->natural{bind a to [1] bind x to make(true) bind y to make(false) if x==E.A{if y==E.B{return x.x+y.y}} return 0}",
        "200042",
    );
    let variants = &native["functions"][1]["result"]["Either"]["variants"];
    for (i, rep) in ["U8", "U32", "U8"].into_iter().enumerate() {
        assert_eq!(variants[i][1][0][1]["Int"]["rep"], rep);
    }
    let native = returned_program(
        "mixed",
        "bundle B{n:integer}
         function make(f:bool)->B{start b at B{n:-50} if f{set b.n to 300} return b}
         function main()->integer{bind a to [true] bind x to make(true) bind y to make(false) return x.n+y.n}",
        "250",
    );
    assert_eq!(
        native["functions"][1]["result"]["Bundle"]["fields"][0][1]["Int"]["rep"],
        "I16"
    );
    let empty = RETURNED.replace("Result.Full { value:1000 }", "Result.Empty");
    let native = returned_program("empty", &empty, "0");
    assert_eq!(
        native["functions"][1]["result"]["Either"]["variants"][1][1][0][1]["Int"]["rep"],
        "U8"
    );
}

#[test]
fn returned_nested_snapshots_and_specializations() {
    let native = returned_program(
        "nested",
        "bundle Data{n:natural}
         either E{Full{item:Data values:Array<natural,2>} Empty}
         bundle Outer{e:E}
         function make()->Outer{bind a to E.Full{item:Data{n:256} values:[7,200000]} bind b to a return Outer{e:b}}
         function main()->natural{bind box to make() bind x to box.e if x==E.Full{return x.values[1]+x.item.n} return 0}",
        "200256",
    );
    let fields =
        &native["functions"][1]["result"]["Bundle"]["fields"][0][1]["Either"]["variants"][0][1];
    assert_eq!(fields[0][1]["Bundle"]["fields"][0][1]["Int"]["rep"], "U16");
    assert_eq!(fields[1][1]["Array"]["element"]["Int"]["rep"], "U32");
    let native = returned_program(
        "snapshot",
        "either E{Full{x:natural} Empty}
         function make(n:natural)->E{return E.Full{x:n}}
         function both()->Array<E,2>{return [make(200000),make(1000)]}
         function main()->natural{start a at both() bind saved to a set a[0] to a[1] bind x to a[0] bind y to saved[0] if x==E.Full{if y==E.Full{return x.x+y.x}} return 0}",
        "201000",
    );
    assert_eq!(
        native["functions"][2]["result"]["Array"]["element"]["Either"]["variants"][0][1][0][1]
            ["Int"]["rep"],
        "U32"
    );
    for (name, source) in [
        ("generic", "either E<T>{length{length:T} Empty}
function make<T>(n:T)->E<T>{return E<T>.length{length:n}}
function id<T>(v:T)->T{return v}
function main()->natural{bind a to [1] bind x to make(1000) if x==E<natural>.length{return id(x.length)} return 0}"),
        ("concrete", "either Result { Empty Full { value:natural } }
            function make<T>(n:T)->Result { return Result.Full { value:1000 } }
            function main()->natural {
                bind values to [1]
                bind result to make(true)
                if result == Result.Full { return result.value }
                return 0
            }"),
        ("returned-array", "function make()->Array<natural,1>{return [1000]} function main()->natural{bind r to make() return r[0]}"),
    ] {
        let native = returned_program(name, source, "1000");
        assert_eq!(native["functions"][0]["result"]["Int"]["rep"], "U16");
    }
}

#[test]
fn returned_bounds_do_not_authorize_invalid_paths_or_contracts() {
    let dir = temp_dir("invalid-return");
    let file = dir.join("main.mai");
    for (source, reason) in [
        (
            RETURNED.replace(
                "if result == Result.Full { return result.value }\n    return 0",
                "return result.value",
            ),
            "cannot establish aggregate active alternative",
        ),
        (
            RETURNED.replace("result == Result.Full", "result == Result.Empty"),
            "cannot establish aggregate active alternative",
        ),
        (
            RETURNED.replace(
                "function main",
                "function bad(r:Result)->natural{return 1} function main",
            ),
            "aggregate parameter requires finite named numerical fields",
        ),
        (
            format!(
                "type Score=natural where itself<=999 {}",
                RETURNED.replace("value:natural", "value:Score")
            ),
            "violates its declared contract",
        ),
    ] {
        fs::write(&file, source).unwrap();
        let out = Command::new(forge_bin())
            .args(["--json", "check"])
            .arg(&file)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1));
        let message = String::from_utf8_lossy(&out.stderr);
        assert!(message.contains(reason), "{message}");
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn field_read_cannot_be_replaced_by_array_length_evidence() {
    let source = "bundle Record{length:natural}
        function identity<T>(value:T)->T{return value}
        function main()->natural{
            bind record to Record{length:7}
            bind values to [1,2,3]
            return identity(record.length)+identity(values.length)
        }";
    let image = build_multi_module("length-evidence", &[("main.mai", source)], "main.mai", "10");
    let (prefix, program) = array_subject(&image);
    let native: serde_json::Value = serde_json::from_str(program).unwrap();
    let functions = native["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 2);
    let sum = &functions[0]["body"]["exit"]["Return"]["Binary"];
    assert_eq!(sum["left"]["Call"]["callee"], functions[1]["id"]);
    assert_eq!(sum["right"]["Call"]["callee"], functions[1]["id"]);
    assert_eq!(sum["right"]["Call"]["args"][0]["Constant"]["value"], 3);

    // Keep the original program's canonical member ordering and both call targets.
    let at = program.find(r#"{"ReadPath":"#).unwrap();
    let mut read =
        serde_json::Deserializer::from_str(&program[at..]).into_iter::<serde_json::Value>();
    assert_eq!(
        read.next().unwrap().unwrap(),
        sum["left"]["Call"]["args"][0]
    );
    let mut changed = [prefix, &program.as_bytes()[..at]].concat();
    changed.extend_from_slice(br#"{"Constant":{"value":3,"family":"Natural","rep":"U8"}}"#);
    changed.extend_from_slice(&program.as_bytes()[at + read.byte_offset()..]);
    let rejected = verify_bytes(&rebuild_with_mutated_proof(&image, None, Some(changed)));
    assert_eq!(rejected.status.code(), Some(1));
    let reason = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        reason.contains("claimed record expression disagrees with source"),
        "{reason}"
    );
}

#[test]
fn import_order_preserves_local_specializations_and_shared_dependencies() {
    build_multi_module(
        "imported-length",
        &[
            (
                "main.mai",
                "import lib function main()->natural{bind a to lib.get() return a.length}",
            ),
            (
                "lib.mai",
                "export function get()->Array<bool,2>{return [false,true]}",
            ),
        ],
        "main.mai",
        "2",
    );
    let wrapper = "function id<T>(v:T)->T{return v}
        export function run()->natural{return id(3)+id(4)}";
    let table = "import base bundle Row{cells:Array<natural,2>}
        export function read()->natural{bind r to Row{cells:[base.get(),2]} return r.cells[0]}";
    let base = "export function get()->natural{return 5}";
    for imports in ["import local import table", "import table import local"] {
        let main = format!("{imports} import extra import second function main()->natural{{return local.run()+table.read()+extra.read()+second.run()}}");
        build_multi_module("shared-scalar", &[
            ("main.mai",&main), ("local.mai",wrapper), ("base.mai",base), ("table.mai",table),
            ("extra.mai","import base export function read()->natural{bind a to [base.get()] return a[0]}"),
            ("second.mai",&wrapper.replace("id(4)", "id(9)")),
        ], "main.mai","29");
    }
    let middle = "import table export function read()->natural{return table.read()}";
    build_multi_module("transitive-table", &[
        ("main.mai","import left import right function main()->natural{return left.read()+right.read()}"),
        ("left.mai",middle), ("right.mai",middle), ("table.mai",table), ("base.mai",base),
    ], "main.mai","10");
}

#[test]
fn scalar_control_flow_agrees_across_collection_contexts() {
    let body = "start total:integer at -5 start i at 0
        while i < 3 {set i to i+1 if i == 2 {continue} set total to total+4}
        if total > 0 {bind saved to total set total to -1 return saved} return total";
    for setup in ["", "bind a to [1]", "bind a to [[1],[2]]"] {
        let main = format!(
            "import flag function main()->integer{{{setup} if flag.stop(){{return -9}} {body}}}"
        );
        build_multi_module(
            "scalar-control",
            &[
                ("main.mai", &main),
                (
                    "flag.mai",
                    "// Array<bool,1> [true]\nexport function stop()->bool{return false}",
                ),
            ],
            "main.mai",
            "3",
        );
    }
}

#[test]
fn native_arrays_booleans_signed_boundaries_and_empty() {
    build_run_and_verify(
        "bool-empty",
        r#"
function main() -> natural {
    bind flags: Array<bool, 3> to [true, false, true]
    bind empty: Array<natural, 0> to []
    if flags[0] {
        if flags[1] {
            return 99
        }
        return flags.length + empty.length + 10
    }
    return 0
}
"#,
        "13",
    );

    build_run_and_verify(
        "signed-bounds",
        r#"
type SignedSmall = integer where itself >= -128 && itself <= 127
type SignedMed = integer where itself >= -32768 && itself <= 32767
type SignedIdx = integer where itself >= 0 && itself < 3

function pick(a: Array<SignedSmall, 3>, idx: SignedIdx) -> SignedSmall {
    return a[idx]
}

function main() -> integer {
    bind small: Array<SignedSmall, 3> to [-128, 0, 127]
    bind med: Array<SignedMed, 2> to [-32768, 32767]
    bind v to pick(small, 0)
    return v + med[0] + med[1] + small[2]
}
"#,
        "-2",
    );
}

#[test]
fn native_arrays_snapshots_mutation_and_overlapping_transfers() {
    build_run_and_verify(
        "snapshots-updates",
        r#"
type Score = natural where itself <= 100
type Slot = natural where itself < 4

function mutate_test(i: Slot, j: Slot) -> natural {
    start a: Array<Score, 4> at [10, 20, 30, 40]
    bind snap1 to a
    set a[i] to 99
    bind snap2 to a
    set a[j] to a[i] - 9
    set a to a
    return snap1[i] + snap2[i] + a[j] + snap1[3]
}

function main() -> natural {
    return mutate_test(1, 2)
}
"#,
        "249", // 20 + 99 + 90 + 40 = 249
    );

    // Overlapping nested row replacement: set rows[i] to rows[j]
    build_run_and_verify(
        "nested-overlap",
        r#"
type Byte = natural where itself <= 255
type Row = natural where itself < 2

function swap_copy(i: Row, j: Row) -> natural {
    start m: Array<Array<Byte, 3>, 2> at [[1, 2, 3], [10, 20, 30]]
    bind before to m
    set m[i] to m[j]
    set m[i][1] to 77
    return before[0][1] + m[0][0] + m[0][1] + m[1][1]
}

function main() -> natural {
    return swap_copy(0, 1)
}
"#,
        "109", // 2 + 10 + 77 + 20 = 109
    );
}

#[test]
fn native_arrays_mixed_composites_bundles_either_and_zero_sized() {
    // Mixed-width bundle inside array + bundle containing array + aggregate predicate
    build_run_and_verify(
        "mixed-bundles",
        r#"
type Small = natural where itself <= 255
type Big = natural where itself <= 100000
type Signed = integer where itself >= -500 && itself <= 500

bundle Entry {
    tag: Small
    amount: Big
    delta: Signed
}

bundle Matrix {
    rows: Array<Entry, 2>
    bonus: Small
}

function main() -> integer {
    start mat at Matrix {
        rows: [
            Entry { tag: 1 amount: 50000 delta: -200 },
            Entry { tag: 2 amount: 30000 delta: 150 }
        ]
        bonus: 50
    }
    bind snap to mat
    set mat.rows[0].delta to 100
    return snap.rows[0].delta + mat.rows[0].delta + mat.rows[1].delta
}
"#,
        "50", // -200 + 100 + 150 = 50
    );

    build_run_and_verify(
        "either-arrays",
        r#"
type Byte = natural where itself <= 255

either Item {
    Empty
    Pair { vals: Array<Byte, 2> }
    Single { v: Byte }
}

function eval_item(it: Item) -> natural {
    if it == Item.Pair {
        return it.vals[0] + it.vals[1]
    }
    if it == Item.Single {
        return it.v
    }
    return 0
}

function main() -> natural {
    bind items: Array<Item, 3> to [
        Item.Empty,
        Item.Pair { vals: [12, 30] },
        Item.Single { v: 7 }
    ]
    return eval_item(items[0]) + eval_item(items[1]) + eval_item(items[2])
}
"#,
        "49",
    );

    build_run_and_verify(
        "zero-sized-elements",
        r#"
bundle Done {}

function main() -> natural {
    bind empty: Array<Done, 0> to []
    bind d to Done {}
    bind arr: Array<Done, 3> to [d, d, d]
    bind picked to arr[1]
    return arr.length + empty.length
}
"#,
        "3",
    );
}

#[test]
fn native_arrays_generics_conditionals_calls_and_abi() {
    // Seven mixed scalar and aggregate arguments exercise stack-passed ABI slots
    // on both Microsoft x64 (4 register args) and System V AMD64 (6 register args).
    build_run_and_verify(
        "generics-and-abi",
        r#"
type Byte = natural where itself <= 255

bundle Box<T> {
    item: T
}

function wrap_first<T>(a: Array<T, 2>) -> Box<T> {
    return Box<T> { item: a[0] }
}

function make_pair(x: Byte, y: Byte) -> Array<Byte, 2> {
    if x > y {
        return [x, y]
    } else {
        return [y, x]
    }
}

function combine_many(
    a: Byte,
    b: Array<Byte, 2>,
    c: Byte,
    d: Array<Byte, 2>,
    e: Byte,
    f: Byte,
    g: Byte
) -> natural {
    return a + b[0] + b[1] + c + d[0] + d[1] + e + f + g
}

function main() -> natural {
    bind r1 to make_pair(5, 20)
    bind r2 to make_pair(30, 10)
    bind boxed to wrap_first(r1)
    return combine_many(1, r1, 2, r2, 3, 4, boxed.item)
}
"#,
        "95",
    );
}

#[test]
fn native_arrays_loops_forward_reverse_nested_break_continue_and_zero_iter() {
    build_run_and_verify(
        "loops-full",
        r#"
type Byte = natural where itself <= 255

function main() -> natural {
    start a: Array<Byte, 5> at [1, 2, 3, 4, 5]
    // Forward with continue (skip index 2) and break (stop at index 4)
    start i at 0
    start acc at 0
    while i < a.length {
        if i == 2 {
            set i to i + 1
            continue
        }
        if i == 4 {
            break
        }
        set acc to acc + a[i]
        set i to i + 1
    }
    // Zero-iteration loop
    start z at 5
    while z < a.length {
        set acc to acc + 100
        set z to z + 1
    }
    // Reverse traversal updating array
    start r at a.length
    while r > 0 {
        set a[r - 1] to a[r - 1] + 10
        set r to r - 1
    }
    // Nested 2D traversal with mutation
    start m: Array<Array<Byte, 2>, 2> at [[1, 2], [3, 4]]
    start row at 0
    while row < m.length {
        start col at 0
        while col < 2 {
            set m[row][col] to row * 2 + col + 2
            set col to col + 1
        }
        set row to row + 1
    }
    // acc = 1 + 2 + 4 = 7
    // a[0] = 11, a[4] = 15
    // msum = 2 + 3 + 4 + 5 = 14
    return acc + a[0] + a[4] + m[0][0] + m[0][1] + m[1][0] + m[1][1]
}
"#,
        "47",
    );
}

#[test]
fn signed_divisors_from_imported_generic_projections() {
    build_multi_module(
        "signed-projections",
        &[
            ("math.mai", "
                type N=integer where itself>=-100 && itself<=100
                bundle Box<T>{value:T}
                either Item<T>{Some{value:T} Empty}
                function identity<T>(x:T)->T{return x}
                function quotient(b:Box<N>,x:N)->N {
                    bind d to b.value
                    if d==0 {return 0}
                    return x / d
                }
                function remainder(item:Item<N>,x:N)->N {
                    if item==Item<N>.Empty {return 0}
                    bind d to item.value
                    if 0!=d {return x % d}
                    return 0
                }
                export function compute(t:Array<Array<N,1>,1>,x:N)->integer {
                    bind d to identity(t[0][0])
                    if d==0 {return 0}
                    return (x / d)*100 + quotient(Box<N>{value:d},x)*10 + remainder(Item<N>.Some{value:d},x)
                }"),
            ("main.mai", "import math function main()->integer{return math.compute([[-3]],-7)}"),
        ],
        "main.mai",
        "332",
    );
}

#[test]
fn native_arrays_cross_module_imports_and_exports() {
    build_multi_module(
        "cross-module-arrays",
        &[
            (
                "helper.mai",
                r#"
type Byte = natural where itself <= 255

export function make_seq(base: Byte) -> Array<Byte, 3> {
    if base <= 250 {
        return [base, base + 1, base + 2]
    }
    return [0, 0, 0]
}

export function sum3(xs: Array<Byte, 3>) -> natural {
    start i at 0
    start total at 0
    while i < xs.length {
        set total to total + xs[i]
        set i to i + 1
    }
    return total
}
"#,
            ),
            (
                "main.mai",
                r#"
import helper

function main() -> natural {
    bind arr to helper.make_seq(10)
    bind s1 to helper.sum3(arr)
    bind s2 to helper.sum3([1, 2, 3])
    return s1 + s2 + arr[2]
}
"#,
            ),
        ],
        "main.mai",
        "51",
    );

    // Exporting a module-local nominal composite in an array signature must fail closed.
    let dir = temp_dir("cross-module-reject-record");
    fs::write(
        dir.join("bad.mai"),
        "type Byte = natural where itself <= 255\nbundle Local { x: Byte }\nexport function f(a: Array<Local, 1>) -> natural { return a.length }",
    )
    .unwrap();
    fs::write(
        dir.join("main.mai"),
        "import bad\nfunction main() -> natural { return 0 }",
    )
    .unwrap();
    let res = Command::new(forge_bin())
        .args(["check"])
        .arg(dir.join("main.mai"))
        .output()
        .unwrap();
    assert!(!res.status.success());
    assert!(
        String::from_utf8_lossy(&res.stderr).contains("module-local nominal composites"),
        "{}",
        String::from_utf8_lossy(&res.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn native_arrays_capacity_and_loop_scaling() {
    // Compact source verification accepts large declared dimensions; native build rejects them.
    let dir = temp_dir("huge-dim");
    let huge = dir.join("huge.mai");
    fs::write(
        &huge,
        r#"
type Byte = natural where itself <= 255
function f(a: Array<Byte, 1000000000000>) -> natural {
    return a.length
}
function main() -> natural {
    return 0
}
"#,
    )
    .unwrap();
    let chk = Command::new(forge_bin())
        .args(["check"])
        .arg(&huge)
        .output()
        .unwrap();
    assert!(chk.status.success(), "compact source check should pass");
    let bld = Command::new(forge_bin())
        .args(["build"])
        .arg(&huge)
        .arg("-o")
        .arg(dir.join("huge.exe"))
        .output()
        .unwrap();
    assert!(
        !bld.status.success(),
        "native build must reject oversized array layout"
    );
    assert!(
        String::from_utf8_lossy(&bld.stderr).contains("capacity"),
        "{}",
        String::from_utf8_lossy(&bld.stderr)
    );

    // Nested dimension product exceeding the 4088-byte frame limit.
    let nested = dir.join("nested.mai");
    fs::write(
        &nested,
        r#"
type Byte = natural where itself <= 255
function f(a: Array<Array<Byte, 100>, 100>) -> natural { return a.length }
function main() -> natural { return 0 }
"#,
    )
    .unwrap();
    let bld2 = Command::new(forge_bin())
        .args(["build"])
        .arg(&nested)
        .arg("-o")
        .arg(dir.join("nested.exe"))
        .output()
        .unwrap();
    assert!(!bld2.status.success());

    // First unsupported byte layout (4089 > 4088).
    let first_unsup = dir.join("unsup.mai");
    fs::write(
        &first_unsup,
        r#"
type Byte = natural where itself <= 255
function f(a: Array<Byte, 4089>) -> natural { return a.length }
function main() -> natural { return 0 }
"#,
    )
    .unwrap();
    assert!(!Command::new(forge_bin())
        .args(["build"])
        .arg(&first_unsup)
        .arg("-o")
        .arg(dir.join("unsup.exe"))
        .output()
        .unwrap()
        .status
        .success());

    // Traversal code size must remain independent of array length (no unrolling).
    let make_loop = |n: usize| {
        format!(
            r#"
type Byte = natural where itself <= 255
function sum(a: Array<Byte, {n}>) -> natural {{
    start i at 0
    start acc at 0
    while i < a.length {{
        set acc to acc + a[i]
        set i to i + 1
    }}
    return acc
}}
function main() -> natural {{
    return 0
}}
"#
        )
    };
    let (img10, _) = build_run_and_verify("scale-10", &make_loop(10), "0");
    let (img200, _) = build_run_and_verify("scale-200", &make_loop(200), "0");
    let (_, size10, _, _) = locate_parts(&img10);
    let (_, size200, _, _) = locate_parts(&img200);
    assert_eq!(
        size10, size200,
        "loop traversal code size must be O(1) independent of array length"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn native_arrays_adversarial_mutations_rejected_even_with_valid_checksums() {
    let source = r#"
type U16Val = natural where itself <= 1000
type I8Val = integer where itself >= -100 && itself <= 100

function helper1(xs: Array<U16Val, 3>) -> natural {
    start i at 0
    start acc at 0
    while i < xs.length {
        set acc to acc + xs[i]
        set i to i + 1
    }
    return acc
}

function helper2(xs: Array<U16Val, 3>) -> natural {
    return xs[0]
}

function main() -> integer {
    start a: Array<U16Val, 3> at [100, 200, 300]
    bind snap to a
    set a[1] to 250
    bind neg: Array<I8Val, 2> to [-50, 25]
    bind r1 to helper1(a)
    bind r2 to helper2(snap)
    if r1 > r2 {
        return neg[0] + neg[1] + 1000
    }
    return 0
}
"#;
    let (base_img, _) = build_run_and_verify("adv-base", source, "975");
    let (leaf, leaf_size, proof_start, base) = locate_parts(&base_img);

    assert!(verify_bytes(&base_img).status.success());

    // Output-preserving mutation: replacing the guard-page probe with NOPs leaves
    // ordinary execution output unchanged, but Council must reject the artifact.
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let pos = code
            .windows(4)
            .position(|w| w == [0xc6, 0x04, 0x24, 0x00])
            .expect("guard-page probe must exist");
        code[pos..pos + 4].copy_from_slice(&[0x90, 0x90, 0x90, 0x90]);
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "removed guard-page probe / unsupported NOP must be rejected"
        );
    }

    // Mutate element stride: MOV ECX, 2 -> MOV ECX, 4.
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let pos = code
            .windows(5)
            .position(|w| w == [0xb9, 0x02, 0x00, 0x00, 0x00])
            .expect("stride=2 immediate must exist");
        code[pos + 1] = 0x04;
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "mutated element stride must be rejected"
        );
    }

    // Flip signed load extension: MOVSX RAX, byte [R10] -> MOVZX EAX, byte [R10].
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let pos = code
            .windows(4)
            .position(|w| w == [0x49, 0x0f, 0xbe, 0x02])
            .expect("signed I8 load must exist");
        code[pos..pos + 4].copy_from_slice(&[0x41, 0x0f, 0xb6, 0x02]);
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "flipped signed/unsigned load extension must be rejected"
        );
    }

    // Truncate aggregate copy extent: MOV ECX, 6 -> MOV ECX, 4.
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let pos = code
            .windows(5)
            .position(|w| w == [0xb9, 0x06, 0x00, 0x00, 0x00])
            .expect("copy_len=6 immediate must exist");
        code[pos + 1] = 0x04;
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "truncated aggregate copy extent must be rejected"
        );
    }

    // Redirect a CALL target away from its verified callee.
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let calls: Vec<usize> = code
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| (b == 0xe8 && i + 5 <= code.len()).then_some(i))
            .collect();
        assert!(calls.len() >= 2, "expected at least 2 CALL sites");
        let c0 = calls[0];
        let old_rel = i32::from_le_bytes(code[c0 + 1..c0 + 5].try_into().unwrap());
        let bad_rel = old_rel.wrapping_add(16);
        code[c0 + 1..c0 + 5].copy_from_slice(&bad_rel.to_le_bytes());
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "redirected CALL target must be rejected"
        );
    }

    // Corrupt a storage base address (LEA R10, [RSP + disp]).
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let pos = code
            .windows(4)
            .position(|w| w[0] == 0x4c && w[1] == 0x8d && w[2] == 0x54 && w[3] == 0x24)
            .expect("LEA R10, [RSP + disp8] must exist");
        code[pos + 4] = code[pos + 4].wrapping_add(2);
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "corrupted base address / aliased storage must be rejected"
        );
    }

    // Mutate declared dimension in embedded ArrayNativeProgram with recomputed digests.
    {
        let proof = &base_img[proof_start..base];
        let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
        let subject = &proof[68 + layout_len..];
        let ev_len = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
        let prog_str = String::from_utf8(subject[6 + ev_len..].to_vec()).unwrap();
        assert!(prog_str.contains("\"count\":3"));
        let mut mutated_subj = subject[..6 + ev_len].to_vec();
        mutated_subj.extend_from_slice(
            prog_str
                .replacen("\"count\":3", "\"count\":4", 1)
                .as_bytes(),
        );
        let img = rebuild_with_mutated_proof(&base_img, None, Some(mutated_subj));
        assert!(
            !verify_bytes(&img).status.success(),
            "mutated dimension in A1 program must be rejected even with recomputed digests"
        );
    }

    // Reorder FunctionLayout table in MachineProof with recomputed digests.
    {
        let proof = &base_img[proof_start..base];
        let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
        let mut layouts: Vec<serde_json::Value> =
            serde_json::from_slice(&proof[68..68 + layout_len]).unwrap();
        layouts.reverse();
        let new_layout_json = serde_json::to_vec(&layouts).unwrap();
        let img = rebuild_with_mutated_proof(&base_img, Some(new_layout_json), None);
        assert!(
            !verify_bytes(&img).status.success(),
            "reordered FunctionLayout table must be rejected"
        );
    }

    // Mismatched Inscription envelope version.
    {
        let mut img = base_img.clone();
        let footer_start = img.len() - 64;
        img[footer_start + 8..footer_start + 11].copy_from_slice(&[20, 13, 6]);
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "mismatched Inscription envelope version for A1 must be rejected"
        );
    }

    // Mutate memory load width without introducing any unsupported opcode:
    // LoadR10(U16) (41 0f b7 02, 4 bytes) -> LoadR10(U8) (41 0f b6 02, 4 bytes).
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let pos = code
            .windows(4)
            .position(|w| w == [0x41, 0x0f, 0xb7, 0x02])
            .expect("LoadR10(U16) must exist in base image");
        code[pos..pos + 4].copy_from_slice(&[0x41, 0x0f, 0xb6, 0x02]);
        resign_inscription(&mut img);
        let out = verify_bytes(&img);
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("mismatched ReadPath load width"),
            "expected memory-width rejection, got: {stderr}"
        );
    }

    // Mutate loop backedge JMP target.
    {
        let mut img = base_img.clone();
        let code = &mut img[leaf..leaf + leaf_size];
        let back_jmp = code
            .windows(5)
            .position(|w| w[0] == 0xe9 && i32::from_le_bytes([w[1], w[2], w[3], w[4]]) < 0)
            .expect("cyclic loop backedge JMP must exist");
        code[back_jmp + 1] = code[back_jmp + 1].wrapping_add(1);
        resign_inscription(&mut img);
        assert!(
            !verify_bytes(&img).status.success(),
            "mutated loop backedge target must be rejected"
        );
    }

    // Source-assisted verification rejects a modified source snapshot.
    {
        let dir = temp_dir("adv-source-mismatch");
        let exe = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
        let mai = dir.join("main.mai");
        fs::write(&exe, &base_img).unwrap();
        fs::write(&mai, source.replace("250", "251")).unwrap();
        let out = Command::new(forge_bin())
            .args(["verify"])
            .arg(&exe)
            .arg("--source")
            .arg(&mai)
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "verify --source must reject altered source file"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn native_arrays_adversarial_inactive_either_and_missing_bounds_rejected() {
    let dir = temp_dir("adv-either");
    let bad_either = dir.join("bad_either.mai");
    fs::write(
        &bad_either,
        r#"
type Byte = natural where itself <= 255
either E { A { x: Byte } B { y: Byte } }
function f(e: E) -> Byte {
    return e.x
}
function main() -> natural { return 0 }
"#,
    )
    .unwrap();
    let res = Command::new(forge_bin())
        .args(["build"])
        .arg(&bad_either)
        .arg("-o")
        .arg(dir.join("bad.exe"))
        .output()
        .unwrap();
    assert!(
        !res.status.success(),
        "reading inactive Either payload must be rejected"
    );

    let bad_bounds = dir.join("bad_bounds.mai");
    fs::write(
        &bad_bounds,
        r#"
type Byte = natural where itself <= 255
type Idx = natural where itself <= 4
function f(a: Array<Byte, 4>, i: Idx) -> Byte {
    return a[i]
}
function main() -> natural { return 0 }
"#,
    )
    .unwrap();
    let res2 = Command::new(forge_bin())
        .args(["build"])
        .arg(&bad_bounds)
        .arg("-o")
        .arg(dir.join("bad2.exe"))
        .output()
        .unwrap();
    assert!(
        !res2.status.success(),
        "off-by-one array index must be rejected"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn native_arrays_whole_replacement_preserves_preceding_state() {
    // Swapping two elements through whole-array replacement must produce [20, 10].
    build_run_and_verify(
        "swap-whole",
        r#"
type Byte = natural where itself <= 255

function main() -> natural {
    start a: Array<Byte, 2> at [10, 20]
    bind snap to a
    set a to [a[1], a[0]]
    return a[0] * 100 + a[1] + snap[0]
}
"#,
        "2020",
    );

    // Reversing four elements, swapping nested rows, bundle field swap, calls,
    // retained snapshots, and repeated whole-array replacement inside a loop.
    build_run_and_verify(
        "reverse-nested-loop-whole",
        r#"
type Byte = natural where itself <= 200

bundle Pair {
    left: Byte
    right: Byte
}

function bump(x: Byte) -> natural {
    return x + 1
}

function main() -> natural {
    start a: Array<Byte, 4> at [1, 2, 3, 4]
    bind before_rev to a
    set a to [a[3], a[2], a[1], a[0]]

    start m: Array<Array<Byte, 2>, 2> at [[10, 20], [30, 40]]
    set m to [m[1], m[0]]

    start p at Pair { left: 5 right: 9 }
    set p to Pair { left: p.right right: p.left }

    start ring: Array<Byte, 2> at [7, 13]
    start i at 0
    while i < 3 {
        set ring to [ring[1], ring[0]]
        set i to i + 1
    }

    // a = [4, 3, 2, 1], before_rev = [1, 2, 3, 4]
    // m = [[30, 40], [10, 20]]
    // p = { left: 9, right: 5 }
    // ring after 3 swaps = [13, 7]
    // bump(a[0]) = 5
    return a[0] + before_rev[0] + m[0][1] + m[1][0] + p.left + ring[0] + bump(a[0])
}
"#,
        "82",
    );
}

#[test]
fn native_arrays_temporary_isolation_and_independent_correspondence_rejections() {
    // Program with two simultaneously live scalar temps (binary left operand + nested read)
    // and an unrefined >8-bit array leaf + signed comparison.
    let source = r#"
type U16Val = natural where itself <= 1000
type I16Val = integer where itself >= -500 && itself <= 500

function sum_pair(x: U16Val, y: U16Val) -> natural {
    return (x + 1) + (y + 2)
}

function main() -> integer {
    bind a: Array<U16Val, 2> to [400, 500]
    bind s: Array<I16Val, 2> to [-300, 200]
    bind v to sum_pair(a[0], a[1])
    if s[0] < s[1] {
        return s[0] + 1000
    }
    return 0
}
"#;
    let (base_img, _) = build_run_and_verify("temp-and-corr-base", source, "700");
    let (leaf, _, proof_start, base) = locate_parts(&base_img);

    // Overlapping live temporary mutation: locate the two distinct 64-bit operand temp
    // stores inside `sum_pair` (function 1, which has no calls) for `(x + 1) + (y + 2)`
    // and redirect the inner store+reload to clobber the outer live temp's stack offset.
    {
        let mut img = base_img.clone();
        let proof = &base_img[proof_start..base];
        let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
        let layouts: Vec<serde_json::Value> =
            serde_json::from_slice(&proof[68..68 + layout_len]).unwrap();
        let fn1_off = layouts[1]["offset"].as_u64().unwrap() as usize;
        let fn1_size = layouts[1]["size"].as_u64().unwrap() as usize;
        let code = &mut img[leaf + fn1_off..leaf + fn1_off + fn1_size];
        let stores: Vec<(usize, u8)> = code
            .windows(5)
            .enumerate()
            .filter_map(|(i, w)| (w[0..4] == [0x48, 0x89, 0x44, 0x24]).then_some((i, w[4])))
            .collect();
        // In `(x + 1) + (y + 2)`: store[0] is `(x)` for `x + 1`, store[1] is `(x + 1)` (outer),
        // store[2] is `(y)` for `y + 2` (inner, while store[1] is simultaneously live!).
        assert!(
            stores.len() >= 3,
            "expected at least 3 64-bit operand temp stores in sum_pair"
        );
        let outer_disp = stores[1].1;
        let inner_store_pos = stores[2].0;
        let inner_disp = stores[2].1;
        assert_ne!(outer_disp, inner_disp);
        code[inner_store_pos + 4] = outer_disp;
        let reload_rel = code[inner_store_pos + 5..]
            .windows(5)
            .position(|w| w == [0x48, 0x8b, 0x44, 0x24, inner_disp])
            .expect("inner operand temp reload must exist");
        code[inner_store_pos + 5 + reload_rel + 4] = outer_disp;
        resign_inscription(&mut img);
        let out = verify_bytes(&img);
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("overlapping live temporary"),
            "expected live temporary isolation rejection, got: {stderr}"
        );
    }

    // 2. Independent correspondence rejection: weaken claimed IntRep U16 -> U8 in A1 program
    //    (serialized JSON and digests remain valid, but representation is insufficient for U16Val).
    {
        let proof = &base_img[proof_start..base];
        let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
        let subject = &proof[68 + layout_len..];
        let ev_len = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
        let prog_str = String::from_utf8(subject[6 + ev_len..].to_vec()).unwrap();
        assert!(prog_str.contains("\"U16\""));
        let mut mutated_subj = subject[..6 + ev_len].to_vec();
        mutated_subj.extend_from_slice(prog_str.replacen("\"U16\"", "\"U8\"", 1).as_bytes());
        let img = rebuild_with_mutated_proof(&base_img, None, Some(mutated_subj));
        let out = verify_bytes(&img);
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("representation") || stderr.contains("disagrees"),
            "expected independent representation rejection, got: {stderr}"
        );
    }

    // 3. Independent correspondence rejection: flip signed comparison flag in A1 program.
    {
        let proof = &base_img[proof_start..base];
        let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
        let subject = &proof[68 + layout_len..];
        let ev_len = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
        let prog_str = String::from_utf8(subject[6 + ev_len..].to_vec()).unwrap();
        assert!(prog_str.contains("\"signed\":true"));
        let mut mutated_subj = subject[..6 + ev_len].to_vec();
        mutated_subj.extend_from_slice(
            prog_str
                .replacen("\"signed\":true", "\"signed\":false", 1)
                .as_bytes(),
        );
        let img = rebuild_with_mutated_proof(&base_img, None, Some(mutated_subj));
        let out = verify_bytes(&img);
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("signedness"),
            "expected independent comparison signedness rejection, got: {stderr}"
        );
    }
}

#[test]
fn native_arrays_long_copy_chain_and_bidirectional_widening() {
    // 80-step copy chain exceeds the historical 64-iteration cap with a 16-bit value (1000).
    let mut chain = String::from("function main() -> natural {\n    bind b0 to [1000, 2000]\n");
    for i in 1..=80 {
        chain.push_str(&format!("    bind b{i} to b{}\n", i - 1));
    }
    chain.push_str("    return b80[0] + b80[1]\n}\n");
    build_run_and_verify("copy-chain-80", &chain, "3000");

    // Bidirectional widening: narrow array [10, 20] copied into wide array [100000, 200000]
    // and vice versa must unify layouts cleanly across U8/U16/U32 boundaries.
    build_run_and_verify(
        "bidir-widen",
        r#"
function main() -> natural {
    start narrow at [10, 20]
    start wide at [100000, 200000]
    set wide to narrow
    set narrow to [50000, 60000]
    return wide[0] + wide[1] + narrow[0]
}
"#,
        "50030",
    );
}

#[test]
fn native_arrays_evidence_validation_and_comments_whitespace() {
    // Multi-module project with line comments, block comments, tabs, and blank lines.
    build_multi_module(
        "comments-and-ws",
        &[
            (
                "lib.mai",
                "// leading comment\n\ttype Byte = natural where itself <= 255\n/* block\n   comment */\nexport function first(xs: Array<Byte, 2>) -> Byte {\n\treturn xs[0] // trailing\n}\n",
            ),
            (
                "main.mai",
                "/* entry */ import lib\n\nfunction main() -> natural {\n\tbind xs: Array<natural, 2> to [12, 34]\n\treturn lib.first([7, 8]) + xs[1]\n}\n",
            ),
        ],
        "main.mai",
        "41",
    );

    // Negative evidence mutations on a valid artifact (with recomputed digests).
    let (base_img, _) = build_run_and_verify(
        "ev-mut-base",
        "function main() -> natural { bind a to [1, 2] return a[0] + a[1] }",
        "3",
    );
    let (_, _, proof_start, base) = locate_parts(&base_img);
    let proof = &base_img[proof_start..base];
    let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    let subject = &proof[68 + layout_len..];
    let ev_len = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
    let prog_bytes = &subject[6 + ev_len..];
    let ev_str = String::from_utf8(subject[6..6 + ev_len].to_vec()).unwrap();

    let rebuild_ev_str = |mutated_ev_json: String| -> Vec<u8> {
        let ev_b = mutated_ev_json.into_bytes();
        let mut new_subj = Vec::with_capacity(6 + ev_b.len() + prog_bytes.len());
        new_subj.extend_from_slice(b"A1");
        new_subj.extend_from_slice(&(ev_b.len() as u32).to_le_bytes());
        new_subj.extend_from_slice(&ev_b);
        new_subj.extend_from_slice(prog_bytes);
        rebuild_with_mutated_proof(&base_img, None, Some(new_subj))
    };

    // Non-canonical source spelling (embedded comment in public_spelling).
    {
        let mutated = ev_str.replacen("\"source\":\"", "\"source\":\"/*c*/", 1);
        let out = verify_bytes(&rebuild_ev_str(mutated));
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("canonical public spelling"),
            "expected canonical public spelling error, got: {stderr}"
        );
    }

    // Forged module `names` metadata on entry module.
    {
        let mutated = ev_str.replacen("\"names\":[]", "\"names\":[\"forged\"]", 1);
        let out = verify_bytes(&rebuild_ev_str(mutated));
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("module names disagree"),
            "expected module names error, got: {stderr}"
        );
    }

    // Non-canonical entry start offset.
    {
        let mutated = ev_str.replacen("\"start\":0", "\"start\":4", 1);
        let out = verify_bytes(&rebuild_ev_str(mutated));
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("non-canonical array module source offset"),
            "expected offset error, got: {stderr}"
        );
    }

    // Unreachable extra module in embedded project evidence.
    {
        let ev_val: serde_json::Value = serde_json::from_str(&ev_str).unwrap();
        let m0_len = ev_val["modules"][0]["source"].as_str().unwrap().len();
        let extra = format!(
            ",{{\"names\":[],\"start\":{},\"source\":\"function extra() -> natural {{ return 0 }}\",\"imports\":{{}}}}]}}",
            m0_len + 1
        );
        let mutated = ev_str.replacen("]}", &extra, 1);
        let out = verify_bytes(&rebuild_ev_str(mutated));
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("unreachable module"),
            "expected unreachable module error, got: {stderr}"
        );
    }
}

#[test]
fn native_arrays_project_wide_generic_specialization_budget_and_zero_frame_calls() {
    // Zero-frame calling wrapper (no locals, no params, makes a 0-arg CALL) must
    // preserve 16-byte ABI stack alignment on both Windows x64 and Linux x86-64.
    build_run_and_verify(
        "zero-frame-call",
        r#"
function leaf() -> natural {
    bind a to [40, 2]
    return a[0] + a[1]
}
function wrap() -> natural {
    return leaf()
}
function main() -> natural {
    return wrap()
}
"#,
        "42",
    );

    // Multi-module project where each imported module stays under the 1,024 specialization limit
    // (520 + 520 = 1,040 distinct specializations total) must fail on the project specialization cap.
    let make_gen_module = |prefix: &str, count: usize| -> String {
        let mut s = String::new();
        for i in 0..count {
            s.push_str(&format!("type {prefix}{i} = natural where itself <= 10\n"));
        }
        s.push_str("function id<T>(x: T) -> T { return x }\n");
        s.push_str("export function run() -> natural {\n    bind a to [1]\n");
        for i in 0..count {
            s.push_str(&format!("    bind v{i}: {prefix}{i} to id(1)\n"));
        }
        s.push_str("    return a[0]\n}\n");
        s
    };
    let dir = temp_dir("proj-spec-budget");
    fs::write(dir.join("lib1.mai"), make_gen_module("L", 520)).unwrap();
    fs::write(dir.join("lib2.mai"), make_gen_module("M", 520)).unwrap();
    fs::write(
        dir.join("main.mai"),
        "import lib1\nimport lib2\nfunction main() -> natural { return lib1.run() + lib2.run() }\n",
    )
    .unwrap();
    let res = Command::new(forge_bin())
        .args(["--json", "check"])
        .arg(dir.join("main.mai"))
        .output()
        .unwrap();
    assert!(
        !res.status.success(),
        "collective 1,040 generic specializations across two modules must fail project budget"
    );
    let stderr = String::from_utf8_lossy(&res.stderr);
    assert!(
        stderr.contains("F1502") && stderr.contains("specialization"),
        "expected F1502 specialization budget rejection, got: {stderr}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn native_arrays_partial_binding_isolation_during_construction() {
    // Positive control: fresh aggregate binding whose later element executes arithmetic
    // and function calls after earlier elements have been physically written.
    let source = r#"
type U16Val = natural where itself <= 1000

function helper(v: U16Val) -> natural {
    return v + 5
}

function main() -> natural {
    bind x: U16Val to 100
    bind y: U16Val to 200
    bind arr: Array<natural, 3> to [x, (x + 1) + (y + 2), helper(y)]
    return arr[0] + arr[1] + arr[2]
}
"#;
    let (base_img, _) = build_run_and_verify("partial-bind-iso", source, "608");
    let (leaf, _, proof_start, base) = locate_parts(&base_img);

    // Negative mutation: inside `main` (function 0), locate the first U16 element store
    // of `arr[0]` (`66 89 44 24 disp8`), then find the first 64-bit arithmetic temp store
    // (`48 89 44 24 disp8`) during `arr[1]`'s `(x + 1) + (y + 2)` and redirect that temp
    // store (and its reload) to clobber `arr[0]`'s stack offset while `arr` is still
    // partially initialized.
    let proof = &base_img[proof_start..base];
    let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    let layouts: Vec<serde_json::Value> =
        serde_json::from_slice(&proof[68..68 + layout_len]).unwrap();
    let main_off = layouts[0]["offset"].as_u64().unwrap() as usize;
    let main_size = layouts[0]["size"].as_u64().unwrap() as usize;

    let mut img = base_img.clone();
    let code = &mut img[leaf + main_off..leaf + main_off + main_size];
    // Find U16 stores (`MOV [RSP + disp], AX`): store 0 = `x`, store 1 = `y`, store 2 = `arr[0]`.
    // Handle both disp=0 (`66 89 04 24`, System V AMD64) and disp8 (`66 89 44 24 disp8`).
    let mut u16_stores: Vec<(usize, usize, u8)> = Vec::new();
    let mut i = 0;
    while i + 4 <= code.len() {
        if code[i..i + 4] == [0x66, 0x89, 0x04, 0x24] {
            u16_stores.push((i, 4, 0));
            i += 4;
        } else if i + 5 <= code.len() && code[i..i + 4] == [0x66, 0x89, 0x44, 0x24] {
            u16_stores.push((i, 5, code[i + 4]));
            i += 5;
        } else {
            i += 1;
        }
    }
    assert!(
        u16_stores.len() >= 3,
        "expected U16 stores for x, y, and arr[0]"
    );
    let (arr0_pos, arr0_len, arr0_disp) = u16_stores[2];
    // Find the first 64-bit temp store after `arr[0]`'s store.
    let (rel_tmp, tmp_disp) = code[arr0_pos + arr0_len..]
        .windows(5)
        .enumerate()
        .find_map(|(j, w)| (w[0..4] == [0x48, 0x89, 0x44, 0x24]).then_some((j, w[4])))
        .expect("expected 64-bit arithmetic temp store while initializing arr[1]");
    let tmp_pos = arr0_pos + arr0_len + rel_tmp;
    assert_ne!(tmp_disp, arr0_disp);
    code[tmp_pos + 4] = arr0_disp;
    let reload_rel = code[tmp_pos + 5..]
        .windows(5)
        .position(|w| w == [0x48, 0x8b, 0x44, 0x24, tmp_disp])
        .expect("expected reload of 64-bit arithmetic temp");
    code[tmp_pos + 5 + reload_rel + 4] = arr0_disp;
    resign_inscription(&mut img);

    let out = verify_bytes(&img);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("overlapping live temporary"),
        "expected partial-binding live temporary isolation rejection, got: {stderr}"
    );
}

#[test]
fn native_arrays_entry_rooted_reachability_and_multi_level_imports() {
    // Positive: diamond shared dependency + multi-level canonical discovery.
    build_multi_module(
        "diamond-imports",
        &[
            (
                "shared.mai",
                "type Byte = natural where itself <= 255\nexport function base() -> Array<Byte, 2> { return [3, 4] }\n",
            ),
            (
                "left.mai",
                "import shared\nexport function get_left() -> natural { bind a to shared.base() return a[0] }\n",
            ),
            (
                "right.mai",
                "import shared\nexport function get_right() -> natural { bind a to shared.base() return a[1] }\n",
            ),
            (
                "main.mai",
                "import left\nimport right\nfunction main() -> natural { return left.get_left() + right.get_right() }\n",
            ),
        ],
        "main.mai",
        "7",
    );

    // Negative: disconnected self-referencing module & disconnected 2-module cycle.
    // Both have valid canonical offsets, valid public_spelling, valid imports, and valid
    // `names` metadata so ONLY entry-rooted reachability fails.
    let (base_img, _) = build_run_and_verify(
        "reach-base",
        "function main() -> natural { bind a to [1, 2] return a[0] + a[1] }",
        "3",
    );
    let (_, _, proof_start, base) = locate_parts(&base_img);
    let proof = &base_img[proof_start..base];
    let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    let subject = &proof[68 + layout_len..];
    let ev_len = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
    let prog_bytes = &subject[6 + ev_len..];
    let ev_str = String::from_utf8(subject[6..6 + ev_len].to_vec()).unwrap();
    let ev_val: serde_json::Value = serde_json::from_str(&ev_str).unwrap();
    let m0_len = ev_val["modules"][0]["source"].as_str().unwrap().len();

    let rebuild_ev_str = |mutated_ev_json: String| -> Vec<u8> {
        let ev_b = mutated_ev_json.into_bytes();
        let mut new_subj = Vec::with_capacity(6 + ev_b.len() + prog_bytes.len());
        new_subj.extend_from_slice(b"A1");
        new_subj.extend_from_slice(&(ev_b.len() as u32).to_le_bytes());
        new_subj.extend_from_slice(&ev_b);
        new_subj.extend_from_slice(prog_bytes);
        rebuild_with_mutated_proof(&base_img, None, Some(new_subj))
    };

    // Disconnected self-referencing module (module 1 imports itself).
    {
        let ghost_src = "import ghost function g() -> natural { return 0 }";
        let extra = format!(
            ",{{\"names\":[\"ghost\"],\"start\":{},\"source\":\"{ghost_src}\",\"imports\":{{\"ghost\":1}}}}]}}",
            m0_len + 1
        );
        let mutated = ev_str.replacen("]}", &extra, 1);
        let out = verify_bytes(&rebuild_ev_str(mutated));
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("unreachable module"),
            "expected unreachable module rejection for self-loop, got: {stderr}"
        );
    }

    // Disconnected 2-module component (module 1 <-> module 2).
    {
        let m1_src = "import m2 function f1() -> natural { return 0 }";
        let m2_src = "import m1 function f2() -> natural { return 0 }";
        let m1_start = m0_len + 1;
        let m2_start = m1_start + m1_src.len() + 1;
        let extra = format!(
            ",{{\"names\":[\"m1\"],\"start\":{m1_start},\"source\":\"{m1_src}\",\"imports\":{{\"m2\":2}}}},{{\"names\":[\"m2\"],\"start\":{m2_start},\"source\":\"{m2_src}\",\"imports\":{{\"m1\":1}}}}]}}"
        );
        let mutated = ev_str.replacen("]}", &extra, 1);
        let out = verify_bytes(&rebuild_ev_str(mutated));
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("unreachable module"),
            "expected unreachable module rejection for disconnected cycle, got: {stderr}"
        );
    }
}

#[test]
fn native_arrays_standalone_verify_proven_solver_free_with_positive_control() {
    let dir = temp_dir("z3-positive-control");
    let mai = dir.join("main.mai");
    let exe = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let source = r#"
type Byte = natural where itself <= 255

function main() -> natural {
    bind a: Array<Byte, 2> to [10, 20]
    return a[0] + a[1]
}
"#;
    fs::write(&mai, source).unwrap();

    // Positive control: prove that solver acquisition is rejected specifically for
    // runtime Z3 substitution under the exact same `MAIRON_Z3` environment used for
    // standalone `forge verify`.
    let blocked = || {
        let mut cmd = Command::new(forge_bin());
        cmd.env("MAIRON_Z3", unavailable_z3_path())
            .env_remove("FORGE_TRUSTED_Z3")
            .env_remove("FORGE_TRUSTED_Z3_SHA256");
        cmd
    };
    common::assert_substitution_rejected(&mai, blocked);

    // Build with the normal trusted toolchain, then delete the source file and verify
    // standalone under the exact same solver-blocking environment.
    let build = Command::new(forge_bin())
        .args(["--json", "build"])
        .arg(&mai)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(mai.exists());
    fs::remove_file(&mai).unwrap();
    assert!(!mai.exists());

    let standalone = blocked()
        .args(["--json", "verify"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        standalone.status.success(),
        "standalone verify must succeed under solver-blocking MAIRON_Z3 env:\n{}",
        String::from_utf8_lossy(&standalone.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn native_arrays_either_active_payload_representations_and_unconstructed_variants() {
    // Active unrefined natural Either payloads requiring U8 (42), U16 (1000),
    // U32 (200000), U64 (5000000000), and Array<natural, 2> ([2000, 3000]), plus an
    // unconstructed alternative (`Unused`) and refined Either across calls, generics,
    // conditional selection, and loop accumulation. Unrefined payloads are recovered
    // both directly and via indexed reads from `items` so array storage preserves
    // active alternatives and full numerical widths.
    let nat_source = r#"
type U16Val = natural where itself <= 2000
type U32Val = natural where itself <= 300000

either NatValue {
    Tiny { t: natural }
    Small { v: natural }
    Wide { w: natural }
    Huge { h: natural }
    WithArr { xs: Array<natural, 2> }
    Unused { z: natural }
}

either RefinedNat {
    Small { v: U16Val }
    Wide { w: U32Val }
}

function relay(x: RefinedNat) -> RefinedNat {
    return x
}

function id_val<T>(x: T) -> T {
    return x
}

function main() -> natural {
    start cur at NatValue.Small { v: 1000 }
    bind snap to cur
    set cur to NatValue.Huge { h: 5000000000 }

    bind wide_val to NatValue.Wide { w: 200000 }
    bind wide_copy to wide_val
    bind tiny_val to NatValue.Tiny { t: 42 }

    start ref_branch at RefinedNat.Small { v: 1200 }
    if 1 > 2 {
        set ref_branch to RefinedNat.Small { v: 1300 }
    } else {
        set ref_branch to RefinedNat.Wide { w: 150000 }
    }

    bind passed to relay(RefinedNat.Small { v: 1200 })
    bind gen_v to id_val(ref_branch)
    bind arr_holder to NatValue.WithArr { xs: [2000, 3000] }

    bind items to [snap, cur, wide_copy, tiny_val]
    bind e0 to items[0]
    bind e1 to items[1]
    bind e2 to items[2]
    bind e3 to items[3]
    bind ref_items to [passed, gen_v]
    bind r0 to ref_items[0]
    bind r1 to ref_items[1]

    start total at 0
    if snap == NatValue.Small {
        set total to total + snap.v
    }
    if cur == NatValue.Huge {
        set total to total + cur.h
    }
    if wide_copy == NatValue.Wide {
        set total to total + wide_copy.w
    }
    if tiny_val == NatValue.Tiny {
        set total to total + tiny_val.t
    }
    if e0 == NatValue.Small {
        set total to total + e0.v
    }
    if e1 == NatValue.Huge {
        set total to total + e1.h
    }
    if e2 == NatValue.Wide {
        set total to total + e2.w
    }
    if e3 == NatValue.Tiny {
        set total to total + e3.t
    }
    if r0 == RefinedNat.Small {
        set total to total + r0.v
    }
    if r1 == RefinedNat.Wide {
        set total to total + r1.w
    }
    if arr_holder == NatValue.WithArr {
        set total to total + arr_holder.xs[0] + arr_holder.xs[1]
    }
    start loop_acc at 0
    start i at 0
    while i < 2 {
        if r0 == RefinedNat.Small {
            set loop_acc to loop_acc + r0.v
        }
        set i to i + 1
    }
    return total + loop_acc + items.length
}
"#;
    // Direct unrefined: 1000 + 5000000000 + 200000 + 42 = 5000201042
    // Indexed unrefined from `items`: 1000 + 5000000000 + 200000 + 42 = 5000201042
    // Refined + payload array + loop + length: 1200 + 150000 + (2000 + 3000) + 2*1200 + 4 = 158604
    // Total = 10000560688
    let (base_img, _) =
        build_run_and_verify("either-unrefined-nat-reps", nat_source, "10000560688");

    // Active unrefined signed integer Either payloads requiring I8 (-50), I16 (-500),
    // I32 (-100000), I64 (-5000000000), and Array<integer, 2> ([-2000, 3000]), plus an
    // unconstructed alternative (`Unused`) and refined signed Either across calls,
    // generics, conditional selection, and loop accumulation.
    let signed_source = r#"
type I16Val = integer where itself >= -2000 && itself <= 2000
type I32Val = integer where itself >= -200000 && itself <= 200000

either SignedValue {
    Tiny { t: integer }
    Small { s: integer }
    Wide { sw: integer }
    Huge { sh: integer }
    WithArr { xs: Array<integer, 2> }
    Unused { z: integer }
}

either RefinedSigned {
    Small { s: I16Val }
    Wide { sw: I32Val }
}

function relay(x: RefinedSigned) -> RefinedSigned {
    return x
}

function id_val<T>(x: T) -> T {
    return x
}

function main() -> integer {
    start cur at SignedValue.Small { s: -500 }
    bind snap to cur
    set cur to SignedValue.Huge { sh: -5000000000 }

    bind wide_val to SignedValue.Wide { sw: -100000 }
    bind wide_copy to wide_val
    bind tiny_val to SignedValue.Tiny { t: -50 }

    start ref_branch at RefinedSigned.Small { s: -1200 }
    if 1 > 2 {
        set ref_branch to RefinedSigned.Small { s: -1300 }
    } else {
        set ref_branch to RefinedSigned.Wide { sw: -150000 }
    }

    bind passed to relay(RefinedSigned.Small { s: -1200 })
    bind gen_v to id_val(ref_branch)
    bind arr_holder to SignedValue.WithArr { xs: [-2000, 3000] }

    bind items to [snap, cur, wide_copy, tiny_val]
    bind e0 to items[0]
    bind e1 to items[1]
    bind e2 to items[2]
    bind e3 to items[3]
    bind ref_items to [passed, gen_v]
    bind r0 to ref_items[0]
    bind r1 to ref_items[1]

    start total: integer at 0
    if snap == SignedValue.Small {
        set total to total + snap.s
    }
    if cur == SignedValue.Huge {
        set total to total + cur.sh
    }
    if wide_copy == SignedValue.Wide {
        set total to total + wide_copy.sw
    }
    if tiny_val == SignedValue.Tiny {
        set total to total + tiny_val.t
    }
    if e0 == SignedValue.Small {
        set total to total + e0.s
    }
    if e1 == SignedValue.Huge {
        set total to total + e1.sh
    }
    if e2 == SignedValue.Wide {
        set total to total + e2.sw
    }
    if e3 == SignedValue.Tiny {
        set total to total + e3.t
    }
    if r0 == RefinedSigned.Small {
        set total to total + r0.s
    }
    if r1 == RefinedSigned.Wide {
        set total to total + r1.sw
    }
    if arr_holder == SignedValue.WithArr {
        set total to total + arr_holder.xs[0] + arr_holder.xs[1]
    }
    start loop_acc: integer at 0
    start i at 0
    while i < 2 {
        if r0 == RefinedSigned.Small {
            set loop_acc to loop_acc + r0.s
        }
        set i to i + 1
    }
    if items.length == 4 {
        return total + loop_acc
    }
    return 0
}
"#;
    // Direct unrefined: -500 + -5000000000 + -100000 + -50 = -5000100550
    // Indexed unrefined from `items`: -500 + -5000000000 + -100000 + -50 = -5000100550
    // Refined + payload array + loop: -1200 + -150000 + (-2000 + 3000) + 2*-1200 = -152600
    // Total = -10000353700
    let _ = build_run_and_verify(
        "either-unrefined-signed-reps",
        signed_source,
        "-10000353700",
    );

    // Positive control: the unmutated artifact verifies standalone.
    assert!(
        verify_bytes(&base_img).status.success(),
        "positive control: original artifact must verify standalone"
    );

    // Order-preserving JSON AST so the embedded canonical A1 program can be traversed
    // and mutated strictly by semantic identity without reordering object keys.
    #[derive(Clone, Debug, PartialEq, Eq)]
    enum JsonNode {
        Null,
        Bool(bool),
        Num(String),
        Str(String),
        Arr(Vec<JsonNode>),
        Obj(Vec<(String, JsonNode)>),
    }

    fn parse_json(src: &str) -> JsonNode {
        struct Parser<'a> {
            bytes: &'a [u8],
            pos: usize,
        }
        impl<'a> Parser<'a> {
            fn skip_ws(&mut self) {
                while self.pos < self.bytes.len()
                    && matches!(self.bytes[self.pos], b' ' | b'\n' | b'\r' | b'\t')
                {
                    self.pos += 1;
                }
            }
            fn parse_str(&mut self) -> String {
                assert_eq!(self.bytes[self.pos], b'"');
                let start = self.pos;
                self.pos += 1;
                while self.pos < self.bytes.len() {
                    if self.bytes[self.pos] == b'\\' {
                        self.pos += 2;
                    } else if self.bytes[self.pos] == b'"' {
                        self.pos += 1;
                        return serde_json::from_str(
                            std::str::from_utf8(&self.bytes[start..self.pos]).unwrap(),
                        )
                        .unwrap();
                    } else {
                        self.pos += 1;
                    }
                }
                panic!("unterminated JSON string");
            }
            fn parse_val(&mut self) -> JsonNode {
                self.skip_ws();
                match self.bytes[self.pos] {
                    b'{' => {
                        self.pos += 1;
                        let mut entries = Vec::new();
                        self.skip_ws();
                        if self.bytes[self.pos] != b'}' {
                            loop {
                                self.skip_ws();
                                let k = self.parse_str();
                                self.skip_ws();
                                assert_eq!(self.bytes[self.pos], b':');
                                self.pos += 1;
                                let v = self.parse_val();
                                entries.push((k, v));
                                self.skip_ws();
                                if self.bytes[self.pos] == b',' {
                                    self.pos += 1;
                                } else {
                                    break;
                                }
                            }
                        }
                        assert_eq!(self.bytes[self.pos], b'}');
                        self.pos += 1;
                        JsonNode::Obj(entries)
                    }
                    b'[' => {
                        self.pos += 1;
                        let mut items = Vec::new();
                        self.skip_ws();
                        if self.bytes[self.pos] != b']' {
                            loop {
                                items.push(self.parse_val());
                                self.skip_ws();
                                if self.bytes[self.pos] == b',' {
                                    self.pos += 1;
                                } else {
                                    break;
                                }
                            }
                        }
                        assert_eq!(self.bytes[self.pos], b']');
                        self.pos += 1;
                        JsonNode::Arr(items)
                    }
                    b'"' => JsonNode::Str(self.parse_str()),
                    b't' => {
                        assert_eq!(&self.bytes[self.pos..self.pos + 4], b"true");
                        self.pos += 4;
                        JsonNode::Bool(true)
                    }
                    b'f' => {
                        assert_eq!(&self.bytes[self.pos..self.pos + 5], b"false");
                        self.pos += 5;
                        JsonNode::Bool(false)
                    }
                    b'n' => {
                        assert_eq!(&self.bytes[self.pos..self.pos + 4], b"null");
                        self.pos += 4;
                        JsonNode::Null
                    }
                    _ => {
                        let start = self.pos;
                        while self.pos < self.bytes.len()
                            && matches!(
                                self.bytes[self.pos],
                                b'-' | b'+' | b'0'..=b'9' | b'.' | b'e' | b'E'
                            )
                        {
                            self.pos += 1;
                        }
                        JsonNode::Num(
                            std::str::from_utf8(&self.bytes[start..self.pos])
                                .unwrap()
                                .to_owned(),
                        )
                    }
                }
            }
        }
        let mut p = Parser {
            bytes: src.as_bytes(),
            pos: 0,
        };
        let node = p.parse_val();
        p.skip_ws();
        assert_eq!(p.pos, p.bytes.len());
        node
    }

    fn emit_json(node: &JsonNode, out: &mut String) {
        match node {
            JsonNode::Null => out.push_str("null"),
            JsonNode::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            JsonNode::Num(n) => out.push_str(n),
            JsonNode::Str(s) => out.push_str(&serde_json::to_string(s).unwrap()),
            JsonNode::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    emit_json(item, out);
                }
                out.push(']');
            }
            JsonNode::Obj(entries) => {
                out.push('{');
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push_str(&serde_json::to_string(k).unwrap());
                    out.push(':');
                    emit_json(v, out);
                }
                out.push('}');
            }
        }
    }

    fn obj_get<'a>(entries: &'a [(String, JsonNode)], key: &str) -> Option<&'a JsonNode> {
        entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    fn obj_get_mut<'a>(
        entries: &'a mut [(String, JsonNode)],
        key: &str,
    ) -> Option<&'a mut JsonNode> {
        entries.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    // Extract the embedded canonical A1 program and parse it into the order-preserving AST.
    let (_, _, proof_start, base) = locate_parts(&base_img);
    let proof = &base_img[proof_start..base];
    let layout_len = u32::from_le_bytes(proof[64..68].try_into().unwrap()) as usize;
    let subject = &proof[68 + layout_len..];
    let ev_len = u32::from_le_bytes(subject[2..6].try_into().unwrap()) as usize;
    let prog_str = String::from_utf8(subject[6 + ev_len..].to_vec()).unwrap();
    let mut prog_node = parse_json(&prog_str);
    let mut roundtrip = String::with_capacity(prog_str.len());
    emit_json(&prog_node, &mut roundtrip);
    assert_eq!(
        roundtrip, prog_str,
        "JSON AST must preserve canonical order"
    );

    // Unambiguously identify (NatValue declaration, Small variant, v field) from the
    // unique `Build` node constructing `NatValue.Small { v: 1000 }` in the A1 program.
    fn find_target_either_ids(node: &JsonNode, found: &mut Vec<(String, String, String)>) {
        match node {
            JsonNode::Obj(entries) => {
                if let Some(JsonNode::Obj(build_obj)) = obj_get(entries, "Build") {
                    if let (
                        Some(JsonNode::Obj(ty_obj)),
                        Some(JsonNode::Num(var_idx_str)),
                        Some(JsonNode::Arr(build_fields)),
                    ) = (
                        obj_get(build_obj, "ty"),
                        obj_get(build_obj, "variant"),
                        obj_get(build_obj, "fields"),
                    ) {
                        if build_fields.len() == 1 {
                            if let JsonNode::Arr(bf_pair) = &build_fields[0] {
                                if let (
                                    Some(JsonNode::Num(field_id)),
                                    Some(JsonNode::Obj(expr_obj)),
                                ) = (bf_pair.first(), bf_pair.get(1))
                                {
                                    let is_nat_1000 = matches!(
                                        obj_get(expr_obj, "Constant"),
                                        Some(JsonNode::Obj(c))
                                            if obj_get(c, "value") == Some(&JsonNode::Num("1000".into()))
                                                && obj_get(c, "family") == Some(&JsonNode::Str("Natural".into()))
                                    );
                                    if is_nat_1000 {
                                        if let Some(JsonNode::Obj(either_obj)) =
                                            obj_get(ty_obj, "Either")
                                        {
                                            let decl_id = match obj_get(either_obj, "declaration") {
                                                Some(JsonNode::Num(d)) => d.clone(),
                                                _ => panic!("Either must carry declaration id"),
                                            };
                                            let var_idx: usize = var_idx_str.parse().unwrap();
                                            let JsonNode::Arr(variants) =
                                                obj_get(either_obj, "variants")
                                                    .expect("Either must carry variants")
                                            else {
                                                panic!("Either variants must be an array");
                                            };
                                            let JsonNode::Arr(vpair) = &variants[var_idx] else {
                                                panic!("Either variant entry must be a pair");
                                            };
                                            let JsonNode::Num(var_id) = &vpair[0] else {
                                                panic!("Either variant must carry variant id");
                                            };
                                            let JsonNode::Arr(vfields) = &vpair[1] else {
                                                panic!("Either variant fields must be an array");
                                            };
                                            let v_entry = vfields
                                                .iter()
                                                .find_map(|f| match f {
                                                    JsonNode::Arr(fp)
                                                        if matches!(fp.first(), Some(JsonNode::Num(id)) if id == field_id) =>
                                                    {
                                                        fp.get(1)
                                                    }
                                                    _ => None,
                                                })
                                                .expect("Build field id must match Either variant field id");
                                            let JsonNode::Obj(v_ty_entries) = v_entry else {
                                                panic!("NatValue.Small.v must be an object type");
                                            };
                                            let Some(JsonNode::Obj(v_int)) =
                                                obj_get(v_ty_entries, "Int")
                                            else {
                                                panic!(
                                                    "NatValue.Small.v must have Int representation"
                                                );
                                            };
                                            assert_eq!(
                                                obj_get(v_int, "family"),
                                                Some(&JsonNode::Str("Natural".into())),
                                                "NatValue.Small.v must have Natural family"
                                            );
                                            assert_eq!(
                                                obj_get(v_int, "rep"),
                                                Some(&JsonNode::Str("U16".into())),
                                                "NatValue.Small.v on active Build must initially be U16"
                                            );
                                            found.push((decl_id, var_id.clone(), field_id.clone()));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for (_, v) in entries {
                    find_target_either_ids(v, found);
                }
            }
            JsonNode::Arr(items) => {
                for item in items {
                    find_target_either_ids(item, found);
                }
            }
            _ => {}
        }
    }

    let mut target_ids = Vec::new();
    find_target_either_ids(&prog_node, &mut target_ids);
    assert_eq!(
        target_ids.len(),
        1,
        "expected exactly one Build node for NatValue.Small {{ v: 1000 }}"
    );
    let (nat_decl_id, small_variant_id, v_field_id) = target_ids.pop().unwrap();

    // Collect every Int representation outside the targeted (NatValue, Small, v) field
    // so we can prove no unrelated numerical field or representation is modified.
    fn collect_unrelated_ints(
        node: &JsonNode,
        nat_decl: &str,
        small_var: &str,
        v_field: &str,
        out: &mut Vec<JsonNode>,
    ) {
        match node {
            JsonNode::Obj(entries) => {
                if let Some(JsonNode::Obj(either_obj)) = obj_get(entries, "Either") {
                    let is_target_decl = matches!(
                        obj_get(either_obj, "declaration"),
                        Some(JsonNode::Num(d)) if d == nat_decl
                    );
                    if let Some(JsonNode::Arr(variants)) = obj_get(either_obj, "variants") {
                        for variant in variants {
                            let JsonNode::Arr(vpair) = variant else {
                                continue;
                            };
                            let is_target_var = is_target_decl
                                && matches!(vpair.first(), Some(JsonNode::Num(v)) if v == small_var);
                            if let Some(JsonNode::Arr(fields)) = vpair.get(1) {
                                for field in fields {
                                    let JsonNode::Arr(fpair) = field else {
                                        continue;
                                    };
                                    let is_target_field = is_target_var
                                        && matches!(fpair.first(), Some(JsonNode::Num(f)) if f == v_field);
                                    if !is_target_field {
                                        if let Some(fty) = fpair.get(1) {
                                            collect_unrelated_ints(
                                                fty, nat_decl, small_var, v_field, out,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                    return;
                }
                if let Some(int_obj) = obj_get(entries, "Int") {
                    out.push(int_obj.clone());
                }
                for (_, v) in entries {
                    collect_unrelated_ints(v, nat_decl, small_var, v_field, out);
                }
            }
            JsonNode::Arr(items) => {
                for item in items {
                    collect_unrelated_ints(item, nat_decl, small_var, v_field, out);
                }
            }
            _ => {}
        }
    }

    let mut unrelated_before = Vec::new();
    collect_unrelated_ints(
        &prog_node,
        &nat_decl_id,
        &small_variant_id,
        &v_field_id,
        &mut unrelated_before,
    );
    assert!(
        !unrelated_before.is_empty(),
        "program must contain unrelated numerical representations"
    );

    // Structurally mutate every occurrence of (NatValue, Small, v) from Natural/U16 to U8.
    fn mutate_target_either_field(
        node: &mut JsonNode,
        nat_decl: &str,
        small_var: &str,
        v_field: &str,
        hits: &mut usize,
    ) {
        match node {
            JsonNode::Obj(entries) => {
                if let Some(JsonNode::Obj(either_obj)) = obj_get_mut(entries, "Either") {
                    let is_target_decl = matches!(
                        obj_get(either_obj, "declaration"),
                        Some(JsonNode::Num(d)) if d == nat_decl
                    );
                    if let Some(JsonNode::Arr(variants)) = obj_get_mut(either_obj, "variants") {
                        let mut found_var = false;
                        for variant in variants.iter_mut() {
                            let JsonNode::Arr(vpair) = variant else {
                                continue;
                            };
                            let is_target_var = is_target_decl
                                && matches!(vpair.first(), Some(JsonNode::Num(v)) if v == small_var);
                            if let Some(JsonNode::Arr(fields)) = vpair.get_mut(1) {
                                let mut found_field = false;
                                for field in fields.iter_mut() {
                                    let JsonNode::Arr(fpair) = field else {
                                        continue;
                                    };
                                    let is_target_field = is_target_var
                                        && matches!(fpair.first(), Some(JsonNode::Num(f)) if f == v_field);
                                    if is_target_field {
                                        found_field = true;
                                        let Some(JsonNode::Obj(fty_entries)) = fpair.get_mut(1)
                                        else {
                                            panic!("NatValue.Small.v must be an object type");
                                        };
                                        let Some(JsonNode::Obj(int_entries)) =
                                            obj_get_mut(fty_entries, "Int")
                                        else {
                                            panic!("NatValue.Small.v must have Int representation");
                                        };
                                        assert_eq!(
                                            obj_get(int_entries, "family"),
                                            Some(&JsonNode::Str("Natural".into())),
                                            "NatValue.Small.v must have Natural family"
                                        );
                                        let rep = obj_get_mut(int_entries, "rep")
                                            .expect("NatValue.Small.v must have rep field");
                                        if *rep == JsonNode::Str("U16".into()) {
                                            *rep = JsonNode::Str("U8".into());
                                            *hits += 1;
                                        } else {
                                            // Bindings where `Small` is never constructed (such as
                                            // `arr_holder`) legitimately use the minimal U8 leaf.
                                            assert_eq!(
                                                *rep,
                                                JsonNode::Str("U8".into()),
                                                "unexpected representation for NatValue.Small.v"
                                            );
                                        }
                                    } else if let Some(fty) = fpair.get_mut(1) {
                                        mutate_target_either_field(
                                            fty, nat_decl, small_var, v_field, hits,
                                        );
                                    }
                                }
                                if is_target_var {
                                    found_var = true;
                                    assert!(
                                        found_field,
                                        "NatValue.Small must contain field v ({v_field})"
                                    );
                                }
                            }
                        }
                        if is_target_decl {
                            assert!(
                                found_var,
                                "NatValue ({nat_decl}) must contain variant Small ({small_var})"
                            );
                        }
                    }
                    return;
                }
                for (_, v) in entries.iter_mut() {
                    mutate_target_either_field(v, nat_decl, small_var, v_field, hits);
                }
            }
            JsonNode::Arr(items) => {
                for item in items.iter_mut() {
                    mutate_target_either_field(item, nat_decl, small_var, v_field, hits);
                }
            }
            _ => {}
        }
    }

    let mut hits = 0usize;
    mutate_target_either_field(
        &mut prog_node,
        &nat_decl_id,
        &small_variant_id,
        &v_field_id,
        &mut hits,
    );
    assert!(
        hits > 0,
        "expected to locate and mutate NatValue.Small.v U16 payload in A1 program"
    );

    let mut unrelated_after = Vec::new();
    collect_unrelated_ints(
        &prog_node,
        &nat_decl_id,
        &small_variant_id,
        &v_field_id,
        &mut unrelated_after,
    );
    assert_eq!(
        unrelated_before, unrelated_after,
        "unrelated numerical fields and representations must remain unchanged"
    );

    let mut mutated_prog = String::with_capacity(prog_str.len());
    emit_json(&prog_node, &mut mutated_prog);
    let mut mutated_subj = subject[..6 + ev_len].to_vec();
    mutated_subj.extend_from_slice(mutated_prog.as_bytes());
    let img = rebuild_with_mutated_proof(&base_img, None, Some(mutated_subj));
    let out = verify_bytes(&img);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("destination representation cannot hold verified expression bounds"),
        "expected independent Either payload numerical sufficiency rejection, got: {stderr}"
    );
}

#[test]
fn conditional_extrema_keep_the_guard_and_only_the_selected_return() {
    for (x, y, small, large) in [
        (3_i64, 1, "U8", "U8"),
        (1, 3, "U8", "U8"),
        (3, 3, "U8", "U8"),
        (0, 255, "U8", "U8"),
        (256, 1, "U8", "U16"),
        (5000000000, 42, "U8", "U64"),
        (-500, -1, "I16", "I8"),
        (-5000000000, 42, "I64", "U8"),
    ] {
        let (family, annotation) = if x < 0 {
            ("integer", ":Array<integer,2>")
        } else {
            ("natural", "")
        };
        for (op, taken, value, rep) in
            [("<", x < y, x.min(y), small), (">", x > y, x.max(y), large)]
        {
            let text = format!("\nfunction main()->{family}{{bind a{annotation} to [{x},{y}] if a[0]{op}a[1]{{return a[0]}} return a[1]}}");
            let native = returned_program("extrema", &text, &value.to_string());
            let entry = &native["functions"][0];
            assert_eq!(
                native["entry_return_bounds"],
                serde_json::json!({"lo":value,"hi":value})
            );
            assert_eq!(entry["result"]["Int"]["rep"], rep);
            let branch = &entry["body"]["stmts"][1]["Branch"];
            let guard = &branch["condition"]["Compare"];
            for (operand, index) in [("left", 0), ("right", 1)] {
                assert_eq!(
                    guard[operand]["ReadPath"]["steps"][0]["Index"]["index"]["Constant"]["value"],
                    index
                );
            }
            assert_eq!(
                branch[if taken { "no" } else { "yes" }],
                serde_json::json!({"stmts":[],"exit":"Unreachable"})
            );
            let exit = if taken {
                assert_eq!(entry["body"]["exit"], "Unreachable");
                &branch["yes"]["exit"]
            } else {
                assert_eq!(branch["no"]["exit"], "Resume");
                &entry["body"]["exit"]
            };
            assert_eq!(
                exit["Return"]["ReadPath"]["steps"][0]["Index"]["index"]["Constant"]["value"],
                i32::from(!taken)
            );
        }
    }
}

#[test]
fn conditional_rows_combine_before_selecting_the_result_width() {
    let choose="function choose(x:natural)->natural{bind a to [42,5000000000] if x<10{return a[0]} return a[1]}";
    for (calls, result, rep, yes, no) in [
        ("choose(5)", "42", "U8", true, false),
        ("choose(20)", "5000000000", "U64", false, true),
        ("choose(5)+choose(20)", "5000000042", "U64", true, true),
        ("choose(20)+choose(5)", "5000000042", "U64", true, true),
        ("choose(5)", "42", "U8", true, false),
    ] {
        let source = format!("{choose} function main()->natural{{return {calls}}}");
        let native = returned_program("input-rows", &source, result);
        let callee = &native["functions"][1];
        assert_eq!(callee["result"]["Int"]["rep"], rep);
        let branch = &callee["body"]["stmts"][1]["Branch"];
        assert_eq!(branch["yes"]["exit"]["Return"].is_object(), yes);
        assert_eq!(branch["no"]["exit"] == "Resume", no);
        assert_eq!(callee["body"]["exit"]["Return"].is_object(), no);
    }
}

#[test]
fn conditional_specializations_and_imports_keep_distinct_guard_identities() {
    let native = returned_program(
        "distinct-guards",
        "function choose<T>(v:T,x:natural)->natural{if x<10{return 42}return 5000000000}
        function main()->natural{bind a to [3,1] return choose(true,5)+choose(1,20)}",
        "5000000042",
    );
    let mut arms = Vec::new();
    for f in &native["functions"].as_array().unwrap()[1..] {
        let branch = &f["body"]["stmts"][0]["Branch"];
        arms.push((
            branch["yes"]["exit"] == "Unreachable",
            branch["no"]["exit"] == "Unreachable",
        ));
    }
    arms.sort();
    assert_eq!(arms, [(false, true), (true, false)]);
    let native=returned_program("array-specializations","function select<T>(a:Array<T,2>)->Array<T,2>{if a.length==2{return a}return [a[1],a[0]]}
        type N=natural where itself<=10 function main()->natural{bind a:Array<N,2> to [1,2] bind b to select(a) bind c to select([true,false]) if c[0]{return b[0]} return 0}","1");
    assert_eq!(native["functions"].as_array().unwrap().len(), 3);
    for f in &native["functions"].as_array().unwrap()[1..] {
        assert_eq!(f["body"]["stmts"][0]["Branch"]["no"]["exit"], "Unreachable");
    }
    build_multi_module(
        "array-activation",
        &[
            (
                "main.mai",
                "import other function main()->natural{if false{return 5000000000} return 7}",
            ),
            (
                "other.mai",
                "export function get()->natural{bind a to [1] return a[0]}",
            ),
        ],
        "main.mai",
        "7",
    );
    for imports in ["import lib import other", "import other import lib"] {
        let main = format!("{imports} function main()->natural{{return lib.pick()}}");
        build_multi_module("imported-extrema",&[("main.mai",&main),("lib.mai","export function pick()->natural{bind a to [3,1] if a[0]<a[1]{return a[0]} return a[1]}"),("other.mai","export function get()->natural{bind a to [1] return a[0]}")],"main.mai","1");
    }
}

#[test]
fn conditional_joins_exclude_only_non_resuming_predecessors() {
    for (text,expected) in [
        ("function main()->natural{bind a to [3,1] start v at 1 if a[0]<a[1]{set v to 5000000000}else{set v to 2} return v}","2"),
        ("function main()->natural{start b at [7] bind old to b if true{set b to [8]}else{set b to [5000000000]} return old[0]+b[0]}","15"),
        ("either E{A{x:natural} B{y:natural}} function main()->natural{bind a to [3,1] start e at E.A{x:7} if false{set e to E.B{y:5000000000}} if e==E.A{return e.x} return 0}","7"),
    ] {
        let native=returned_program("conditional-join",text,expected);
        let body=&native["functions"][0]["body"];
        let branch=&body["stmts"][2]["Branch"];
        let dead=usize::from(branch["no"]["exit"]=="Unreachable");
        let join=&branch["joins"][0];
        assert!(join["incoming"][dead].is_null());
        assert!(join["incoming"][1-dead].is_number());
        assert!(!join["ty"].to_string().contains("U64"));
        assert_eq!(native["functions"][0]["result"]["Int"]["rep"],"U8");
    }
}

#[test]
fn conditional_control_preserves_nested_transfers_and_guard_calls() {
    for (text,result) in [
        ("function main()->natural{bind a to [3,1] if true{if true{return 7}} return a[1]}","7"),
        ("function main()->natural{bind a to [3,1] if 3<1{return a[0]}else{return a[1]}}","1"),
        ("function main()->natural{bind a to [3,1] if false{return a[3]}return 1}","1"),
        ("function main()->natural{bind a to [3,1] start i at 2 while i<2{if false{set i to i+1} set i to i+1} return a[1]}","1"),
        ("function main()->natural{bind a to [3,1] bind x to a[0] bind y to a[1] if x<y{return x} return y}","1"),
        ("function main()->natural{bind a to [3,1] start i at 0 while i<2{set i to i+1 if false{continue} if i==2{break}} return i}","2"),
        ("bundle P{length:natural} either E{A{p:P} B} function make()->E{return E.A{p:P{length:1}}}
        function main()->natural{start m at [[1,2]] if false{bind b to make() if b==E.A{set m[0] to [b.p.length,m[0][1]+1]} return m[0][1]} return m[0][0]}","1"),
        ("bundle P{x:natural y:natural} where itself.x+itself.y==100 function main()->natural{bind a to [3,1] bind p to P{x:30 y:70} if p.x+p.y==100{return 7} return a[0]}","7"),
    ] {
        let native=returned_program("conditional-control",text,result);
        assert!(native["functions"][0]["body"].to_string().contains("Unreachable"));
    }
    let guard=returned_program("guard-call","function guard()->natural{return 3} function main()->natural{bind a to [3,1] if guard()>1{return 7} return a[1]}","7");
    let branch = &guard["functions"][0]["body"]["stmts"][1]["Branch"];
    assert!(branch["condition"]["Compare"]["left"]["Call"].is_object());
    assert_eq!(branch["no"]["exit"], "Unreachable");
    let signed = returned_program(
        "signed-result",
        "function main()->integer{bind a to [1] if true{return -5} return -5000000000}",
        "-5",
    );
    assert_eq!(signed["functions"][0]["result"]["Int"]["rep"], "I8");
}

#[test]
fn conditional_machine_edges_require_exact_targets_and_self_jump() {
    fn unique(code: &[u8], pattern: &[u8]) -> usize {
        let hits: Vec<_> = code
            .windows(pattern.len())
            .enumerate()
            .filter_map(|(i, w)| (w == pattern).then_some(i))
            .collect();
        assert_eq!(hits.len(), 1);
        hits[0]
    }
    fn reject(image: &[u8], at: usize, value: u8, expected: &str) {
        let mut changed = image.to_vec();
        assert_ne!(changed[at], value);
        changed[at] = value;
        resign_inscription(&mut changed);
        let out = verify_bytes(&changed);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(expected), "{err}");
    }
    let image = build_multi_module(
        "conditional-target",
        &[(
            "main.mai",
            "function main()->natural{bind a to [3,1] if a[0]<a[1]{return a[0]} return a[1]}",
        )],
        "main.mai",
        "1",
    );
    let (start, len, ..) = locate_parts(&image);
    let at = start
        + unique(
            &image[start..start + len],
            &[
                0x85, 0xc0, 0x0f, 0x84, 2, 0, 0, 0, 0xeb, 0xfe, 0xb8, 1, 0, 0, 0,
            ],
        );
    reject(&image, at + 4, 0, "branch else target disagrees");
    reject(&image, at + 4, 1, "branch target splits an instruction");
    reject(&image, at + 9, 0, "unsupported x86-64 opcode");
    reject(
        &image,
        at + 11,
        0,
        "immediate disagrees with semantic constant",
    );

    let image = build_multi_module(
        "conditional-join-target",
        &[(
            "main.mai",
            "function main()->natural{bind a to [1] start v at 1 if true{set v to 2} return v}",
        )],
        "main.mai",
        "2",
    );
    let (start, len, ..) = locate_parts(&image);
    let at = start + unique(&image[start..start + len], &[0xe9, 2, 0, 0, 0, 0xeb, 0xfe]);
    reject(&image, at + 1, 0, "branch join target disagrees");
}

#[test]
fn conditional_admission_and_reachable_obligations_still_reject_invalid_programs() {
    let dir = temp_dir("conditional-rejection");
    let path = dir.join("main.mai");
    let exe = dir.join("invalid.exe");
    for (pre,body,code) in [
        ("","if false{return 18446744073709551616}","F0002"),
        ("","if false{return absent}","F0002"),
        ("","if false{return *}","F0002"),
        ("","if false{return true}","F1203"),
        ("function id<T>(v:T)->T{return v}","if false{return id(true,1)}","F0002"),
        ("","if true{return a[2]}","F1102"),
        ("","if true{return a[-1]}","F1102"),
        ("","if true{return 18446744073709551615+1}","F1102"),
        ("","if true{return 1-3}","F1102"),
        ("","if true{return 3/0}","F1102"),
        ("type N=natural where itself<=10","if true{bind x:N to 11 return x}","F1104"),
        ("either E{A{x:natural} B}","bind e to E.B if true{return e.x}","F1105"),
        ("bundle P{x:natural} where itself.x<=1","if true{bind p to P{x:2} return p.x}","F1105"),
        ("type N=natural where itself<=2 function f(x:N)->natural{bind a to [1,2] if x>0{return a[x]}return 1}","bind z to f(0)+f(2)","F1102"),
    ] {
        fs::write(&path,format!("{pre} function main()->natural{{bind a to [3,1] {body} return 1}}")).unwrap();
        for action in ["check","build"] {
            let mut cmd=Command::new(forge_bin());
            cmd.args(["--json",action]).arg(&path);
            if action=="build"{cmd.arg("-o").arg(&exe);}
            let out=cmd.output().unwrap();
            assert!(!out.status.success() && !exe.exists(),"{body}");
            let diagnostic:serde_json::Value=serde_json::from_slice(&out.stderr).unwrap();
            assert_eq!(diagnostic["code"],code,"{body}: {diagnostic}");
        }
    }
    let mut source = String::from("function f0()->natural{return 1}");
    for i in 1..=19 {
        let j = i - 1;
        source.push_str(&format!(
            " function f{i}()->natural{{if false{{bind v to f{j}() bind w to f{j}()}}return 1}}"
        ));
    }
    source.push_str(" function main()->natural{bind a to [1] return f19()}");
    fs::write(&path, source).unwrap();
    let out = Command::new(forge_bin())
        .args(["--json", "build"])
        .arg(&path)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(!out.status.success() && !exe.exists());
    let diagnostic: serde_json::Value = serde_json::from_slice(&out.stderr).unwrap();
    assert_eq!(diagnostic["code"], "F1502");
    assert!(diagnostic["message"]
        .as_str()
        .unwrap()
        .contains("one million function invocations"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn scalar_projection_uses_value_bounds_independently_of_shared_array_storage() {
    for (source, value, storage, result, depth) in [
        ("function main()->natural{bind a to [5000000000,42] return a[1]}",42_i64,"U64","U8",1),
        ("function main()->integer{bind a:Array<integer,2> to [-5000000000,-5] return a[1]}",-5,"I64","I8",1),
        ("function main()->natural{bind a to [[5000000000,42]] return a[0][1]}",42,"U64","U8",2),
        ("function main()->natural{start a at [5000000000,0] set a[1] to 42 return a[1]}",42,"U64","U8",1),
        ("function pick()->natural{bind a to [5000000000,42] return a[1]} function main()->natural{return pick()}",42,"U64","U8",1),
        ("function main()->natural{bind a to [5000000000,42] return a[0]}",5000000000,"U64","U64",1),
    ] {
        let native=returned_program("projection-width", source, &value.to_string());
        assert_eq!(native["entry_return_bounds"],serde_json::json!({"lo":value,"hi":value}));
        let functions=native["functions"].as_array().unwrap();
        for f in functions {
            assert_eq!(f["result"]["Int"]["rep"],result,"{source}");
        }
        let owner=functions.iter().find(|f| f["body"]["stmts"][0]["Bind"].is_object()).unwrap();
        let mut ty=&owner["body"]["stmts"][0]["Bind"]["ty"];
        for _ in 0..depth {
            ty=&ty["Array"]["element"];
        }
        assert_eq!(ty["Int"]["rep"],storage,"{source}");
    }
}

#[test]
fn loop_conditional_retains_both_contributing_updates_across_iterations() {
    let native = returned_program(
        "iteration-guards",
        "function main()->natural{bind a to [2,3,7,9] start i at 0 start t at 0
         while i<a.length{if i<2{set t to t+a[i]}else{set t to t+10} set i to i+1} return t}",
        "25",
    );
    let body = &native["functions"][0]["body"]["stmts"][3]["Loop"]["body"];
    let branch = &body["stmts"][0]["Branch"];
    for arm in ["yes", "no"] {
        assert!(branch[arm]["stmts"][0]["SetWhole"].is_object());
        assert_eq!(branch[arm]["exit"], "Resume");
    }
    let incoming = branch["joins"][0]["incoming"].as_array().unwrap();
    assert_eq!(incoming.len(), 2);
    assert!(incoming.iter().all(serde_json::Value::is_number));
    assert_ne!(incoming[0], incoming[1]);
}
#[test]
fn validated_response_copies_only_the_requested_prefix() {
    let source = include_str!("../examples/heartbeat/main.mai");
    let (respond, _) = source.split_once("function main").unwrap();
    for count in [0, 1, 2, 3, 4, 5, 65535] {
        let program = format!(
            "{respond}
            function main()->natural {{
                bind payload:Array<Byte,4> to [10,20,30,40]
                bind response to respond(payload,{count})
                if response == Response.Rejected {{return 99999}}
                bind b to response.bytes
                if payload[0]!=10 {{return 99998}} if payload[1]!=20 {{return 99998}}
                if payload[2]!=30 {{return 99998}} if payload[3]!=40 {{return 99998}}
                return (((response.length*256+b[0])*256+b[1])*256+b[2])*256+b[3]
            }}"
        );
        let expected = if count > 4 {
            99999
        } else {
            (1..=4).fold(count as u64, |v, k| {
                256 * v + if k <= count { 10 * k as u64 } else { 0 }
            })
        };
        build_run_and_verify("validated-prefix", &program, &expected.to_string());
    }
}

#[test]
fn stored_indices_accumulate_in_repeated_calls() {
    for array in ["a", "a:Array<Byte,4>"] {
        let source = format!(
            "type Byte=natural where itself<=255
            function main()->natural {{
                start t at 0 start {array} at [1,2,3,4] start i at 0
                while i<a.length {{set a[i] to i set t to t+a[i] set i to i+1}}
                return t
            }}"
        );
        let (image, _) = build_run_and_verify("stored-index", &source, "6");
        let (prefix, program) = array_subject(&image);
        let parsed: serde_json::Value = serde_json::from_str(program).unwrap();
        let body = &parsed["functions"][0]["body"]["stmts"][3]["Loop"]["body"]["stmts"];
        let store = &body[0]["SetPath"];
        let path = &body[1]["SetWhole"]["value"]["Binary"]["right"]["ReadPath"];
        assert_eq!(path["version"], store["version"]);
        assert_eq!(path["owner_ty"]["Array"]["element"]["Int"]["rep"], "U8");
        // Preserve the canonical order and every other subject byte. Redirect
        // just the read to the pre-store version and restore both digests.
        let key = format!(r#""ReadPath":{{"binding":{},"version":"#, path["binding"]);
        let original = format!("{key}{}", store["version"]);
        assert_eq!(program.matches(&original).count(), 1);
        let altered = program.replace(&original, &format!("{key}{}", store["previous"]));
        let subject = [prefix, altered.as_bytes()].concat();
        let rejected = verify_bytes(&rebuild_with_mutated_proof(&image, None, Some(subject)));
        assert_eq!(rejected.status.code(), Some(1));
        let reason = String::from_utf8_lossy(&rejected.stderr);
        assert!(reason.contains("disagrees with source"), "{reason}");
        let called = source.replace("main()", "sum()");
        build_run_and_verify(
            "stored-index-call",
            &format!(
                "{called}
            function main()->natural {{return sum()}}"
            ),
            "6",
        );
        build_run_and_verify(
            "stored-index-repeat",
            &format!(
                "{called}
            function main()->natural {{
                start x at 0 start j at 0
                while j<3000000 {{set x to x+sum() set j to j+1}}
                return x
            }}"
            ),
            "18000000",
        );
    }
}

#[test]
fn partial_traversal_preserves_specialized_element_layouts() {
    build_run_and_verify(
        "specialized-prefix",
        r#"
type N=natural where itself<=65535
function copy<T>(a:Array<T,2>,b:Array<T,2>,n:N)->Array<T,2>{
    if n>a.length{return b}
    start out at b start i at 0
    while i<n{set out[i] to a[i] set i to i+1}
    return out
}
function main()->natural{
    bind a:Array<N,2> to [300,600]
    bind b:Array<N,2> to [10,20]
    bind x to copy(a,b,1)
    bind y to copy([true,true],[false,false],2)
    if y[1]{return x[0]+x[1]}
    return 0
}
"#,
        "320",
    );
}

#[test]
fn unvalidated_destination_cannot_publish_an_executable() {
    let dir = temp_dir("invalid-limit");
    let path = dir.join("main.mai");
    let exe = dir.join(format!("app{}", std::env::consts::EXE_SUFFIX));
    let source = include_str!("../examples/heartbeat/main.mai")
        .replace(
            "if claimed > payload.length",
            "if claimed > payload.length + 1",
        )
        .replace("40], 3", "40], 5");
    fs::write(&path, source).unwrap();
    let result = Command::new(forge_bin())
        .args(["--json", "build"])
        .arg(&path)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(!exe.exists());
    let report: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(report["code"], "F1105", "{report}");
    assert_eq!(report["details"]["obligation"], "index", "{report}");
    assert_eq!(report["details"]["length"], "4");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn dynamic_traversal_preserves_unvisited_cells_and_snapshots() {
    // Decimal digits expose the counter followed by all four cells of each
    // version. Inputs are 1..4, stores are 5..8 and the final overwrite is 9.
    let ascending = "while i<n{set a[i] to i+5 set i to i+1}";
    let descending = "while i>n{set i to i-1 set a[i] to i+5}";
    for (label, start, limit, body, exit, cells) in [
        ("interior", 1, 3, ascending, 3, 1674),
        ("suffix", 4, 1, descending, 1, 1678),
        ("equal", 2, 2, ascending, 2, 1234),
        ("past", 3, 1, ascending, 3, 1234),
        ("reverse-empty", 1, 3, descending, 1, 1234),
        (
            "stride",
            0,
            3,
            "while i<n{set a[i] to i+5 set i to i+2}",
            4,
            5274,
        ),
        (
            "break",
            0,
            4,
            "while i<n{if i+2==n{break} set a[i] to i+5 set i to i+1}",
            2,
            5634,
        ),
        (
            "continue",
            0,
            4,
            "while i<n{if i==1{set i to i+1 continue} set a[i] to i+5 set i to i+1}",
            4,
            5278,
        ),
    ] {
        let source = format!(
            "type Digit=natural where itself<=9
            function digits(a:Array<Digit,4>)->natural{{
                return 1000*a[0]+100*a[1]+10*a[2]+a[3]
            }}
            function traverse(n:Digit)->natural{{
                start a:Array<Digit,4> at [1,2,3,4]
                if n>a.length{{return 0}}
                bind original to a
                start i at {start}
                {body}
                bind swept to a
                set a[2] to 9
                return ((i*10000+digits(original))*10000+digits(swept))*10000+digits(a)
            }}
            function main()->natural{{return traverse({limit})}}"
        );
        let updated = cells / 100 * 100 + 90 + cells % 10;
        let expected = format!("{exit}1234{cells}{updated}");
        build_run_and_verify(label, &source, &expected);
    }
}

#[test]
fn inferred_call_results_widen_the_loop_accumulator() {
    let source = "type N=natural where itself<=100
        function first(x:N)->natural{if x==0{return 10} return x+100}
        function second(x:N)->natural{return x+101}
        function main()->natural{
            bind a to [0,0] start i at 0 start total at 0
            while i<a.length{
                set total to total+first(0)+first(100)+second(100)
                set i to i+1
            }
            return total
        }";
    let (image, _) = build_run_and_verify("return-width", source, "822");
    let program: serde_json::Value = serde_json::from_str(array_subject(&image).1).unwrap();
    let functions = program["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 3);
    for f in functions {
        let main = f["id"] == source.find("main(").unwrap();
        assert_eq!(
            f["result"]["Int"]["rep"],
            if main { "U16" } else { "U8" },
            "{f}"
        );
        if main {
            assert_eq!(f["body"]["stmts"][2]["Bind"]["ty"]["Int"]["rep"], "U16");
        }
    }
}
