use sha2::{Digest, Sha256};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use crate::bootstrap::file_digest;

fn field(hash: &mut Sha256, value: &[u8]) {
    hash.update((value.len() as u64).to_le_bytes());
    hash.update(value);
}

// Include every entry, including additions, and sort independently of the
// filesystem's enumeration order. File digests have a fixed 64-byte encoding.
fn tree(hash: &mut Sha256, path: &Path) -> Result<(), String> {
    let info = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if info.file_attributes() & 0x400 != 0 {
            return Err(format!("toolchain reparse point: {}", path.display()));
        }
    }
    if info.is_file() {
        hash.update(b"F");
        hash.update(file_digest(path)?.as_bytes());
    } else if info.is_dir() {
        hash.update(b"D");
        let mut entries = fs::read_dir(path)
            .and_then(|it| {
                it.map(|e| e.map(|e| e.file_name()))
                    .collect::<Result<Vec<_>, _>>()
            })
            .map_err(|e| format!("{}: {e}", path.display()))?;
        entries.sort();
        hash.update((entries.len() as u64).to_le_bytes());
        for entry in entries {
            field(
                hash,
                entry
                    .to_str()
                    .ok_or("toolchain names must be UTF-8")?
                    .as_bytes(),
            );
            tree(hash, &path.join(entry))?;
        }
    } else {
        return Err(format!("unsupported toolchain entry: {}", path.display()));
    }
    Ok(())
}

pub fn identity(sysroot: &Path, linker: &Path, libraries: &[PathBuf]) -> Result<String, String> {
    let mut hash = Sha256::new();
    hash.update(b"forge-native-toolchain-v1");
    for path in [sysroot, linker]
        .into_iter()
        .chain(libraries.iter().map(PathBuf::as_path))
    {
        if !path.is_absolute() {
            return Err("native toolchain paths must be absolute".into());
        }
        field(
            &mut hash,
            path.to_str()
                .ok_or("toolchain paths must be UTF-8")?
                .as_bytes(),
        );
    }
    tree(&mut hash, &sysroot.join("bin"))?;
    tree(&mut hash, &sysroot.join("lib"))?;
    if !linker.is_file() {
        return Err("pinned linker must be a file".into());
    }
    tree(
        &mut hash,
        linker.parent().ok_or("missing linker directory")?,
    )?;
    for lib in libraries {
        tree(&mut hash, lib)?;
    }
    Ok(format!("{:x}", hash.finalize()))
}

pub fn compiler(rustc: &Path, staging: &Path) -> Result<(Command, String), String> {
    let sysroot =
        Path::new(option_env!("FORGE_NATIVE_SYSROOT").ok_or("missing native sysroot pin")?);
    let linker = Path::new(option_env!("FORGE_NATIVE_LINKER").ok_or("missing native linker pin")?);
    let libraries: Vec<_> = option_env!("FORGE_NATIVE_LIB_DIRS")
        .filter(|s| !s.is_empty())
        .map(|s| env::split_paths(s).collect())
        .unwrap_or_default();
    let expected =
        option_env!("FORGE_NATIVE_TOOLCHAIN_SHA256").ok_or("missing native toolchain digest")?;
    let actual = identity(sysroot, linker, &libraries)?;
    if !actual.eq_ignore_ascii_case(expected) {
        return Err("native toolchain integrity check failed".into());
    }
    let bin = sysroot.join("bin");
    if rustc.parent() != Some(bin.as_path()) {
        return Err("rustc must belong to the pinned sysroot bin directory".into());
    }
    let mut cmd = Command::new(rustc);
    cmd.env_clear()
        .current_dir(staging)
        .env("TMP", staging)
        .env("TEMP", staging)
        .env("TMPDIR", staging)
        .env(
            "PATH",
            env::join_paths([linker.parent().unwrap(), bin.as_path()])
                .map_err(|e| e.to_string())?,
        )
        .arg("--sysroot")
        .arg(sysroot)
        .arg("-C")
        .arg(format!("linker={}", linker.display()));
    #[cfg(windows)]
    {
        cmd.env("SystemRoot", env!("SystemRoot"));
        cmd.env(
            "LIB",
            env::join_paths(&libraries).map_err(|e| e.to_string())?,
        );
    }
    for lib in &libraries {
        cmd.arg("-L").arg(format!("native={}", lib.display()));
    }
    Ok((cmd, actual))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identity_tracks_sysroot_linker_helpers_and_ordered_sdk_inputs() {
        let root = env::temp_dir().join(format!("forge-tree-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        for dir in ["bin", "lib", "tools", "sdk1", "sdk2"] {
            fs::create_dir(root.join(dir)).unwrap();
        }
        let linker = root.join("tools/linker");
        fs::write(&linker, b"link").unwrap();
        let libs = [root.join("sdk1"), root.join("sdk2")];
        let measure = || identity(&root, &linker, &libs).unwrap();
        let original = measure();
        for file in [
            "bin/driver",
            "lib/runtime",
            "tools/helper",
            "sdk1/import.lib",
        ] {
            fs::write(root.join(file), b"first").unwrap();
            let added = measure();
            assert_ne!(original, added);
            fs::write(root.join(file), b"other").unwrap();
            assert_ne!(added, measure());
            fs::remove_file(root.join(file)).unwrap();
            assert_eq!(original, measure());
        }
        assert_ne!(
            original,
            identity(&root, &linker, &[libs[1].clone(), libs[0].clone()]).unwrap()
        );
        fs::write(&linker, b"replacement").unwrap();
        assert_ne!(original, measure());
        fs::remove_dir_all(root).unwrap();
    }
}
