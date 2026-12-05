use std::{
    fs, io,
    path::{Path, PathBuf},
};
pub(crate) struct Staging(pub PathBuf);

impl Drop for Staging {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl Staging {
    pub fn new(output: &Path) -> Result<Self, String> {
        let parent = output
            .parent()
            .filter(|path| !path.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let staging = (0..100)
            .find_map(|index| {
                let path = parent.join(format!(".forge-{}-{index}", std::process::id()));
                match crate::staging::create(&path) {
                    Ok(()) => Some(Ok(Staging(path))),
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => None,
                    Err(error) => Some(Err(error)),
                }
            })
            .ok_or("could not allocate a build staging directory")?
            .map_err(|error| format!("could not create build staging directory: {error}"))?;
        Ok(staging)
    }
}

#[cfg(unix)]
pub fn create(path: &Path) -> io::Result<()> {
    use std::os::unix::fs::DirBuilderExt;
    #[cfg(target_os = "linux")]
    for parent in path.parent().unwrap().canonicalize()?.ancestors() {
        use std::os::unix::fs::MetadataExt;
        let m = fs::metadata(parent)?;
        // A sticky system temp directory prevents other users renaming our entry.
        if (m.uid() != 0 && m.uid() != unsafe { libc::geteuid() })
            || (m.mode() & 0o022 != 0 && m.mode() & 0o1000 == 0)
        {
            return Err(io::Error::other(
                "native staging requires a protected parent directory",
            ));
        }
    }
    fs::DirBuilder::new().mode(0o700).create(path)
}

#[cfg(windows)]
pub fn create(path: &Path) -> io::Result<()> {
    use std::{os::windows::ffi::OsStrExt, ptr};
    use windows_sys::Win32::{
        Foundation::LocalFree,
        Security::{
            Authorization::ConvertStringSecurityDescriptorToSecurityDescriptorW,
            SECURITY_ATTRIBUTES,
        },
        Storage::FileSystem::CreateDirectoryW,
    };
    let acl: Vec<u16> = "D:P(A;OICI;FA;;;OW)(A;OICI;FA;;;SY)"
        .encode_utf16()
        .chain(Some(0))
        .collect();
    let name: Vec<u16> = path.as_os_str().encode_wide().chain(Some(0)).collect();
    let mut descriptor = ptr::null_mut();
    // SAFETY: strings are terminated, the returned descriptor remains live
    // through directory creation and is freed using the documented allocator.
    unsafe {
        if ConvertStringSecurityDescriptorToSecurityDescriptorW(
            acl.as_ptr(),
            1,
            &mut descriptor,
            ptr::null_mut(),
        ) == 0
        {
            return Err(io::Error::last_os_error());
        }
        let attrs = SECURITY_ATTRIBUTES {
            nLength: std::mem::size_of::<SECURITY_ATTRIBUTES>() as u32,
            lpSecurityDescriptor: descriptor,
            bInheritHandle: 0,
        };
        let result = if CreateDirectoryW(name.as_ptr(), &attrs) == 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(())
        };
        LocalFree(descriptor);
        result
    }
}

pub fn locked_file(path: &Path, _publish: bool) -> io::Result<fs::File> {
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NONBLOCK);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.share_mode(1);
        if _publish {
            options.access_mode(0x80000000 | windows_sys::Win32::Storage::FileSystem::DELETE);
        }
    }
    options.open(path)
}

#[cfg(target_os = "linux")]
pub fn publish(file: &fs::File, _path: &Path, output: &Path) -> io::Result<()> {
    use std::{
        ffi::CString,
        os::unix::{ffi::OsStrExt, io::AsRawFd},
    };
    let src = CString::new(format!("/proc/self/fd/{}", file.as_raw_fd()))?;
    let dst = CString::new(output.as_os_str().as_bytes())?;
    // SAFETY: both paths are live C strings; the open fd pins the measured inode.
    if unsafe {
        libc::linkat(
            libc::AT_FDCWD,
            src.as_ptr(),
            libc::AT_FDCWD,
            dst.as_ptr(),
            libc::AT_SYMLINK_FOLLOW,
        )
    } == 0
    {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}
#[cfg(not(any(windows, target_os = "linux")))]
pub fn publish(_file: &fs::File, path: &Path, output: &Path) -> io::Result<()> {
    fs::hard_link(path, output)
}

#[cfg(windows)]
pub fn publish(file: &fs::File, _path: &Path, output: &Path) -> io::Result<()> {
    use std::{
        mem::{offset_of, size_of},
        os::windows::{ffi::OsStrExt, io::AsRawHandle},
    };
    use windows_sys::Win32::Storage::FileSystem::{
        FileRenameInfo, SetFileInformationByHandle, FILE_RENAME_INFO,
    };
    let name: Vec<u16> = std::path::absolute(output)?
        .as_os_str()
        .encode_wide()
        .collect();
    let offset = offset_of!(FILE_RENAME_INFO, FileName);
    let bytes = (offset + (name.len() + 1) * 2).max(size_of::<FILE_RENAME_INFO>());
    let mut buffer = vec![0usize; bytes.div_ceil(size_of::<usize>())];
    let ptr = buffer.as_mut_ptr().cast::<FILE_RENAME_INFO>();
    // SAFETY: the aligned zeroed buffer covers the header and UTF-16 tail.
    // ReplaceIfExists remains false. The handle is the one used for hashing.
    unsafe {
        (*ptr).FileNameLength = (name.len() * 2) as u32;
        std::ptr::copy_nonoverlapping(
            name.as_ptr(),
            buffer.as_mut_ptr().cast::<u8>().add(offset).cast(),
            name.len(),
        );
        if SetFileInformationByHandle(
            file.as_raw_handle(),
            FileRenameInfo,
            ptr.cast(),
            bytes as u32,
        ) == 0
        {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn path_replacement_cannot_change_published_bytes() {
        let root = std::env::temp_dir().join(format!("forge-artifact-id-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let stage = root.join("staging");
        create(&stage).unwrap();
        let path = stage.join("binary");
        fs::write(&path, b"measured").unwrap();
        let handle = locked_file(&path, true).unwrap();
        let rename = fs::rename(&path, stage.join("original"));
        #[cfg(windows)]
        assert!(rename.is_err());
        #[cfg(target_os = "linux")]
        {
            rename.unwrap();
            fs::write(&path, b"replacement").unwrap();
        }
        let output = root.join("published");
        publish(&handle, &path, &output).unwrap();
        drop(handle);
        assert_eq!(fs::read(output).unwrap(), b"measured");
        fs::remove_dir_all(root).unwrap();
    }
}
