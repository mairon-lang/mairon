// Independent x86-64 erasure rule. With an owned nonempty writable range,
// each iteration stores zero, advances the public pointer, and decrements the
// public byte count. JNZ must target the store. RET is the sole normal exit.
// Neither addressing nor control flow reads the previous contents of the page.
pub fn page_wipe(bytes: &[u8], windows: bool) -> bool {
    let [0xc6, destination, 0x00, 0x48, 0xff, increment, 0x48, 0xff, decrement, 0x75, displacement, 0xc3] =
        bytes
    else {
        return false;
    };
    let (ptr, count) = if windows { (1, 2) } else { (7, 6) }; // RCX/RDX or RDI/RSI.
    *destination == ptr
        && *increment == (0xc0 | ptr)
        && *decrement == (0xc8 | count)
        && 11i16 + i16::from(*displacement as i8) == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn supported_clears_are_exact() {
        for (windows, body) in [
            (
                true,
                [
                    0xc6, 1, 0, 0x48, 0xff, 0xc1, 0x48, 0xff, 0xca, 0x75, 0xf5, 0xc3,
                ],
            ),
            (
                false,
                [
                    0xc6, 7, 0, 0x48, 0xff, 0xc7, 0x48, 0xff, 0xce, 0x75, 0xf5, 0xc3,
                ],
            ),
        ] {
            assert!(page_wipe(&body, windows));
            assert!(!page_wipe(&body, !windows));
            for i in 0..body.len() {
                for bit in 0..8 {
                    let mut bad = body;
                    bad[i] ^= 1 << bit;
                    assert!(!page_wipe(&bad, windows));
                }
            }
            assert!(!page_wipe(&body[..11], windows));
        }
    }
}
