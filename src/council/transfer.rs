//! Structural check for a Boolean in EAX and an exclusive four-byte slot
//! addressed by public R8. Its caller must establish these entry conditions.
//! This fragment has no executable admission rule.

/// Evidence pairs the next instruction offset with a mask of locations
/// carrying the input: bit 0 is RAX and bit 1 is the slot.
pub fn check(bytes: &[u8], evidence: &[(usize, u8)]) -> bool {
    const STORE: &[u8] = &[0x41, 0x89, 0x00];
    const CLEAR_EAX: &[u8] = &[0xb8, 0, 0, 0, 0];
    const LOAD: &[u8] = &[0x41, 0x8b, 0x00];
    const CLEAR_SLOT: &[u8] = &[0x41, 0xc7, 0x00, 0, 0, 0, 0];
    let rule = [
        (STORE, 3),
        (CLEAR_EAX, 2),
        (LOAD, 3),
        (CLEAR_SLOT, 1),
        (CLEAR_EAX, 0),
    ];
    let Some((&(0, 1), boundaries)) = evidence.split_first() else {
        return false;
    };
    if boundaries.len() != rule.len() {
        return false;
    }
    let mut remaining = bytes;
    for ((instruction, locations), &boundary) in rule.into_iter().zip(boundaries) {
        let Some(tail) = remaining.strip_prefix(instruction) else {
            return false;
        };
        if boundary != (bytes.len() - tail.len(), locations) {
            return false;
        }
        remaining = tail;
    }
    remaining.is_empty()
}
