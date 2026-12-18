//@ charon-args=--precise-drops
struct HasDrop(u32);
impl Drop for HasDrop {
    fn drop(&mut self) {}
}

#[repr(packed)]
struct Packed {
    a: u8,
    s: String,
    d: HasDrop,
}

#[repr(packed)]
struct PackedGeneric<T>(u8, T);

// The packing doesn't lower the alignment of `String` here, so no move is needed.
#[repr(packed(8))]
struct PackedEnough(u8, String);

fn use_packed(_: Packed) {}
fn use_packed_generic<T>(_: PackedGeneric<T>) {}
fn use_packed_generic_concrete(_: PackedGeneric<HasDrop>) {}
fn use_packed_enough(_: PackedEnough) {}
