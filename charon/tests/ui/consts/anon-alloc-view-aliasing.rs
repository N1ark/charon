//@ charon-args=--consts=values --hide-marker-traits
// Pointers to the same allocation within one value must point to the same global, even when they
// view it at different types.

// Two pointer types to the same allocation.
pub const PAIR: (&u32, *const u8) = {
    let r: &u32 = &7;
    (r, r as *const u32 as *const u8)
};

// Same in a static, which has address identity.
pub struct P(&'static u32, *const u8);
unsafe impl Sync for P {}
pub static S: P = {
    let r: &u32 = &11;
    P(r, r as *const u32 as *const u8)
};

// The allocation of `13` is pointed to by the value directly, and through another allocation.
pub const NESTED: (&u32, &&u32) = {
    let r: &&u32 = &&13;
    (*r, r)
};
