//@ charon-args=--consts=values --hide-marker-traits
// Pointers to the same allocation from different values may reach different globals, even within
// one value when going through another static. This is fine: rustc may duplicate the allocation in
// each codegen unit that uses it too.
pub static T: &u32 = &42;
pub static S: (&[u8; 4], &&u32) = (unsafe { &*(T as *const u32 as *const [u8; 4]) }, &T);
pub static U: &[u8; 4] = unsafe { &*(T as *const u32 as *const [u8; 4]) };
