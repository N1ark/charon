//@ revisions=a_first,b_first
//@ charon-args=--consts=values --hide-marker-traits
//@ charon-args=--start-from=crate::PAIR --start-from=crate::S --start-from=crate::NESTED
//@[a_first] charon-args=--start-from=crate::A --start-from=crate::B
//@[b_first] charon-args=--start-from=crate::B --start-from=crate::A

// The type of the global of an immutable allocation must not depend on the order of translation.

pub const A: &u32 = &42;
pub const B: &[u8; 4] = unsafe { &*(A as *const u32 as *const [u8; 4]) };

// Pointers to the same allocation within one value must always point to the same global

pub const PAIR: (&u32, *const u8) = {
    let r: &u32 = &7;
    (r, r as *const u32 as *const u8)
};

pub static S: (&u32, &u8) = {
    let r: &u32 = &11;
    (r, unsafe { &*(r as *const u32 as *const u8) })
};

pub const NESTED: (&u32, &&u32) = {
    let r: &&u32 = &&13;
    (*r, r)
};
