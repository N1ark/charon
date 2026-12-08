//@ revisions=a_first,b_first
//@ charon-args=--consts=values --hide-marker-traits
//@[a_first] charon-args=--start-from=crate::A --start-from=crate::B
//@[b_first] charon-args=--start-from=crate::B --start-from=crate::A
// The global of the nested static of `A` must have the same type whatever the order of translation.
pub static mut A: &mut [char; 2] = &mut ['🦀', '✨'];
pub static B: &[i32; 2] = unsafe { &*(&raw const *A as *const [i32; 2]) };
