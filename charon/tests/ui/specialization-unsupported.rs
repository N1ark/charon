//@ revisions=poly,mono
//@[poly] known-failure
//@[mono] charon-args=--monomorphize
//! We don't support the parts of `specialization` that `min_specialization` leaves out, apart from
//! `default const`. They're not a problem in mono mode, since we know which impls are used.
#![feature(specialization)]
trait Tr {
    type Ty;
    fn method(&self) -> u8;
}
// In generic code, `<T as Tr>::Ty` is not known to be `u16`.
impl<T> Tr for T {
    default type Ty = u16;
    default fn method(&self) -> u8 {
        0
    }
}
// This is not an impl: it only provides items to the impls that specialize it.
default impl<T: Copy> Tr for T {
    fn method(&self) -> u8 {
        1
    }
}
impl Tr for u8 {
    type Ty = u32;
}

fn generic<T>(x: &T) -> u8 {
    x.method()
}

fn main() {
    generic(&3u16); // 0
    generic(&3u8); // 1
}
