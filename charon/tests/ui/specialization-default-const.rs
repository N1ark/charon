#![feature(specialization)]
#![allow(incomplete_features)]
trait Tr {
    const C: u8;
}
impl<T> Tr for T {
    default const C: u8 = 0;
}
// Inherits `C` instantiated with `T = *const U`.
impl<U> Tr for *const U {}
