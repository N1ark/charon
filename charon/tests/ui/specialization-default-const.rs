//@ known-failure
#![feature(specialization)]
trait Tr {
    const C: u8;
}
impl<T> Tr for T {
    default const C: u8 = 0;
}
impl Tr for u8 {
    const C: u8 = 1;
}

// 1 for `T = u8`
fn constant<T>() -> u8 {
    <T as Tr>::C
}
