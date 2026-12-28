//@ skip
#![feature(min_specialization)]
pub trait Tr {
    fn method(&self) -> u8;
}
impl<T> Tr for T {
    default fn method(&self) -> u8 {
        0
    }
}
impl Tr for u8 {
    fn method(&self) -> u8 {
        1
    }
}
