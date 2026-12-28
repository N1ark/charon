//@ known-failure
//! Excluding an impl that `generic` may use must not go unnoticed, or it would look like the general
//! impl is always used.
#![feature(min_specialization)]
trait Tr {
    fn method(&self) -> u8;
}
impl<T> Tr for T {
    default fn method(&self) -> u8 {
        0
    }
}
#[charon::exclude]
impl Tr for u8 {
    fn method(&self) -> u8 {
        1
    }
}

fn generic<T>(x: &T) -> u8 {
    x.method()
}
