//@ charon-args=--start-from=crate::call_method
#![feature(min_specialization, rustc_attrs)]
#![allow(internal_features)]
#[rustc_specialization_trait]
trait Inner {}
impl Inner for u8 {}

#[rustc_specialization_trait]
trait Marker {}
impl<T: Inner> Marker for [T] {}

trait Tr {
    fn f();
}
impl<T: ?Sized> Tr for T {
    default fn f() {}
}
impl<T: Marker + ?Sized> Tr for T {
    fn f() {}
}

// This uses the second impl if `T: Marker`, so we need to know which types implement it.
fn call_method<T>() {
    <T as Tr>::f()
}
