#![feature(min_specialization, rustc_attrs)]
#![allow(internal_features)]
trait Super {}
#[rustc_specialization_trait]
trait Marker: Super {}

trait Tr {
    fn f();
}
impl<T: Super> Tr for T {
    default fn f() {}
}
// The proof of `T: Super` required by the other impl comes from `T: Marker`.
impl<T: Marker> Tr for T {
    fn f() {}
}
