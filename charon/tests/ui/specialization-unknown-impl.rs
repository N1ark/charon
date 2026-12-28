//@ known-failure
//! Which impl of `Tr` these functions use depends on whether `T = u8`.
#![feature(min_specialization)]
trait Tr {
    fn f(&self);
}
impl<T> Tr for T {
    default fn f(&self) {}
}
impl Tr for u8 {
    fn f(&self) {}
}

fn call_method<T>(x: &T) {
    x.f()
}

fn takes_clause<T: Tr>() {}
fn pass_proof<T>() {
    takes_clause::<T>()
}

fn make_dyn<T: 'static>(x: &T) -> &dyn Tr {
    x
}
