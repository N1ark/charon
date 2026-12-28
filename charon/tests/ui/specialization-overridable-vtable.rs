//@ known-failure
//! A vtable for an impl that may be specialized once we know the generics.
#![feature(min_specialization)]
trait Tr {
    fn overridden(&self) -> u8;
}
impl<T> Tr for T {
    default fn overridden(&self) -> u8 {
        0
    }
}
impl Tr for u8 {
    fn overridden(&self) -> u8 {
        1
    }
}

// Returns an object whose method returns 1 for `T = u8`.
fn vtable<'a, T: 'a>(x: &'a T) -> &'a (dyn Tr + 'a) {
    x
}

// The impls of a trait that is only called don't need a vtable.
trait OnlyCalled {
    fn call(&self) -> u8;
}
impl<T> OnlyCalled for T {
    default fn call(&self) -> u8 {
        0
    }
}
impl OnlyCalled for u8 {
    fn call(&self) -> u8 {
        1
    }
}
// 1 for `T = u8`
fn only_called<T>(x: &T) -> u8 {
    x.call()
}
