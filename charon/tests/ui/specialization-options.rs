//@ revisions=lift-types,exclude,monomorphize-mut
//@[exclude] known-failure
//@[monomorphize-mut] known-failure
//@[lift-types] charon-args=--lift-associated-types=*
//@[exclude] charon-args=--exclude=test_crate::excluded
//@[monomorphize-mut] charon-args=--monomorphize-mut
//! Interaction of various options with impls that may be specialized once we know the generics.
#![feature(min_specialization)]
trait Tr {
    type Ty;
    fn method(&self) -> Option<Self::Ty>;
}
impl<T> Tr for T {
    // This isn't `default` so we know what it is in generic code.
    type Ty = u16;
    default fn method(&self) -> Option<u16> {
        None
    }
}
mod excluded {
    impl super::Tr for u8 {
        fn method(&self) -> Option<u16> {
            Some(0)
        }
    }
}

fn generic<T>(x: &T) -> Option<u16> {
    x.method()
}
fn use_generic(x: &mut u32) {
    generic(&&mut *x);
}
