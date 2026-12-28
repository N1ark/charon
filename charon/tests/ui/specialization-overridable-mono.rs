//@ charon-args=--monomorphize --exclude=test_crate::excluded
//! In mono mode we know which impls are used, so there's no need for the impls that specialize them.
#![feature(min_specialization)]
trait Tr {
    fn overridden(&self) {}
}
impl<T> Tr for T {
    default fn overridden(&self) {}
}
mod excluded {
    impl super::Tr for u8 {
        fn overridden(&self) {}
    }
}

trait Sub: Tr {
    fn method(&self);
}
impl<T> Sub for T {
    fn method(&self) {
        // The name of this function mentions the polymorphic impl, so we translate the start of that
        // impl. Its supertrait proof is the only place where we'd care about the impl for `u8`.
        fn nested() {}
        nested();
        self.overridden();
    }
}

fn main() {
    true.method();
}
