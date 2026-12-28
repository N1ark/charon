//@ known-failure
#![feature(min_specialization)]
trait Tr {
    const SIZE: usize;
    fn overridden(&self);
}
impl<T> Tr for T {
    const SIZE: usize = size_of::<T>();
    default fn overridden(&self) {}
}

struct Pair<X, Y>(X, Y);
// The inherited const takes `T = Pair<&'a T, bool>`.
impl<'a, T> Tr for Pair<&'a T, bool> {
    fn overridden(&self) {}
}

fn main() {
    assert!(<Pair<&u8, bool> as Tr>::SIZE == 16);
}
