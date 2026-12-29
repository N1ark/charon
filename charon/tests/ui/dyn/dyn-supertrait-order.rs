//! Rustc skips the duplicate supertraits of a trait. So the list of the supertraits of `Trait<T>`
//! and its order depend on `T`, which must not mix up the associated types of the `dyn` type.
trait First {
    type A;
    fn first(&self) -> Self::A;
}
trait Second {
    type B;
    fn second(&self) -> Self::B;
}
trait Super<T>: First {
    type C;
}

trait Trait<T>: Super<T> + Second + Super<u32, C = char> {}

fn same(x: &dyn Trait<u32, A = u8, B = u16>) -> (u8, u16) {
    (x.first(), x.second())
}

// The same with a trait whose supertraits all have the same associated types.
trait NoType<T>: First {}
trait Trait2<T>: NoType<T> + Second + NoType<u32> {}

fn same2(x: &dyn Trait2<u32, A = u8, B = u16>) -> (u8, u16) {
    (x.first(), x.second())
}
fn distinct2(x: &dyn Trait2<bool, A = u8, B = u16>) -> (u8, u16) {
    (x.first(), x.second())
}
