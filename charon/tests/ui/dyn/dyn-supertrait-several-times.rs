//! `Super` is a supertrait twice, with different args and values of `Out`. We must keep them apart.
trait Super<Y> {
    type Out;
    fn out(&self, y: Y) -> Self::Out;
}
trait Both<X>: Super<X, Out = u8> + Super<u32, Out = u16> {}
trait Same<X>: Super<X, Out = u16> + Super<u32, Out = u16> {}

struct S;
impl Super<bool> for S {
    type Out = u8;
    fn out(&self, _: bool) -> u8 {
        1
    }
}
impl Super<u32> for S {
    type Out = u16;
    fn out(&self, _: u32) -> u16 {
        2
    }
}
impl Both<bool> for S {}
// The two supertraits are the same.
impl Same<u32> for S {}

// There is no way to write `dyn Open`, but it has a vtable.
trait Open<X>: Super<X> + Super<u32> {}
impl Open<bool> for S {}

trait Project {
    type Type;
}
impl Project for bool {
    type Type = u8;
}
trait Projected<X: Project>: Super<X, Out = X::Type> {}
impl Projected<bool> for S {}

fn main() {
    let x: &dyn Both<bool> = &S;
    let _: u8 = x.out(true);
    let _: u16 = x.out(0u32);
    let _: &dyn Same<u32> = &S;
    let x: &dyn Projected<bool> = &S;
    let _: u8 = x.out(true);
}
