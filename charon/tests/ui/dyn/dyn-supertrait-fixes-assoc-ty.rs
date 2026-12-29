//! The bound on the supertrait gives the value of `Out`, so `dyn Trait<A, Out = B, ..>` is only
//! well-formed for `A = B`.
trait Super<Y> {
    type Out;
    fn out(&self) -> Self::Out;
}
trait Middle<X>: Super<X, Out = (X, X)> {}
trait Trait<X>: Middle<X> {
    type Own;
    fn own(&self) -> Self::Own;
}

struct S;
impl Super<u8> for S {
    type Out = (u8, u8);
    fn out(&self) -> (u8, u8) {
        (1, 2)
    }
}
impl Middle<u8> for S {}
impl Trait<u8> for S {
    type Own = u16;
    fn own(&self) -> u16 {
        3
    }
}

fn generic<T: ?Sized + Trait<u8>>(x: &T) -> (T::Out, T::Own) {
    (x.out(), x.own())
}

fn main() {
    let x: &dyn Trait<u8, Own = u16> = &S;
    generic(x);
    let _: &dyn Super<u8, Out = (u8, u8)> = x;
}
