//@ charon-args=--alias-large-types 10
// The value of `<W<..> as Tr>::A` comes from the proof of `W<..>: Tr`, and becomes the type of a
// place.
pub trait Tr {
    type A;
}
pub struct W<T>(T);
impl<T> Tr for W<T> {
    type A = W<W<T>>;
}
pub fn f<T>(x: <W<W<W<W<W<W<T>>>>>> as Tr>::A) -> <W<W<W<W<W<T>>>>> as Tr>::A {
    x.0
}
