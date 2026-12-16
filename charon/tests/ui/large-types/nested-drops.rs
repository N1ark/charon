//@ charon-args=--precise-drops
// With precise drops, `W<X>` comes with a proof of `X: Destruct`, which mentions `X` again. This
// makes the size of the type grow exponentially with its nesting depth.
pub struct W<T>(T);
pub fn f<T>(_x: W<W<W<W<W<T>>>>>) {}
