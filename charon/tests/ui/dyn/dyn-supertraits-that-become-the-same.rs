//! `Super<X>` and `Super<Y>` are the same trait for `X = Y`. The impl of `Super<u32>` for the `dyn`
//! type must still be the third one.
trait Super<Y> {
    fn method(&self);
}
trait Trait<X, Y>: Super<u32> + Super<X> + Super<Y> {}

struct S;
impl Super<u32> for S {
    fn method(&self) {}
}
impl Super<u8> for S {
    fn method(&self) {}
}
impl Trait<u8, u8> for S {}

fn main() {
    let x: &dyn Trait<u8, u8> = &S;
    Super::<u32>::method(x);
    Super::<u8>::method(x);
}
