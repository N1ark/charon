//@ charon-args=--precise-drops
//@ no-serialize
//@ no-check-output
// This used to be exponential in the nesting depth of `Big`, because several passes walked
// hash-consed values as trees. The outputs (and the non-deduplicated llbc that tests write) are
// exponential too, hence we don't record them.
#![no_std]
pub struct S<T>(pub T);
type Big = S<S<S<S<S<S<S<S<S<u8>>>>>>>>>;
pub fn f() {
    let _ = |_: Big| {};
}
