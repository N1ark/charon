//@ charon-args=--alias-large-types 10
// Like `nested-drops.rs`, with higher-ranked proofs.
pub trait Tr<'a> {}
pub struct W<T: for<'a> Tr<'a>>(T);
impl<'a, T: for<'b> Tr<'b>> Tr<'a> for W<T> {}
pub fn f<T: for<'a> Tr<'a>>(_x: W<W<W<W<T>>>>) {}
