//@ charon-args=--precise-drops
//! Some of the clauses that a `dyn` type needs to implement its trait mention lifetimes that the
//! type binds.
use std::fmt::Debug;

/// This requires `for<'a> (&'a A, B): Sized`.
pub fn call(f: Box<dyn Fn(&str, u8) -> u8>) -> u8 {
    f("ab", 5)
}

pub trait Trait<X: Debug> {
    fn method(&self, x: X);
}

/// This requires `for<'a> &'a A: Debug`.
pub fn bound(x: Box<dyn for<'a> Trait<&'a str>>) {
    x.method("a")
}

/// The inner type requires `for<'x> (&'x A, B): Sized`, where it doesn't bind `'x`.
pub fn inner(g: Box<dyn for<'x> Fn(&dyn Fn(&'x str, u8) -> u8) -> u8>) -> u8 {
    g(&|s, n| s.len() as u8 + n)
}

pub trait Outlives<'a, T: 'a> {}

/// This doesn't require `for<'a> &'a A: 'a`.
pub fn outlives(_: Box<dyn for<'a> Outlives<'a, &'a str>>) {}
