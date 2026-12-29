//@ charon-args=--targets=x86_64-unknown-linux-gnu,x86_64-apple-darwin
//! Rustc sorts the predicates of a `dyn` type in an order that depends on the target. The params
//! of the vtable must be the same for both.
fn foo(x: &dyn IntoIterator<Item = u8, IntoIter = std::vec::IntoIter<u8>>) -> usize {
    size_of_val(x)
}
