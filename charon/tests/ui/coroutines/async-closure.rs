//@ known-failure
//@ charon-args=--mir elaborated
#![feature(async_fn_traits)]
use std::ops::AsyncFn;

fn call<F: AsyncFn() -> u8>(f: &F) -> F::CallRefFuture<'_> {
    f()
}

// The future borrows the state of the closure.
fn lending(x: u8) {
    let f = async move || x;
    call(&f);
}

// The future copies the reference captured by the closure instead of borrowing the closure.
fn copies_ref(x: &u8) {
    let f = async || *x;
    call(&f);
}
