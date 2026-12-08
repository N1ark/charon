//@ known-failure
//@ charon-args=--mir elaborated
#![feature(async_fn_traits)]
use std::ops::AsyncFnMut;

fn call_mut<T, F: AsyncFnMut() -> T>(f: &mut F) -> F::CallRefFuture<'_> {
    f()
}

fn fn_mut(mut x: u8) {
    let mut f = async || x = 0;
    call_mut(&mut f);
}

// An `AsyncFn` closure used as an `AsyncFnMut` one.
fn fn_as_fn_mut(x: u8) {
    let mut f = async move || x;
    call_mut(&mut f);
}
