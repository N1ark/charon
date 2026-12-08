//@ known-failure
//@ revisions=poly,mono
//@ charon-args=--mir elaborated
//@[mono] charon-args=--monomorphize
#![feature(async_fn_traits)]
use std::ops::AsyncFnOnce;

fn call_once<T, F: AsyncFnOnce(u8) -> T>(f: F) -> F::CallOnceFuture {
    f(0)
}

// An `AsyncFnOnce` closure: it moves out of its state.
fn consume(s: String) {
    call_once(async move |_| s);
}

// An `AsyncFn` closure called by value: the future owns the state of the closure instead of
// borrowing it.
fn by_move(x: u8) {
    let f = async move |_| x;
    call_once(f);
}
