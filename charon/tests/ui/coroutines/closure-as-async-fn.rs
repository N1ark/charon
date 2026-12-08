//@ known-failure
//@ charon-args=--mir elaborated
// A closure that returns a future implements the `AsyncFn*` traits. `AsyncFnMut` has a generic
// associated type.
use std::ops::AsyncFnMut;

fn call<F: AsyncFnMut()>(f: F) {}

fn closure_as_async_fn() {
    call(|| async {});
}
