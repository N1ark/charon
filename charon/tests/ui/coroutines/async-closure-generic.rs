//@ known-failure
//@ revisions=poly,mono
//@ charon-args=--mir elaborated
//@[mono] charon-args=--monomorphize
use std::ops::AsyncFn;

fn wrap<T: Copy>(x: T) -> impl AsyncFn() -> T {
    async move || x
}

fn use_wrap() {
    wrap(0u8)();
}
