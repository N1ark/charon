//@ known-failure
//@ charon-args=--mir elaborated
use std::future::Future;

fn call<F: Future>(f: impl Fn() -> F) -> F {
    f()
}

// An async closure whose future doesn't borrow from the closure also implements `Fn`.
fn not_lending() {
    call(async || 0);
}
