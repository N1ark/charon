//@ charon-args=--mir=elaborated
//! The proofs about a defaulted associated type must be about its value: "it holds because the
//! trait requires it" would be self-referential in an impl that uses the default.
#![feature(associated_type_defaults)]

trait Bound {
    fn method(self) -> u8;
}
impl Bound for u8 {
    fn method(self) -> u8 {
        self
    }
}
struct Wrapper<T>(T);
impl<T: Bound> Bound for Wrapper<T> {
    fn method(self) -> u8 {
        self.0.method()
    }
}

trait Default {
    type Type: Bound = u8;
}
impl Default for () {}

trait Rpitit {
    fn plain(&self) -> impl Bound {
        3u8
    }
    fn with_clause(self) -> impl Bound
    where
        Self: Sized + Bound,
    {
        Wrapper(self)
    }
    async fn in_async(&self) -> u8 {
        5
    }
}
impl<T> Rpitit for (T,) {}
impl Rpitit for u8 {}

fn call<T: Rpitit + Bound>(x: T) -> u8 {
    x.plain().method() + x.with_clause().method()
}

fn main() {
    call(1u8);
    (1u8,).plain().method();
    let _ = (1u8,).in_async();
}
