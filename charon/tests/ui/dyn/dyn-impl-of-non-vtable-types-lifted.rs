//@ known-failure
//@ charon-args=--hide-marker-traits --lift-associated-types=*
//! `Sized` isn't part of the `dyn` type, so there's no value to lift for it. We can't tell that it
//! isn't needed, as the clause that says so is hidden.
trait Trait {
    type Sized
    where
        Self: Sized;
    fn in_vtable(&self) -> u8;
}

fn generic<T: ?Sized + Trait>(x: &T) -> u8 {
    x.in_vtable()
}

fn at_dyn(x: &dyn Trait) {
    generic(x);
}

fn main() {}
