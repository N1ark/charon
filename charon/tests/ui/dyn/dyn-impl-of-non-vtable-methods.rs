//! The builtin impl of a trait for its own `dyn` type only has the methods that are in the vtable: a
//! `where Self: Sized` method can have type and const parameters, or mention types that make no
//! sense for a `dyn` type, and a `final` method runs the trait's own body.
#![feature(final_associated_functions)]

struct Holds<S> {
    value: S,
    after: u8,
}

trait Trait {
    fn in_vtable(&self) -> u8;
    fn with_const<const N: usize>(&self) -> [u8; N]
    where
        Self: Sized,
    {
        [0; N]
    }
    fn with_type<T>(&self, x: T) -> T
    where
        Self: Sized,
    {
        x
    }
    fn by_value(self) -> Holds<Self>
    where
        Self: Sized,
    {
        Holds {
            value: self,
            after: 0,
        }
    }
    fn required(&self) -> Self
    where
        Self: Sized;
    // `Clone` implies `Sized`.
    fn required_by_clone(&self) -> Self
    where
        Self: Clone;
    final fn finally(&self) -> usize {
        size_of_val(self)
    }
}

impl Trait for u8 {
    fn in_vtable(&self) -> u8 {
        *self
    }
    fn required(&self) -> Self {
        *self
    }
    fn required_by_clone(&self) -> Self {
        *self
    }
}

fn generic<T: ?Sized + Trait>(x: &T) -> u8 {
    x.in_vtable()
}

fn main() {
    let x: &dyn Trait = &1u8;
    generic(x);
    x.finally();
}
