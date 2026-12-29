//! The associated types that ask for `Self: Sized` aren't part of the `dyn` type, nor is that of a
//! method that asks for it and returns `impl Trait`.
trait Trait {
    type Sized
    where
        Self: Sized;
    type Generic<'a>
    where
        Self: Sized + 'a;
    type InDyn;
    fn in_vtable(&self) -> Self::InDyn;
    fn sized(&self) -> Self::Sized
    where
        Self: Sized;
    fn returns_impl(&self) -> impl Iterator<Item = u8>
    where
        Self: Sized;
    fn defaults_to_impl(&self) -> impl Iterator<Item = u8>
    where
        Self: Sized,
    {
        std::iter::empty()
    }
}

impl Trait for u8 {
    type Sized = u16;
    type Generic<'a> = &'a u8;
    type InDyn = u32;
    fn in_vtable(&self) -> u32 {
        0
    }
    fn sized(&self) -> u16 {
        1
    }
    fn returns_impl(&self) -> impl Iterator<Item = u8> {
        std::iter::once(*self)
    }
}

fn generic<T: ?Sized + Trait>(x: &T) -> T::InDyn {
    x.in_vtable()
}

fn main() {
    let x: &dyn Trait<InDyn = u32> = &1u8;
    generic(x);
    x.in_vtable();
}
