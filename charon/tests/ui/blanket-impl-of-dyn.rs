//! A blanket impl that also covers types that are not `Sized`. `dyn Trait` has an impl of its own,
//! which rustc prefers, so in a generic function we can't know that the blanket impl is the one
//! that will be used. The comments give the value that each function returns if `x` points to a
//! `u8`.
#![feature(final_associated_functions)]
use std::mem::size_of_val;

trait Tr {
    fn required(&self) -> usize;
    fn provided(&self) -> usize {
        size_of_val(self) + is_dyn::<Self>()
    }
    final fn final_(&self) -> usize {
        is_dyn::<Self>()
    }
}
impl<T: ?Sized> Tr for T {
    fn required(&self) -> usize {
        is_dyn::<T>()
    }
}
trait Sub: Tr {}
impl<T: ?Sized> Sub for T {}

// 0 for `u8`, 1 for `dyn Trait`.
fn is_dyn<T: ?Sized>() -> usize {
    (size_of::<&T>() > size_of::<&u8>()) as usize
}

// 0 for `T = dyn Tr`, `dyn Tr + Send` and `dyn Sub`
fn required<T: ?Sized>(x: &T) -> usize {
    x.required()
}
// 1 for `T = dyn Tr`
fn provided<T: ?Sized>(x: &T) -> usize {
    x.provided()
}
// 1 for `T = dyn Tr`; this is never a virtual call.
fn final_method<T: ?Sized>(x: &T) -> usize {
    x.final_()
}
fn bounded<U: ?Sized + Tr>(x: &U) -> usize {
    x.required()
}
// 0 for `T = dyn Tr`
fn trait_proof<T: ?Sized>(x: &T) -> usize {
    bounded(x)
}

// The type is known to be a `dyn` type, but whether it has the impl we want depends on `A`.
trait Generic<A> {
    fn generic(&self) -> usize;
}
impl<A, T: ?Sized> Generic<A> for T {
    fn generic(&self) -> usize {
        is_dyn::<T>()
    }
}
// 0 for `A = u8`, 1 for `A = u16`
fn dyn_with_params<A>(x: &dyn Generic<A>) -> usize {
    <dyn Generic<A> as Generic<u8>>::generic(x)
}

// `T` can't be a `dyn` type.
fn sized<T>(x: &T) -> usize {
    x.required()
}
// `dyn NotDynCompatible` doesn't exist.
trait NotDynCompatible {
    fn not_dyn<A>(&self);
}
impl<T: ?Sized> NotDynCompatible for T {
    fn not_dyn<A>(&self) {}
}
fn not_dyn_compatible<T: ?Sized>(x: &T) {
    x.not_dyn::<u8>()
}
// `[T]` isn't a `dyn` type either.
fn slice<T>(x: &[T]) -> usize {
    x.required()
}

// Here we know which impls are used.
fn known_types(x: &dyn Tr) {
    x.required(); // 0
    3u8.required(); // 0
    required::<dyn Tr>(x);
}
