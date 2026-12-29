//! We can use the methods of the builtin impls (here those of `dyn Trait` and tuples) as functions.
trait Trait<X> {
    fn method(&self) -> u32;
    fn early_bound<'a>(&self, x: &'a X) -> &'a X
    where
        X: 'a;
}

fn call_method(x: Option<&dyn Trait<u8>>) -> Option<u32> {
    x.map(Trait::method)
}

fn call_early_bound<'a>(x: &dyn Trait<u8>, y: &'a u8) -> &'a u8 {
    let f = <dyn Trait<u8> as Trait<u8>>::early_bound;
    f.clone()(x, y)
}

fn call_clone(x: Option<&(u8, u16)>) -> Option<(u8, u16)> {
    x.map(Clone::clone)
}

// The `Clone` impl for the type of `T::clone` has a method with the same scope for its late-bound
// lifetimes as the impl itself.
fn clone_of_clone<T: Clone>(x: &T) -> T {
    let f = T::clone;
    f.clone()(x)
}

fn as_dyn_fn(x: &(u8, u16)) -> (u8, u16) {
    let f: &dyn Fn(&(u8, u16)) -> (u8, u16) = &<(u8, u16) as Clone>::clone;
    f(x)
}

fn main() {}
