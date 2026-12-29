//! A bound on a supertrait can give the value of an associated type from another one of `Self`.
trait Super {
    type Out;
    fn super_method(&self) -> Self::Out;
}
trait Trait: Super<Out = Option<<Self as Trait>::Item>> {
    type Item;
    fn method(&self) -> Self::Item;
}
trait Other {
    type Assoc;
}
// The value of `Assoc` depends on that of `Out`, which depends on `Item`.
trait Chain<X>: Other<Assoc = (X, <Self as Super>::Out)> + Trait {}

fn call(x: &dyn Trait<Item = u8, Out = Option<u8>>) -> Option<u8> {
    let _: u8 = x.method();
    x.super_method()
}

fn generic<T: ?Sized + Trait>(x: &T) -> Option<T::Item> {
    x.super_method()
}

fn call_chain(x: &dyn Chain<bool, Item = u8, Out = Option<u8>, Assoc = (bool, Option<u8>)>) {
    let _: Option<u8> = x.super_method();
    let _: Option<u8> = generic(x);
}

trait Project {
    type Type;
}
impl Project for bool {
    type Type = u8;
}
// `Out` is only `<bool as Project>::Type` up to normalization.
trait Projected: Super<Out = <<Self as Projected>::Item as Project>::Type> {
    type Item: Project;
}

// The value of `Out` can also use `Self` in other ways than through its associated types.
trait UsesSelf: SuperUnsized<Out = <Box<Self> as std::ops::Deref>::Target> {}
trait SuperUnsized {
    type Out: ?Sized;
}

struct S;
impl Super for S {
    type Out = u8;
    fn super_method(&self) -> u8 {
        0
    }
}
impl Projected for S {
    type Item = bool;
}

fn main() {
    let x: &dyn Projected<Item = bool, Out = u8> = &S;
    let _: u8 = x.super_method();
}
