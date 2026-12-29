//@ charon-args=--precise-drops
//! The values of the associated types mention the right lifetimes in the shapes of `dyn` types.

pub fn call(f: Box<dyn for<'a, 'b> Fn(&'a u8, &'b u8) -> &'b u8>, x: &u8, y: &u8) -> u8 {
    *f(x, y)
}

pub trait Super<Y> {
    type Out;
}

pub trait Trait<X, Y>: Super<Y> {}

/// In MIR, rustc numbers the lifetimes of each predicate separately.
pub fn drop_it(_: Box<dyn for<'a, 'b> Trait<&'a u8, &'b u16, Out = &'b u32>>) {}

/// The lifetime is under one more binder in the argument than in the value.
pub fn drop_fn(_: Box<dyn for<'a, 'b> Trait<&'a u8, fn(&u8, &'b u16), Out = &'b u32>>) {}

pub trait Higher: Super<u8, Out = for<'a> fn(&'a <Self as Higher>::Item)> {
    type Item;
}

/// `Out` is given by the bound on `Super`.
pub fn given(_: Box<dyn Higher<Item = u8, Out = for<'b> fn(&'b u8)>>) {}
