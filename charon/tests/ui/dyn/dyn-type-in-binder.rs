//@ charon-args=--precise-drops
//! `dyn` types that mention a lifetime bound outside of them.

/// The arguments of `Fn` and those of its associated type `Output` are the same parameter.
pub fn in_dyn(f: Box<dyn Fn(&dyn Fn(u8) -> u16) -> u32>) -> u32 {
    f(&|x| x as u16)
}

pub fn higher_ranked(f: Box<dyn Fn(&mut dyn FnMut(&str) -> bool) -> u8>) -> u8 {
    f(&mut |s| s.is_empty())
}

#[derive(Clone)]
pub struct Callback {
    f: fn(&mut dyn FnMut(&str) -> bool) -> u8,
}

pub trait Super {
    type Out;
}

pub trait Trait: Super<Out = for<'a> fn(&'a <Self as Trait>::Item)> {
    type Item;
}

/// `Out` is given by the bound on `Super`, and mentions `'x` under one more binder than `Item`.
pub fn given(
    f: for<'x, 'y> fn(&'y dyn Trait<Item = &'x u8, Out = for<'a> fn(&'a &'x u8)>),
) -> impl Clone {
    f.clone()
}
