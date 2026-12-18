//@ charon-args=--monomorphize-mut --alias-large-types 10
// Partial monomorphization must find the `&mut` inside this type.
pub struct W<T>(T);
pub fn f<'a>(_x: W<W<W<W<Option<&'a mut bool>>>>>) {}
