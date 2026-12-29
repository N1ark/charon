//! The methods of the impl for `dyn Trait` have the same bounds as those of the trait.
trait Trait<X> {
    type Type;
    fn bounded(&self) -> X
    where
        X: Default,
        Self::Type: Copy,
    {
        X::default()
    }
}

impl Trait<u16> for () {
    type Type = u8;
}

fn generic<X: Default>(x: &dyn Trait<X, Type = u8>) -> X {
    x.bounded()
}

fn main() {
    let x: &dyn Trait<u16, Type = u8> = &();
    x.bounded();
    generic(x);
}
