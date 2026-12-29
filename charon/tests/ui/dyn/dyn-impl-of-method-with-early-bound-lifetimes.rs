//! The methods of the impl for `dyn Trait` have the early-bound lifetimes of those of the trait.
trait Trait<X> {
    fn in_signature<'a>(&'a self, x: &'a X) -> &'a X
    where
        X: 'a;
    fn not_in_signature<'a>(&self) -> u8
    where
        X: 'a,
    {
        0
    }
}

impl<X> Trait<X> for () {
    fn in_signature<'a>(&'a self, x: &'a X) -> &'a X
    where
        X: 'a,
    {
        x
    }
}

fn generic<T: ?Sized + Trait<u16>>(x: &T) -> u16 {
    *x.in_signature(&1)
}

fn main() {
    let x: &dyn Trait<u16> = &();
    x.in_signature(&0);
    x.not_in_signature();
    generic(x);
}
