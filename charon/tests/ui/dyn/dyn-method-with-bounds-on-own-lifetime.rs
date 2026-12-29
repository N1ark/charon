//! The bounds of a method in the impl for `dyn Trait` can mention the method's own lifetimes.
trait Trait<X> {
    fn method<'a>(&'a self, x: &'a X) -> bool
    where
        &'a X: PartialEq,
    {
        x == x
    }
}

impl Trait<u8> for () {}

fn main() {
    let x: &dyn Trait<u8> = &();
    x.method(&0);
}
