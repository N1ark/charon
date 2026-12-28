//@ known-failure
//! References to an impl that may be specialized once we know the generics. The comments give the
//! value that each function returns for `T = u8`.
#![feature(min_specialization)]

trait Tr {
    fn overridden(&self) -> u8;
    fn final_(&self) -> u8;
    fn provided(&self) -> u8 {
        self.overridden()
    }
}
impl<T> Tr for T {
    default fn overridden(&self) -> u8 {
        0
    }
    fn final_(&self) -> u8 {
        // 1
        self.overridden()
    }
}
impl Tr for u8 {
    fn overridden(&self) -> u8 {
        1
    }
}

// 1
fn method<T>(x: &T) -> u8 {
    x.overridden()
}
// 1; the method itself is known.
fn final_method<T>(x: &T) -> u8 {
    x.final_()
}
// 1; the method itself is known.
fn provided_method<T>(x: &T) -> u8 {
    x.provided()
}
fn bounded<U: Tr>(x: &U) -> u8 {
    x.overridden()
}
// 1
fn trait_proof<T>(x: &T) -> u8 {
    bounded(x)
}
// 1
fn fn_pointer<T>() -> fn(&T) -> u8 {
    <T as Tr>::overridden
}
// 1
fn closure<T>(x: &T) -> u8 {
    (|| x.overridden())()
}

struct WithDrop<T>(T);
impl<T> Drop for WithDrop<T> {
    fn drop(&mut self) {
        // 1
        self.0.overridden();
    }
}

trait Sub: Tr {}
impl<T> Sub for T {}
// 1
fn supertrait<T>(x: &T) -> u8 {
    fn bounded<U: Sub>(x: &U) -> u8 {
        x.overridden()
    }
    bounded(x)
}

// The impl is only chosen when we know the array length.
trait Len {
    fn is_empty_(&self) -> u8;
}
impl<T, const N: usize> Len for [T; N] {
    default fn is_empty_(&self) -> u8 {
        0
    }
}
impl<T> Len for [T; 0] {
    fn is_empty_(&self) -> u8 {
        1
    }
}
// 1 for `N = 0`
fn const_generic<const N: usize>(x: &[u8; N]) -> u8 {
    x.is_empty_()
}

// A chain of specializations, where the impls have different generics and call back into generic
// code.
struct Pair<X, Y>(X, Y);
trait Chain<A> {
    fn chained(&self) -> u8;
    fn inherited(&self) -> u8;
}
impl<A, T> Chain<A> for T {
    default fn chained(&self) -> u8 {
        0
    }
    default fn inherited(&self) -> u8 {
        0
    }
}
impl<X, Y> Chain<u32> for Pair<X, Y> {
    default fn chained(&self) -> u8 {
        chain(&self.0)
    }
    fn inherited(&self) -> u8 {
        1
    }
}
impl<'a, Y> Chain<u32> for Pair<&'a u8, Y> {
    fn chained(&self) -> u8 {
        2
    }
}
// 0
fn chain<T>(x: &T) -> u8 {
    <T as Chain<u32>>::chained(x)
}
// 0 for `X = u8`, 2 for `X = &u8`
fn chain_pair<X>(x: &Pair<X, bool>) -> u8 {
    Chain::<u32>::chained(x)
}

// Here we know which impls are used, whether they're the general or a special one.
fn known_types() {
    true.overridden(); // 0
    3u8.overridden(); // 1
    Chain::<u32>::chained(&Pair(3u8, true)); // 0
    Chain::<u32>::chained(&Pair(&3u8, true)); // 2
    Chain::<u32>::inherited(&Pair(&3u8, true)); // 1
}
