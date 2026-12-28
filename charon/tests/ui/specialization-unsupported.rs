//@ known-failure
#![feature(specialization)]
#![allow(incomplete_features)]
trait DefaultType {
    type A;
}
impl<T> DefaultType for T {
    default type A = u32;
}

trait DefaultImpl {
    fn f();
}
default impl<T> DefaultImpl for T {}
