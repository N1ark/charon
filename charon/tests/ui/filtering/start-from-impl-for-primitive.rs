//@ charon-arg=--start-from={impl crate::Trait for u8}
//@ charon-arg=--start-from={impl crate::Trait for str}
//@ charon-arg=--start-from={impl crate::Trait for ()}
//@ charon-arg=--start-from-if-exists={impl crate::Trait for u32}
//! We can name the impls for primitive types. We should not translate the other ones.
trait Trait {}

impl Trait for u8 {}
impl Trait for str {}
impl Trait for () {}

impl Trait for u16 {}
impl Trait for (u8, u8) {}
struct Struct;
impl Trait for Struct {}
impl<T> Trait for [T] {}
