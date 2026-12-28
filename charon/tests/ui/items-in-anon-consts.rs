//! Items can be defined inside anonymous constants, which are not always in a body. We should
//! translate them like any other item of the crate.
#![feature(min_specialization)]
#![allow(unused)]

trait Marker {}

struct InArrayLength;
type Alias = [u8; {
    impl Marker for InArrayLength {}
    1
}];
struct InField;
struct Struct(
    [u8; {
        impl Marker for InField {}
        1
    }],
);
struct InDiscriminant;
enum Enum {
    A = {
        impl Marker for InDiscriminant {}
        1
    },
}
struct Generic<const N: usize>;
struct InSignature;
fn signature() -> Generic<
    {
        impl Marker for InSignature {}
        1
    },
> {
    Generic
}
struct InMethodSignature;
struct InMethodBody;
impl Struct {
    fn method(
        x: [u8; {
            impl Marker for InMethodSignature {}
            1
        }],
    ) {
        let _ = [0u8; {
            impl Marker for InMethodBody {}
            1
        }];
    }
}
struct InImplHeader;
impl Marker
    for Generic<
        {
            impl Marker for InImplHeader {}
            1
        },
    >
{
}
struct InInlineConst;
struct InClosure;
fn body() {
    const {
        impl Marker for InInlineConst {}
    }
    let _ = || {
        impl Marker for InClosure {}
    };
}

struct InTraitMethod;
struct InTraitConst;
struct InTraitTypeBound;
struct InDefaultMethod;
trait Trait {
    fn method(
        x: [u8; {
            impl Marker for InTraitMethod {}
            1
        }],
    );
    const CONST: [u8; {
        impl Marker for InTraitConst {}
        1
    }];
    type Type: HasLength<
        {
            impl Marker for InTraitTypeBound {}
            1
        },
    >;
    fn default() {
        impl Marker for InDefaultMethod {}
    }
}
trait HasLength<const N: usize> {}
impl HasLength<1> for u8 {}
struct InImplType;
struct InImplMethod;
impl Trait for Struct {
    fn method(x: [u8; 1]) {
        impl Marker for InImplMethod {}
    }
    const CONST: [u8; 1] = [0];
    type Type = Id<
        [u8; {
            impl Marker for InImplType {}
            1
        }],
    >;
}
struct Id<T>(T);
impl<T> HasLength<1> for Id<T> {}

struct InForeignFn;
unsafe extern "C" {
    fn foreign(
        x: *const [u8; {
            impl Marker for InForeignFn {}
            1
        }],
    );
}
