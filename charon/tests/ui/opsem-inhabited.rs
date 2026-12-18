//@ charon-args=--print-layouts --collect-instantiated-layouts
#![feature(never_type)]

struct RefNever(&'static !);

struct GenericRef<'a, T>(&'a T);
struct UsesGenericRef(GenericRef<'static, !>);

struct RecursiveRef(&'static RecursiveRef);
struct RecursiveRefNever(&'static RecursiveRefNever, &'static !);

struct MutualA(&'static MutualB);
struct MutualB(&'static MutualA);

union GenericUnion<T: Copy> {
    x: T,
}
