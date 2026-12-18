//@ revisions=poly,mono
//@ charon-args=--precise-drops --desugar-drops --hide-marker-traits --hide-allocator
//@ charon-args=--include core::ptr::drop_in_place
//@[mono] charon-args=--monomorphize
//! Dropping a `dyn` with auto traits through its vtable: the drop shim takes the `dyn` without
//! auto traits.
trait Super {}
trait Sub: Super {}

struct A(dyn Super + Send);
struct B(dyn Sub + Send);

unsafe fn f(a: *mut A, b: *mut B, c: *mut (dyn Super + Send)) {
    std::ptr::drop_in_place(a);
    std::ptr::drop_in_place(b);
    // The generic body of `drop_in_place` drops the `dyn` once instantiated.
    std::ptr::drop_in_place(c);
}
