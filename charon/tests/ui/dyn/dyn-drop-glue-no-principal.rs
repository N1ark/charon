//@ charon-args=--precise-drops --hide-marker-traits --hide-allocator
//@ charon-args=--include core::marker::Destruct
//! Dropping a `dyn` without principal goes through the root vtable, i.e. the vtable of `Destruct`.
unsafe fn f(x: *mut dyn Send) {
    std::ptr::drop_in_place(x);
}
