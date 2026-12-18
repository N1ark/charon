//! The shape of a fn pointer type freshens the types that have binders of their own, like
//! `fn(&u8)` here.
fn call<F: FnOnce(A), A>(f: F, x: A) {
    f(x)
}

pub fn test(f: fn(fn(&u8)), x: fn(&u8)) {
    call(f, x)
}
