//@ revisions=poly,mono
//@ charon-args=--translate-track-caller
//@[mono] charon-args=--monomorphize
//@ charon-args=--raw-consts
#![feature(core_intrinsics, closure_track_caller, stmt_expr_attributes)]
#![allow(internal_features)]
use std::intrinsics::caller_location;
use std::panic::Location;

type Loc = &'static Location<'static>;

fn untracked() -> Loc {
    caller_location()
}

#[track_caller]
fn tracked() -> Loc {
    caller_location()
}

#[track_caller]
fn tracked_nested() -> Loc {
    tracked()
}

trait Trait {
    #[track_caller]
    fn tracked_decl(&self) -> Loc;
    fn tracked_impl(&self) -> Loc;
    #[track_caller]
    fn tracked_default(&self) -> Loc {
        caller_location()
    }
}

impl Trait for () {
    fn tracked_decl(&self) -> Loc {
        caller_location()
    }
    #[track_caller]
    fn tracked_impl(&self) -> Loc {
        caller_location()
    }
}

struct S;
impl Drop for S {
    #[track_caller]
    fn drop(&mut self) {
        caller_location();
    }
}

fn generic<T: Trait>(x: &T) {
    x.tracked_decl();
    x.tracked_impl();
    x.tracked_default();
}

fn dynamic(x: &dyn Trait) {
    x.tracked_decl();
    x.tracked_impl();
    x.tracked_default();
}

fn call_fn(f: impl Fn() -> Loc) -> Loc {
    f()
}

fn main() {
    untracked();
    tracked();
    tracked_nested();

    ().tracked_decl();
    ().tracked_impl();
    ().tracked_default();
    generic(&());
    dynamic(&());

    let f: fn() -> Loc = tracked;
    f();
    call_fn(tracked);

    let c = #[track_caller]
    || caller_location();
    c();
    call_fn(c);
    let f: fn() -> Loc = c;
    f();

    let _s = S;
}
