//@ charon-args=--mir optimized --translate-track-caller
//@ rustc-args=-Zinline-mir
//@ charon-args=--raw-consts
#![feature(core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::caller_location;
use std::panic::Location;

type Loc = &'static Location<'static>;

#[track_caller]
#[inline(never)]
fn tracked() -> Loc {
    caller_location()
}

#[track_caller]
#[inline(always)]
fn tracked_inlined() -> Loc {
    caller_location()
}

#[inline(always)]
fn untracked_inlined() -> (Loc, Loc) {
    (tracked(), tracked_inlined())
}

#[track_caller]
#[inline(never)]
fn tracked_outer() -> (Loc, Loc, (Loc, Loc)) {
    (tracked(), tracked_inlined(), untracked_inlined())
}

fn main() {
    tracked_inlined();
    untracked_inlined();
    tracked_outer();
}
