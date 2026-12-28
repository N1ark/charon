//@ known-failure
//@ aux-crate=specialization-foreign-aux.rs
//! The specializations of a foreign impl can be in either crate.
#![feature(min_specialization)]
use specialization_foreign_aux::Tr;

struct Local;
impl Tr for Local {
    fn method(&self) -> u8 {
        2
    }
}

// 1 for `T = u8`, 2 for `T = Local`
fn generic<T>(x: &T) -> u8 {
    x.method()
}
