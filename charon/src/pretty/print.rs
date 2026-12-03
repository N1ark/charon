//! The pretty-printer is written in a subset of Rust that can be translated to other languages:
//! functions without loops or mutation, which write into the output of their context. The
//! functions that can't be translated are in `prim`; each target language implements them by hand.
use crate::pretty::formatter::FmtCtx;
pub use charon_pretty_macro::pretty;

pub mod prim;

/// A value that can be pretty-printed.
pub trait Pretty {
    /// Writes the value into the output of `c`.
    fn pretty(&self, c: &mut FmtCtx);
}
