//! The pretty-printer is written in a subset of Rust that can be translated to other languages:
//! functions without loops or mutation, which write into the output of their context. The
//! functions that can't be translated are in `prim`; each target language implements them by hand.
use crate::pretty::formatter::FmtCtx;
pub use charon_pretty_macro::pretty;
use std::fmt::{self, Display};

pub mod prim;

/// A value that can be pretty-printed.
pub trait Pretty {
    /// Writes the value into the output of `c`.
    fn pretty(&self, c: &mut FmtCtx);

    /// Returns a value that implements `Display`. This allows the following:
    /// ```text
    ///     println!("{}", self.with_ctx(ctx));
    /// ```
    fn with_ctx<'a>(&'a self, c: &'a FmtCtx) -> impl Display + 'a {
        fmt::from_fn(move |f| c.write_into(f, |c| self.pretty(c)))
    }

    fn to_string_with_ctx(&self, c: &FmtCtx) -> String {
        c.render(|c| self.pretty(c))
    }
}
