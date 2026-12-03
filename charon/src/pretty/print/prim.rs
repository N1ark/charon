//! The primitives of the pretty-printer: each target language implements them by hand.
use super::Pretty;
use crate::pretty::formatter::FmtCtx;

impl FmtCtx<'_> {
    pub fn list<'x, T: Pretty + ?Sized + 'x>(
        &mut self,
        sep: &str,
        xs: impl IntoIterator<Item = &'x T>,
    ) {
        for (i, x) in xs.into_iter().enumerate() {
            if i > 0 {
                self.write_str(sep);
            }
            x.pretty(self);
        }
    }

    /// Writes `f(x)` for each element `x` of `xs`, separated by `sep`.
    pub fn join_with<X>(
        &mut self,
        xs: impl IntoIterator<Item = X>,
        sep: &str,
        f: impl Fn(&mut FmtCtx<'_>, X),
    ) {
        for (i, x) in xs.into_iter().enumerate() {
            if i > 0 {
                self.write_str(sep);
            }
            f(self, x);
        }
    }
}

impl Pretty for str {
    fn pretty(&self, c: &mut FmtCtx) {
        c.write_str(self)
    }
}

/// The result of a printer used as an argument of `pretty!`.
impl Pretty for () {
    fn pretty(&self, _c: &mut FmtCtx) {}
}
