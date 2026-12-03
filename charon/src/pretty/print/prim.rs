//! The primitives of the pretty-printer: each target language implements them by hand.
use super::Pretty;
use crate::ast::*;
use crate::pretty::formatter::FmtCtx;
use std::borrow::Cow;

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

    /// The lines that `print` writes, without the line breaks at its start and end.
    pub fn lines(&self, print: impl FnOnce(&mut FmtCtx<'_>)) -> Vec<String> {
        self.render(print)
            .trim_matches('\n')
            .lines()
            .map(|line| line.to_string())
            .collect()
    }

    /// Writes what `print` writes, as a Rust string literal.
    pub fn quoted(&mut self, print: impl FnOnce(&mut FmtCtx<'_>)) {
        let text = self.render(print);
        write!(self, "{text:?}")
    }

    /// The context inside the binder of `params`.
    pub fn push_params<'a>(&'a mut self, params: &'a GenericParams) -> FmtCtx<'a> {
        self.push_binder(Cow::Borrowed(params))
    }

    /// The context inside the binder of `params`, with all its parameters printed as `_`.
    pub fn push_anonymized_params(&mut self, params: &GenericParams) -> FmtCtx<'_> {
        let underscore = "_".to_string();
        let params = GenericParams {
            regions: params.regions.map_ref(|x| RegionParam {
                name: Some(underscore.clone()),
                ..*x
            }),
            types: params.types.map_ref(|x| TypeParam {
                name: underscore.clone(),
                ..*x
            }),
            const_generics: params.const_generics.map_ref(|x| ConstGenericParam {
                name: underscore.clone(),
                ty: x.ty.clone(),
                index: x.index,
            }),
            trait_clauses: params.trait_clauses.clone(),
            ..GenericParams::empty()
        };
        self.push_binder(Cow::Owned(params))
    }
}

/// `x` in hexadecimal, e.g. `0x2a`.
pub fn hex_byte(x: u8) -> String {
    format!("{x:#04x}")
}

/// The character as it is written in a Rust character literal.
pub fn escape_char(c: char) -> String {
    c.escape_debug().to_string()
}

/// The string as it is written in a Rust string literal.
pub fn escape_str(s: &str) -> String {
    s.replace("\\", "\\\\").replace("\n", "\\n")
}

impl Pretty for str {
    fn pretty(&self, c: &mut FmtCtx) {
        c.write_str(self)
    }
}

impl Pretty for String {
    fn pretty(&self, c: &mut FmtCtx) {
        c.write_str(self)
    }
}

/// The result of a printer used as an argument of `pretty!`.
impl Pretty for () {
    fn pretty(&self, _c: &mut FmtCtx) {}
}

impl<T: Pretty + ?Sized> Pretty for &T {
    fn pretty(&self, c: &mut FmtCtx) {
        (**self).pretty(c)
    }
}

impl Pretty for bool {
    fn pretty(&self, c: &mut FmtCtx) {
        c.write_str(if *self { "true" } else { "false" })
    }
}

/// Types that are printed by their `Display` impl.
macro_rules! pretty_via_display {
    ($($ty:ty),*) => {
        $(impl Pretty for $ty {
            fn pretty(&self, c: &mut FmtCtx) {
                write!(c, "{self}")
            }
        })*
    };
}
pretty_via_display!(u8, u16, u64, u128, usize, i128);

impl Pretty for ustr::Ustr {
    fn pretty(&self, c: &mut FmtCtx) {
        c.write_str(self.as_str())
    }
}

impl Pretty for from_rustc::LangItem {
    fn pretty(&self, c: &mut FmtCtx) {
        write!(c, "{self:?}")
    }
}

impl ItemId {
    /// Writes the id as `Debug` does.
    pub fn pretty_debug(&self, c: &mut FmtCtx) {
        write!(c, "{self:?}")
    }
}

impl VTableField {
    /// Writes the field as `Debug` does.
    pub fn pretty_debug(&self, c: &mut FmtCtx) {
        write!(c, "{self:?}")
    }
}
