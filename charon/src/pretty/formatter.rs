use rustc_hash::FxHashMap as HashMap;
use std::borrow::Cow;
use std::fmt;
use std::sync::LazyLock;

use crate::ast::*;
use crate::ids::IndexVec;
use crate::pretty::FmtWithCtx;
use crate::utils::TAB_INCR;

pub trait IntoFormatter {
    type C: AstFormatter;
    fn into_fmt(self) -> Self::C;
}

/// An [`AstFormatter`] contains the context required to pretty-print the ast. An ast type can then
/// be pretty-printed using the [`FmtWithCtx`] trait.
pub trait AstFormatter: Sized {
    type Reborrow<'a>: AstFormatter + 'a
    where
        Self: 'a;

    fn get_crate(&self) -> Option<&TranslatedCrate>;
    /// The context to print with `Pretty`.
    fn fmt_ctx(&self) -> FmtCtx<'_>;

    fn include_layouts(&self) -> bool {
        false
    }
    fn include_safety(&self) -> bool {
        false
    }
    fn hide_storage_statements(&self) -> bool {
        false
    }

    fn no_generics<'a>(&'a self) -> Self::Reborrow<'a>;
    fn set_generics<'a>(&'a self, generics: &'a GenericParams) -> Self::Reborrow<'a>;
    fn set_current_type<'a>(&'a self, type_id: TypeDeclId) -> Self::Reborrow<'a>;
    fn set_locals<'a>(&'a self, locals: &'a Locals) -> Self::Reborrow<'a>;
    fn push_binder<'a>(&'a self, new_params: Cow<'a, GenericParams>) -> Self::Reborrow<'a>;
    fn push_bound_regions<'a>(
        &'a self,
        regions: &'a IndexVec<RegionId, RegionParam>,
    ) -> Self::Reborrow<'a> {
        self.push_binder(Cow::Owned(GenericParams {
            regions: regions.clone(),
            ..Default::default()
        }))
    }
    /// Return the depth of binders we're under.
    fn binder_depth(&self) -> usize;

    fn increase_indent<'a>(&'a self) -> Self::Reborrow<'a>;
    fn reset_indent<'a>(&'a self) -> Self::Reborrow<'a>;
    fn indent(&self) -> String;

    fn format_local_id(&self, f: &mut fmt::Formatter<'_>, id: LocalId) -> fmt::Result;
    fn format_bound_var<Id: TypeLevelVar>(
        &self,
        f: &mut fmt::Formatter<'_>,
        var: DeBruijnVar<Id>,
        var_prefix: &str,
        fmt_var: impl Fn(&Id::Param) -> Option<String>,
    ) -> fmt::Result;

    fn format_method_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        trait_id: TraitDeclId,
        method_id: TraitMethodId,
    ) -> fmt::Result {
        if let Some(translated) = self.get_crate()
            && let Some(names) = translated.assoc_item_names.get(trait_id)
            && let Some(name) = names.methods.get(method_id).copied()
        {
            write!(f, "{name}")
        } else {
            write!(f, "{}", method_id.to_pretty_string())
        }
    }
    fn format_assoc_type_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        trait_id: TraitDeclId,
        type_id: AssocTypeId,
    ) -> fmt::Result {
        if let Some(translated) = self.get_crate()
            && let Some(names) = translated.assoc_item_names.get(trait_id)
            && let Some(name) = names.types.get(type_id).copied()
        {
            write!(f, "{name}")
        } else {
            write!(f, "{}", type_id.to_pretty_string())
        }
    }
    fn format_assoc_const_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        trait_id: TraitDeclId,
        const_id: AssocConstId,
    ) -> fmt::Result {
        if let Some(translated) = self.get_crate()
            && let Some(names) = translated.assoc_item_names.get(trait_id)
            && let Some(name) = names.consts.get(const_id).copied()
        {
            write!(f, "{name}")
        } else {
            write!(f, "{}", const_id.to_pretty_string())
        }
    }
    fn format_assoc_item_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        trait_id: TraitDeclId,
        item_id: AssocItemId,
    ) -> fmt::Result {
        match item_id {
            AssocItemId::Type(id) => self.format_assoc_type_name(f, trait_id, id),
            AssocItemId::Method(id) => self.format_method_name(f, trait_id, id),
            AssocItemId::Const(id) => self.format_assoc_const_name(f, trait_id, id),
        }
    }

    fn format_enum_variant_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        type_id: TypeDeclId,
        variant_id: VariantId,
    ) -> fmt::Result {
        let variant = if let Some(translated) = self.get_crate()
            && let Some(def) = translated.type_decls.get(type_id)
        {
            match &def.kind {
                TypeDeclKind::Enum(variants) => &variants.get(variant_id).unwrap().name,
                TypeDeclKind::Struct(..) | TypeDeclKind::Union(..) => "_",
                TypeDeclKind::Opaque | TypeDeclKind::Alias(..) | TypeDeclKind::Error(..) => {
                    &variant_id.to_pretty_string()
                }
            }
        } else {
            &variant_id.to_pretty_string()
        };
        write!(f, "{variant}")
    }
    fn format_current_variant_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        variant_id: VariantId,
    ) -> fmt::Result;
    fn format_enum_variant(
        &self,
        f: &mut fmt::Formatter<'_>,
        type_id: TypeDeclId,
        variant_id: VariantId,
    ) -> fmt::Result {
        write!(f, "{}::", type_id.with_ctx(self))?;
        self.format_enum_variant_name(f, type_id, variant_id)?;
        Ok(())
    }

    fn format_field_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        type_id: TypeDeclId,
        opt_variant_id: Option<VariantId>,
        field_id: FieldId,
    ) -> fmt::Result {
        let field_name = if let Some(translated) = self.get_crate()
            && let Some(def) = translated.type_decls.get(type_id)
        {
            match (&def.kind, opt_variant_id) {
                (TypeDeclKind::Enum(variants), Some(variant_id)) => {
                    Some(&variants[variant_id].fields[field_id].name)
                }
                (TypeDeclKind::Struct(fields) | TypeDeclKind::Union(fields), _) => {
                    Some(&fields[field_id].name)
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(field_name) = field_name {
            write!(f, "{field_name}")
        } else {
            write!(f, "{field_id}")
        }
    }
    fn format_current_field_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        _variant_id: VariantId,
        field_id: FieldId,
    ) -> fmt::Result;
}

/// Context for formatting.
#[derive(Default)]
pub struct FmtCtx<'a> {
    pub translated: Option<&'a TranslatedCrate>,
    pub include_layouts: bool,
    pub include_safety: bool,
    pub hide_storage_statements: bool,
    pub current_type: Option<TypeDeclId>,
    /// Generics form a stack, where each binder introduces a new level. For DeBruijn indices to
    /// work, we keep the innermost parameters at the start of the vector.
    pub generics: BindingStack<Cow<'a, GenericParams>>,
    pub local_names: Option<Cow<'a, IndexVec<LocalId, String>>>,
    pub indent_level: usize,
    /// Where the printers write.
    pub out: Output<'a>,
}

/// The output of the printers: nothing in the contexts that only hold settings.
#[derive(Default)]
pub struct Output<'a>(Option<&'a mut (dyn fmt::Write + 'a)>);

impl Output<'_> {
    fn reborrow(&mut self) -> Output<'_> {
        match &mut self.0 {
            Some(out) => Output(Some(&mut **out)),
            None => Output(None),
        }
    }

    fn write_str(&mut self, s: &str) {
        if let Some(out) = &mut self.0 {
            // The writer keeps the first error.
            let _ = out.write_str(s);
        }
    }

    fn write_fmt(&mut self, args: fmt::Arguments<'_>) {
        if let Some(out) = &mut self.0 {
            let _ = out.write_fmt(args);
        }
    }
}

/// A line break followed by indentation for many levels.
static NEW_LINE: LazyLock<String> = LazyLock::new(|| format!("\n{}", TAB_INCR.repeat(64)));

/// A writer that keeps the first error of `out`, and ignores the writes after it.
struct Sticky<'a, 'f> {
    out: &'a mut fmt::Formatter<'f>,
    result: fmt::Result,
}

impl fmt::Write for Sticky<'_, '_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.result.is_ok() {
            self.result = self.out.write_str(s);
        }
        Ok(())
    }
}

impl<'c> AstFormatter for FmtCtx<'c> {
    type Reborrow<'a>
        = FmtCtx<'a>
    where
        Self: 'a;

    fn get_crate(&self) -> Option<&TranslatedCrate> {
        self.translated
    }
    fn fmt_ctx(&self) -> FmtCtx<'_> {
        self.settings()
    }

    fn include_layouts(&self) -> bool {
        self.include_layouts
    }
    fn include_safety(&self) -> bool {
        self.include_safety
    }
    fn hide_storage_statements(&self) -> bool {
        self.hide_storage_statements
    }

    fn no_generics<'a>(&'a self) -> Self::Reborrow<'a> {
        FmtCtx {
            generics: BindingStack::empty(),
            ..self.settings()
        }
    }
    fn set_generics<'a>(&'a self, generics: &'a GenericParams) -> Self::Reborrow<'a> {
        FmtCtx {
            generics: BindingStack::new(Cow::Borrowed(generics)),
            ..self.settings()
        }
    }
    fn set_current_type<'a>(&'a self, type_id: TypeDeclId) -> Self::Reborrow<'a> {
        FmtCtx {
            current_type: Some(type_id),
            ..self.settings()
        }
    }
    fn set_locals<'a>(&'a self, locals: &'a Locals) -> Self::Reborrow<'a> {
        FmtCtx {
            local_names: Some(Cow::Owned(compute_local_names(locals))),
            ..self.settings()
        }
    }
    fn push_binder<'a>(&'a self, new_params: Cow<'a, GenericParams>) -> Self::Reborrow<'a> {
        let mut ret = self.settings();
        ret.generics.push(new_params);
        ret
    }
    fn binder_depth(&self) -> usize {
        self.generics.len()
    }

    fn increase_indent<'a>(&'a self) -> Self::Reborrow<'a> {
        FmtCtx {
            indent_level: self.indent_level + 1,
            ..self.settings()
        }
    }
    fn reset_indent<'a>(&'a self) -> Self::Reborrow<'a> {
        FmtCtx {
            indent_level: 0,
            ..self.settings()
        }
    }
    fn indent(&self) -> String {
        TAB_INCR.repeat(self.indent_level)
    }

    fn format_local_id(&self, f: &mut fmt::Formatter<'_>, id: LocalId) -> fmt::Result {
        if let Some(local_names) = &self.local_names {
            write!(f, "{}", local_names[id])
        } else {
            write!(f, "_{id}")
        }
    }

    fn format_current_variant_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        variant_id: VariantId,
    ) -> fmt::Result {
        match self.current_type {
            Some(type_id) => self.write_into(f, |c| c.enum_variant_name(type_id, variant_id)),
            None => write!(f, "{variant_id}"),
        }
    }

    fn format_current_field_name(
        &self,
        f: &mut fmt::Formatter<'_>,
        variant_id: VariantId,
        field_id: FieldId,
    ) -> fmt::Result {
        match self.current_type {
            Some(type_id) => {
                self.write_into(f, |c| c.field_name(type_id, Some(variant_id), field_id))
            }
            None => write!(f, "{field_id}"),
        }
    }

    fn format_bound_var<Id: TypeLevelVar>(
        &self,
        f: &mut fmt::Formatter<'_>,
        var: DeBruijnVar<Id>,
        var_prefix: &str,
        fmt_var: impl Fn(&Id::Param) -> Option<String>,
    ) -> fmt::Result {
        if self.generics.is_empty() {
            return write!(f, "{var_prefix}{var}");
        }
        match self.generics.get_var_with_outermost_free(var) {
            None => write!(f, "missing({var_prefix}{var})"),
            Some(v) => match fmt_var(v) {
                Some(name) => write!(f, "{name}"),
                None => {
                    write!(f, "{var_prefix}")?;
                    let (dbid, varid) = self.generics.as_bound_var_with_outermost_free(var);
                    let depth = self.generics.depth().index() - dbid.index();
                    if depth == 0 {
                        write!(f, "{varid}")
                    } else {
                        write!(f, "{varid}_{depth}")
                    }
                }
            },
        }
    }
}

/// The contexts that the printers write in.
impl<'c> FmtCtx<'c> {
    pub fn push_bound_regions<'a>(
        &'a mut self,
        regions: &'a IndexVec<RegionId, RegionParam>,
    ) -> FmtCtx<'a> {
        self.push_binder(Cow::Owned(GenericParams {
            regions: regions.clone(),
            ..Default::default()
        }))
    }
    pub fn get_crate(&self) -> Option<&'c TranslatedCrate> {
        self.translated
    }

    pub fn no_generics<'a>(&'a mut self) -> FmtCtx<'a> {
        FmtCtx {
            generics: BindingStack::empty(),
            ..self.reborrow()
        }
    }
    pub fn set_generics<'a>(&'a mut self, generics: &'a GenericParams) -> FmtCtx<'a> {
        FmtCtx {
            generics: BindingStack::new(Cow::Borrowed(generics)),
            ..self.reborrow()
        }
    }
    pub fn set_current_type<'a>(&'a mut self, type_id: TypeDeclId) -> FmtCtx<'a> {
        FmtCtx {
            current_type: Some(type_id),
            ..self.reborrow()
        }
    }
    pub fn set_locals<'a>(&'a mut self, locals: &'a Locals) -> FmtCtx<'a> {
        FmtCtx {
            local_names: Some(Cow::Owned(compute_local_names(locals))),
            ..self.reborrow()
        }
    }
    pub fn push_binder<'a>(&'a mut self, new_params: Cow<'a, GenericParams>) -> FmtCtx<'a> {
        let mut ret = self.reborrow();
        ret.generics.push(new_params);
        ret
    }
    pub fn increase_indent<'a>(&'a mut self) -> FmtCtx<'a> {
        FmtCtx {
            indent_level: self.indent_level + 1,
            ..self.reborrow()
        }
    }
    pub fn reset_indent<'a>(&'a mut self) -> FmtCtx<'a> {
        FmtCtx {
            indent_level: 0,
            ..self.reborrow()
        }
    }
    /// Writes `s` into the output.
    pub fn write_str(&mut self, s: &str) {
        self.out.write_str(s)
    }

    /// Starts a new line, at the indentation of this context.
    pub fn newline(&mut self) {
        let mut len = 1 + TAB_INCR.len() * self.indent_level;
        let mut start = 0;
        while len > 0 {
            let n = len.min(NEW_LINE.len() - start);
            self.out.write_str(&NEW_LINE[start..start + n]);
            len -= n;
            start = 1;
        }
    }

    /// Writes `args` into the output; this makes `write!` work on contexts.
    pub fn write_fmt(&mut self, args: fmt::Arguments<'_>) {
        self.out.write_fmt(args)
    }

    /// Writes the output of `print` into `out`, in this context.
    pub fn write_into(
        &self,
        out: &mut fmt::Formatter<'_>,
        print: impl FnOnce(&mut FmtCtx<'_>),
    ) -> fmt::Result {
        let mut sticky = Sticky {
            out,
            result: Ok(()),
        };
        let mut c = FmtCtx {
            out: Output(Some(&mut sticky)),
            ..self.settings()
        };
        print(&mut c);
        sticky.result
    }

    /// The output of `print` in this context, as a string.
    pub fn render(&self, print: impl FnOnce(&mut FmtCtx<'_>)) -> String {
        let mut text = String::new();
        let mut c = FmtCtx {
            out: Output(Some(&mut text)),
            ..self.settings()
        };
        print(&mut c);
        text
    }

    pub fn write_local_id(&mut self, id: LocalId) {
        match &self.local_names {
            Some(local_names) => self.out.write_str(&local_names[id]),
            None => self.out.write_fmt(format_args!("_{id}")),
        }
    }

    pub fn current_variant_name(&mut self, variant_id: VariantId) {
        match self.current_type {
            Some(type_id) => self.enum_variant_name(type_id, variant_id),
            None => write!(self, "{variant_id}"),
        }
    }

    pub fn current_field_name(&mut self, variant_id: VariantId, field_id: FieldId) {
        match self.current_type {
            Some(type_id) => self.field_name(type_id, Some(variant_id), field_id),
            None => write!(self, "{field_id}"),
        }
    }

    pub fn write_bound_var<Id: TypeLevelVar>(
        &mut self,
        var: DeBruijnVar<Id>,
        var_prefix: &str,
        fmt_var: impl Fn(&Id::Param) -> Option<&str>,
    ) {
        let FmtCtx { generics, out, .. } = self;
        if generics.is_empty() {
            return write!(out, "{var_prefix}{var}");
        }
        match generics.get_var_with_outermost_free(var) {
            None => write!(out, "missing({var_prefix}{var})"),
            Some(v) => match fmt_var(v) {
                Some(name) => out.write_str(name),
                None => {
                    let (dbid, varid) = generics.as_bound_var_with_outermost_free(var);
                    let depth = generics.depth().index() - dbid.index();
                    if depth == 0 {
                        write!(out, "{var_prefix}{varid}")
                    } else {
                        write!(out, "{var_prefix}{varid}_{depth}")
                    }
                }
            },
        }
    }
}

impl<'a> FmtCtx<'a> {
    pub fn new() -> Self {
        FmtCtx::default()
    }

    pub fn get_item(&self, id: ItemId) -> Result<ItemRef<'_>, Option<&Name>> {
        let Some(translated) = &self.translated else {
            return Err(None);
        };
        translated
            .get_item(id)
            .ok_or_else(|| Some(translated.item_short_name(id)))
    }

    /// Print the whole definition.
    pub fn format_decl_id(&self, id: impl Into<ItemId>) -> String {
        let id = id.into();
        match self.get_item(id) {
            Ok(d) => d.to_string_with_ctx(self),
            Err(opt_name) => {
                let opt_name = opt_name
                    .map(|n| format!(" ({})", n.with_ctx(self)))
                    .unwrap_or_default();
                format!("Missing decl: {id:?}{opt_name}")
            }
        }
    }

    fn reborrow<'b>(&'b mut self) -> FmtCtx<'b> {
        FmtCtx {
            translated: self.translated,
            include_layouts: self.include_layouts,
            include_safety: self.include_safety,
            hide_storage_statements: self.hide_storage_statements,
            current_type: self.current_type,
            // Reborrow as `Cow::Borrowed` so a `Cow::Owned` binder is not deep-cloned.
            generics: self.generics.map_ref(|g| Cow::Borrowed(g.as_ref())),
            local_names: self.local_names.as_deref().map(Cow::Borrowed),
            indent_level: self.indent_level,
            out: self.out.reborrow(),
        }
    }

    /// The settings of this context, without its output.
    fn settings<'b>(&'b self) -> FmtCtx<'b> {
        FmtCtx {
            translated: self.translated,
            include_layouts: self.include_layouts,
            include_safety: self.include_safety,
            hide_storage_statements: self.hide_storage_statements,
            current_type: self.current_type,
            // Reborrow as `Cow::Borrowed` so a `Cow::Owned` binder is not deep-cloned.
            generics: self.generics.map_ref(|g| Cow::Borrowed(g.as_ref())),
            local_names: self.local_names.as_deref().map(Cow::Borrowed),
            indent_level: self.indent_level,
            out: Output(None),
        }
    }
}

/// Compute a unique name for each local.
pub fn compute_local_names(locals: &Locals) -> IndexVec<LocalId, String> {
    let mut local_names = locals.locals.map_ref(|local| {
        format!(
            "{}_{}",
            local.name.as_deref().unwrap_or_default(),
            local.index
        )
    });

    let mut name_counts = HashMap::<String, usize>::default();
    for local in &locals.locals {
        *name_counts
            .entry(local_names[local.index].clone())
            .or_default() += 1;
        if let Some(name) = &local.name {
            *name_counts.entry(name.clone()).or_default() += 1;
        }
    }

    for (id, local) in locals.locals.iter_enumerated() {
        if let Some(name) = &local.name
            && !name.is_empty()
            && name_counts[name] == 1
        {
            local_names[id] = name.clone();
        }
    }
    local_names
}
