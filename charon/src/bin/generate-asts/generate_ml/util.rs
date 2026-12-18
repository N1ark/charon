use charon_lib::ast::*;
use convert_case::{Case, Casing};
use itertools::Itertools;
use std::collections::{HashMap, HashSet};

use super::GenerateCtx;
use crate::ir;

/// The names a generated identifier can't have: the OCaml keywords, and some type names.
#[rustfmt::skip]
pub const OCAML_KEYWORDS: &[&str] = &[
    "and", "as", "asr", "assert", "begin", "bool", "char", "class", "constraint", "do", "done",
    "downto", "else", "end", "exception", "external", "false", "float", "for", "fun", "function",
    "functor", "if", "in", "include", "inherit", "initializer", "land", "lazy", "let", "lor",
    "lsl", "lsr", "lxor", "match", "method", "mod", "module", "mutable", "new", "nonrec", "object",
    "of", "open", "or", "private", "rec", "sig", "struct", "then", "to", "true", "try", "type",
    "val", "virtual", "when", "while", "with",
];

pub fn make_ocaml_ident(name: &str) -> String {
    let leading_underscores = name.len() - name.trim_start_matches('_').len();
    let mut name = "_".repeat(leading_underscores) + &name.to_case(Case::Snake);
    if OCAML_KEYWORDS.contains(&name.as_str()) {
        name += "_";
    }
    name
}

impl<'a> GenerateCtx<'a> {
    pub fn id_from_name(&self, name: &str) -> TypeDeclId {
        self.name_to_type
            .get(name)
            .unwrap_or_else(|| panic!("Name not found: `{name}`"))
            .def_id
    }

    /// List the (recursive) children of these types.
    pub fn children_of_many(&self, names: &[&str]) -> HashSet<TypeDeclId> {
        self.children_of_inner(
            names.iter().map(|name| self.id_from_name(name)).collect(),
            |_| true,
        )
    }

    pub fn children_of_inner(
        &self,
        ty: Vec<TypeDeclId>,
        explore: impl Fn(TypeDeclId) -> bool,
    ) -> HashSet<TypeDeclId> {
        let mut children = HashSet::new();
        let mut stack = ty.to_vec();
        while let Some(id) = stack.pop() {
            if !children.contains(&id) && explore(id) && self.ir.decls.contains_key(&id) {
                children.insert(id);
                if let Some(contained) = self.type_tree.get(&id) {
                    stack.extend(contained);
                }
            }
        }
        children
    }

    /// Returns the OCaml identifier corresponding to this type,
    /// and the generated module name + short module name associated to it if
    /// they exist.
    pub fn type_to_ocaml_ident_raw(&self, td: &TypeDecl) -> (String, Option<(String, String)>) {
        let name = td
            .item_meta
            .attr_info
            .rename
            .as_deref()
            .unwrap_or(td.item_meta.name.short_str().unwrap());
        let module = self.ambiguous_types.get(&td.def_id);
        (make_ocaml_ident(name), module.cloned())
    }

    pub fn type_to_ocaml_ident(&self, td: &TypeDecl) -> String {
        let (name, module) = self.type_to_ocaml_ident_raw(td);
        match module {
            Some((module, _)) if self.current_module.as_ref().is_none_or(|m| m != &module) => {
                format!("{module}.{name}")
            }
            _ => name,
        }
    }

    /// Converts a type to the appropriate ocaml name. In case of generics, this provides appropriate
    /// parameters.
    pub fn type_to_ocaml_name(&self, ty: &ir::Ty) -> String {
        // The name of a type argument.
        let arg = |ty: &ir::Ty| {
            let name = self.type_to_ocaml_name(ty);
            if name.chars().all(|c| c.is_alphanumeric() || c == '_') {
                name
            } else {
                format!("({name})")
            }
        };
        let app = |base: &str, args: &[&ir::Ty]| match args {
            [] => base.to_string(),
            [ty] => format!("{} {base}", arg(ty)),
            args => format!("({}) {base}", args.iter().map(|ty| arg(ty)).join(",")),
        };
        match ty {
            ir::Ty::Scalar(ScalarTy::Bool) => "bool".to_string(),
            ir::Ty::Scalar(ScalarTy::Char) => "char_value".to_string(),
            // Even though OCaml ints are only 63 bits, only scalars with their 128 bits should be
            // able to become too large.
            ir::Ty::Scalar(ScalarTy::Integer(
                IntegerTy::Signed(IntTy::I128) | IntegerTy::Unsigned(UIntTy::U128),
            )) => "big_int".to_string(),
            ir::Ty::Scalar(ScalarTy::Integer(_)) => "int".to_string(),
            ir::Ty::Scalar(ScalarTy::Float(_)) => "float".to_string(),
            ir::Ty::String => "string".to_string(),
            ir::Ty::Var(i) => format!("'a{i}"),
            ir::Ty::Tuple(tys) if tys.is_empty() => "unit".to_string(),
            ir::Ty::Tuple(tys) => tys.iter().map(arg).join("*"),
            ir::Ty::List(ty) => app("list", &[ty]),
            ir::Ty::IndexMap(index, ty) => {
                app(&format!("{}_map", self.type_to_ocaml_name(index)), &[ty])
            }
            ir::Ty::Pairs(key, value) => format!("({} * {}) list", arg(key), arg(value)),
            ir::Ty::Result(ok, err) => app("result", &[ok, err]),
            ir::Ty::Fun(args, output) => {
                let args = args
                    .iter()
                    .map(|ty| self.type_to_ocaml_name(ty))
                    .join(" -> ");
                format!("({args} -> {})", self.type_to_ocaml_name(output))
            }
            ir::Ty::Adt(id, args) => {
                let base = if let Some(tdecl) = self.crate_data.type_decls.get(*id) {
                    self.type_to_ocaml_ident(tdecl)
                } else {
                    let name = self.crate_data.item_name(*id);
                    eprintln!(
                        "Warning: type {} missing from llbc",
                        name.debug_repr(self.crate_data)
                    );
                    name.short_str().unwrap().to_lowercase()
                };
                app(&base, &args.iter().collect_vec())
            }
        }
    }

    pub fn names_to_type_id_map(&self, data: &[(&str, &str)]) -> HashMap<TypeDeclId, String> {
        data.iter()
            .map(|(name, def)| (self.id_from_name(name), def.to_string()))
            .collect()
    }

    pub fn names_to_type_id_set(&self, data: &[&str]) -> HashSet<TypeDeclId> {
        data.iter().map(|name| self.id_from_name(name)).collect()
    }
}
