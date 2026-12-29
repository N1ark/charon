//! Machinery to resolve a string path into a `DefId`. Based on `clippy_utils::def_path_res`.
use std::sync::Arc;

use crate::frontend as front;
use crate::frontend::{BaseState, SInto};
use anyhow::bail;
use charon_lib::name_matcher::NamePattern;
use itertools::Itertools;

use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE};
use rustc_middle::ty::{FloatTy, IntTy, Mutability, UintTy, fast_reject::SimplifiedType};
use rustc_span::symbol::Symbol;

fn primitive_type(name: &str) -> Option<SimplifiedType> {
    Some(match name {
        "bool" => SimplifiedType::Bool,
        "char" => SimplifiedType::Char,
        "str" => SimplifiedType::Str,
        "array" => SimplifiedType::Array,
        "slice" => SimplifiedType::Slice,
        // FIXME: rustdoc documents these two using just `pointer`.
        //
        // Maybe this is something we should do here too.
        "const_ptr" => SimplifiedType::Ptr(Mutability::Not),
        "mut_ptr" => SimplifiedType::Ptr(Mutability::Mut),
        "isize" => SimplifiedType::Int(IntTy::Isize),
        "i8" => SimplifiedType::Int(IntTy::I8),
        "i16" => SimplifiedType::Int(IntTy::I16),
        "i32" => SimplifiedType::Int(IntTy::I32),
        "i64" => SimplifiedType::Int(IntTy::I64),
        "i128" => SimplifiedType::Int(IntTy::I128),
        "usize" => SimplifiedType::Uint(UintTy::Usize),
        "u8" => SimplifiedType::Uint(UintTy::U8),
        "u16" => SimplifiedType::Uint(UintTy::U16),
        "u32" => SimplifiedType::Uint(UintTy::U32),
        "u64" => SimplifiedType::Uint(UintTy::U64),
        "u128" => SimplifiedType::Uint(UintTy::U128),
        "f16" => SimplifiedType::Float(FloatTy::F16),
        "f32" => SimplifiedType::Float(FloatTy::F32),
        "f64" => SimplifiedType::Float(FloatTy::F64),
        "f128" => SimplifiedType::Float(FloatTy::F128),
        _ => return None,
    })
}

/// Find the items corresponding to a given pattern. This mostly ignores generics.
///
/// Can return multiple resolutions when there are multiple versions of the same crate, e.g.
/// `memchr::memchr` could return the functions from both memchr 1.0 and memchr 2.0.
///
/// Also returns multiple results when there are multiple paths under the same name e.g. `std::vec`
/// would have both a [`front::DefKind::Mod`] and [`front::DefKind::Macro`].
///
/// This function is expensive and should be used sparingly.
///
/// If the path does not correspond to an existing item, return the first subpath that doesn't
/// correspond to an item.
pub fn def_path_def_ids<'a, 'tcx>(
    s: &impl BaseState<'tcx>,
    pat: &'a NamePattern,
    strict: bool,
) -> anyhow::Result<Vec<DefId>> {
    use charon_lib::name_matcher::{PatElem, PatTy};
    let tcx = s.base().tcx;
    let mut items: Vec<DefId> = vec![];
    for (i, elem) in pat.elems.iter().enumerate() {
        if i == 0 {
            match elem {
                PatElem::Ident { name: elem, .. } => {
                    let segment = Symbol::intern(elem);
                    items = tcx
                        .crates(())
                        .iter()
                        .copied()
                        .chain([LOCAL_CRATE])
                        // Also consider "crate" to be a valid name for the local crate.
                        .filter(move |&num| {
                            tcx.crate_name(num) == segment
                                || (num == LOCAL_CRATE && elem == "crate")
                        })
                        .map(CrateNum::as_def_id)
                        .collect_vec();
                    if let Some(ty) = primitive_type(elem) {
                        items.extend(tcx.incoherent_impls(ty));
                    }
                }
                PatElem::Glob => {
                    items = tcx
                        .crates(())
                        .iter()
                        .copied()
                        .chain([LOCAL_CRATE])
                        .map(CrateNum::as_def_id)
                        .collect_vec();
                }
                PatElem::Impl(impl_pat) => match impl_pat.elems.as_slice() {
                    [
                        ..,
                        PatElem::Ident {
                            generics,
                            is_trait: true,
                            ..
                        },
                    ] => match generics.as_slice() {
                        [] => bail!("malformed trait impl pattern"),
                        [self_pat] => {
                            let self_tys = match self_pat {
                                PatTy::Pat(pat) => match pat.elems.as_slice() {
                                    // All the impls.
                                    [PatElem::Glob] => None,
                                    [PatElem::Ident { name, .. }]
                                        if let Some(ty) = primitive_type(name) =>
                                    {
                                        Some(vec![ty])
                                    }
                                    _ => Some(
                                        def_path_def_ids(s, pat, strict)?
                                            .into_iter()
                                            .map(SimplifiedType::Adt)
                                            .collect_vec(),
                                    ),
                                },
                                PatTy::Tuple(tys) => Some(vec![SimplifiedType::Tuple(tys.len())]),
                                PatTy::Ref(..) => bail!(
                                    "`--start-from` does not support implementations on references"
                                ),
                            };
                            for trait_def_id in def_path_def_ids(s, impl_pat, strict)? {
                                match &self_tys {
                                    None => items.extend(tcx.all_impls(trait_def_id)),
                                    Some(self_tys) => {
                                        let impls =
                                            tcx.trait_impls_of(trait_def_id).non_blanket_impls();
                                        for ty in self_tys {
                                            items.extend(impls.get(ty).into_iter().flatten());
                                        }
                                    }
                                }
                            }
                        }
                        [_, _, ..] => bail!("`--start-from` does not support trait generics"),
                    },
                    [
                        ..,
                        PatElem::Ident {
                            is_trait: false, ..
                        },
                    ] => {
                        items = def_path_def_ids(s, impl_pat, strict)?
                            .into_iter()
                            .flat_map(|def_id| match tcx.def_kind(def_id) {
                                DefKind::Trait => tcx.all_impls(def_id).collect_vec(),
                                DefKind::Impl { .. } => vec![def_id],
                                _ => tcx.inherent_impls(def_id).to_vec(),
                            })
                            .collect();
                    }
                    _ => bail!("`--start-from` does not support this impl pattern"),
                },
            }
        } else {
            let nameable_children = items.iter().copied().flat_map(|def_id| {
                let frontend_def: Arc<front::FullDef<'tcx>> = def_id.sinto(s).full_def(s);
                frontend_def.nameable_children(s)
            });
            match elem {
                PatElem::Ident { name: elem, .. } => {
                    items = nameable_children
                        .filter(|(child_name, _)| child_name.as_str() == elem)
                        .filter_map(|(_, def_id)| def_id.as_real_def_id())
                        .collect();
                }
                PatElem::Glob => {
                    items = nameable_children
                        .filter_map(|(_, def_id)| def_id.as_real_def_id())
                        .collect();
                }
                PatElem::Impl(_) => bail!(
                    "`--start-from` only supports impl patterns if they're the first element of the path"
                ),
            }
        }
        if strict && items.is_empty() {
            let prefix = NamePattern {
                elems: pat.elems[..=i].to_vec(),
            };
            if i == 0 {
                bail!(
                    "path `{prefix}` does not correspond to any item; did you mean `crate::{prefix}`?"
                )
            } else {
                bail!("path `{prefix}` does not correspond to any item")
            }
        }
    }
    Ok(items)
}
