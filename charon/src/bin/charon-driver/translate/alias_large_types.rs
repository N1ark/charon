//! `--alias-large-types`: inside trait proofs, replace large types and proofs with references to
//! synthetic type aliases and trait impls.
//!
//! Some types are much larger than their source code suggests, because they carry trait proofs
//! that mention their own type arguments. For example, with `--precise-drops`, `W<X>` carries a
//! proof of `X: Destruct`, which mentions `X` again. As a result, the size of `W<W<..W<T>..>>`
//! is exponential in its nesting depth. Hash-consing keeps such a type small in memory, but any
//! code that traverses it as a tree pays for its full size.
//!
//! With `--alias-large-types`, when we translate a large type inside a trait proof, we create a
//! type alias that stands for it and use the alias instead. Likewise, we replace a large proof
//! that uses an impl with a proof that uses a synthetic impl, whose items are those of the
//! original impl instantiated with the arguments of the proof. The parameters of these items are
//! the variables that the aliased value takes from its environment. We translate inner values
//! first, so the bodies of the aliases refer to the aliases of their inner values and stay small
//! too.
//!
//! The repetition happens inside trait proofs, so that's the only place we introduce aliases: the
//! types of values stay as they are, since consumers inspect them structurally.
use super::translate_ctx::*;
use super::translate_generics::BindingLevel;
use crate::frontend::{self as front, UnderOwnerState};
use charon_lib::ast::*;
use itertools::Itertools;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use rustc_middle::ty;

impl<'tcx> ItemTransCtx<'tcx, '_> {
    /// Whether `--alias-large-types` should replace a value with this info by an alias.
    fn should_alias(&self, info: TypeInfo) -> bool {
        let Some(max_size) = self.options.alias_large_types else {
            return false;
        };
        info.size > max_size
            // An alias would hide the unnormalized parts of a value (like `<T as Trait>::Type`)
            // from normalization, so we only alias normalized values.
            && info.is_normalized()
            // In bodies, `translate_ty` replaces erased regions with fresh ones every time it
            // returns a type. It can't do that inside the body of an alias, which is shared.
            && !(self.lifetime_freshener.is_some() && info.has_erased_or_body_regions())
            // Leave alone the values that contain errors or that mention things an alias can't
            // take as parameters.
            && !info.mentions_unknown_trait_ref()
            && !info.mentions_self_clause()
            && !info.uses_size_metadata()
            && !info.flags.contains(TypeFlags::MENTIONS_FREE_VAR)
    }

    /// Abstract `value` over the variables it takes from its environment. Returns a binder whose
    /// parameters are these variables (including the trait clauses whose proofs `value` uses),
    /// and the arguments that turn the binder back into `value`. Returns `None` if `value`
    /// mentions a variable we can't make into a parameter.
    fn abstract_over_env<T: TyVisitable + Clone>(
        &self,
        value: &T,
    ) -> Option<(Binder<T>, GenericArgs)> {
        let mut abstractor = EnvAbstractor {
            binding_levels: &self.binding_levels,
            params: GenericParams::empty(),
            args: GenericArgs::empty(),
            regions: Default::default(),
            types: Default::default(),
            clauses: Default::default(),
            clauses_to_rename: Default::default(),
            failed: false,
        };
        let mut value = value.clone();
        value.visit_vars(&mut abstractor);
        // The predicates of the clauses we abstracted over refer to the environment, and may
        // mention more variables.
        while let Some((dbid, id, new_id)) = abstractor.clauses_to_rename.pop() {
            let mut trait_ = self.binding_levels[dbid].params.trait_clauses[id]
                .trait_
                .clone()
                .move_under_binders(dbid);
            trait_.visit_vars(&mut abstractor);
            abstractor.params.trait_clauses[new_id].trait_ = trait_;
        }
        if abstractor.failed {
            return None;
        }
        let binder = Binder::new(BinderKind::Other, abstractor.params, value);
        Some((binder, abstractor.args))
    }

    /// The name of a new alias for `base`. `index` makes it unique.
    fn alias_name(&self, base: ItemId, index: usize) -> Name {
        let mut name = self.translated.item_name(base).clone();
        match name.last() {
            // We extend the last component rather than adding a child, so that the name patterns
            // meant for `base` (like `alloc::vec::Vec`) don't match the alias.
            Some(PathElem::Ident(base_name, disambiguator)) => {
                let elem = PathElem::Ident(
                    format!("{base_name}{{alias#{index}}}").as_str().into(),
                    *disambiguator,
                );
                name.pop();
                name.push(elem);
            }
            // Other names, like those of impls, don't end with an identifier we could extend.
            _ => name.push(PathElem::Ident(
                format!("{{alias#{index}}}").as_str().into(),
                Disambiguator::ZERO,
            )),
        }
        name
    }

    /// If `ty` is large, return a reference to a type alias that stands for it. Otherwise return
    /// `ty` unchanged.
    pub(crate) fn alias_large_ty(
        &mut self,
        span: Span,
        frontend_ty: &front::Ty<'tcx>,
        ty: Ty,
    ) -> Ty {
        // We compute the metadata of the alias from the frontend item, so we only alias types
        // that have one.
        let (front::TyKind::Adt(front::AdtTy { item })
        | front::TyKind::Tuple(front::TupleTy { item })
        | front::TyKind::Closure(front::ClosureTy { item })) = frontend_ty.kind()
        else {
            return ty;
        };
        let TyKind::Adt(head) = ty.kind() else {
            return ty;
        };
        if !self.should_alias(ty.type_info()) {
            return ty;
        }
        let Some((binder, args)) = self.abstract_over_env(&ty) else {
            return ty;
        };
        if let Some(&id) = self.type_aliases.get(&binder) {
            return TyKind::Adt(TypeDeclRef {
                id,
                generics: Box::new(args),
                builtin: None,
            })
            .into_ty();
        }

        // Compute the metadata the way we do for type declarations. The pointer metadata and the
        // layout may mention variables from the environment too, so we abstract them along with
        // the type.
        let Ok(ptr_metadata) = self.translate_ptr_metadata(span, item) else {
            return ty;
        };
        let layout = self.translate_layout(span, item, None);
        let marker_traits = (!item.mentions_non_lt_param).then(|| {
            let tcx = self.t_ctx.tcx;
            let frontend_state = &self.frontend_state;
            let rustc_ty = item
                .def_id
                .type_of(frontend_state)
                .instantiate(tcx, item.rustc_args(frontend_state));
            let rustc_ty = front::normalize(tcx, frontend_state.typing_env(), rustc_ty);
            // Regions don't affect marker traits. We erase them because `rustc_ty` may mention
            // regions bound outside of it, which `implemented_marker_traits` can't handle.
            let rustc_ty = ty::fold_regions(tcx, rustc_ty, |_, _| tcx.lifetimes.re_erased);
            self.implemented_marker_traits(rustc_ty)
        });
        let Some((binder, args)) = self.abstract_over_env(&(ty.clone(), ptr_metadata, layout))
        else {
            return ty;
        };
        let (body, ptr_metadata, layout) = binder.skip_binder;
        let layout = layout
            .into_iter()
            .map(|l| (self.get_target_triple(), l))
            .collect();

        let name = self.alias_name(head.id.into(), self.type_aliases.len());
        let id = self.t_ctx.translated.type_decls.push_with(|id| TypeDecl {
            def_id: id,
            item_meta: ItemMeta::dummy_public(span, name, true, ItemOpacity::Transparent),
            generics: binder.params.clone(),
            src: TypeSource::Normal,
            kind: TypeDeclKind::Alias(body.clone()),
            layout,
            monomorphic_layouts: Default::default(),
            ptr_metadata,
            marker_traits,
        });
        // The metadata may have added parameters, so we can't reuse the binder from the lookup.
        let key = Binder::new(BinderKind::Other, binder.params, body);
        self.t_ctx.type_aliases.insert(key, id);
        TyKind::Adt(TypeDeclRef {
            id,
            generics: Box::new(args),
            builtin: None,
        })
        .into_ty()
    }

    /// If `tref` is a large proof that uses an impl, return a proof that uses a synthetic impl
    /// standing for it instead. Otherwise return `tref` unchanged.
    pub(crate) fn alias_large_proof(&mut self, tref: PolyTraitRef) -> PolyTraitRef {
        // We don't alias higher-ranked proofs.
        if !tref.0.is_empty() {
            return tref;
        }
        let trait_ref = tref.clone().no_bound_vars();
        let TraitRefKind::TraitImpl(impl_ref) = &trait_ref.kind else {
            return tref;
        };
        if !self.should_alias(trait_ref.type_info()) {
            return tref;
        }
        let Some((key, args)) = self.abstract_over_env(&trait_ref) else {
            return tref;
        };
        let id = if let Some(&id) = self.impl_aliases.get(&key) {
            id
        } else {
            // The impl we alias may not be translated yet, so we only reserve an id for now and
            // fill the impl in at the end of translation, in `fill_impl_aliases`.
            let name = self.alias_name(impl_ref.id.into(), self.impl_aliases.len());
            let id = self
                .t_ctx
                .translated
                .trait_impls
                .push_not_translated(name, NotTranslatedReason::NotUsed);
            self.t_ctx.impl_aliases.insert(key, id);
            id
        };
        let alias_ref = TraitImplRef {
            id,
            generics: Box::new(args),
        };
        PolyTraitRef::empty(TraitRef::new(
            TraitRefKind::TraitImpl(alias_ref),
            trait_ref.trait_decl_ref.clone(),
        ))
    }
}

impl<'tcx> TranslateCtx<'tcx> {
    /// Fill in the trait impls that `--alias-large-types` created: each one implements the same
    /// items as the impl it stands for, instantiated with the arguments of the proof.
    pub(crate) fn fill_impl_aliases(&mut self) {
        for (binder, id) in std::mem::take(&mut self.impl_aliases) {
            let TraitRefKind::TraitImpl(target_ref) = &binder.skip_binder.kind else {
                unreachable!()
            };
            let target = match self.translated.trait_impls.get_slot(target_ref.id) {
                Ok(target) => target,
                Err(not_translated) => {
                    let reason = not_translated.reason.clone();
                    self.translated
                        .trait_impls
                        .set_not_translated_reason(id, reason);
                    continue;
                }
            };
            let TraitImpl {
                def_id: _,
                item_meta,
                src,
                impl_trait: _,
                is_negative,
                is_unsafe,
                generics: _,
                specializes: _,
                implied_trait_refs,
                consts,
                types,
                methods,
                vtable,
            } = target;
            let args = &target_ref.generics;
            let name = self.translated.item_name(id).clone();
            let alias = TraitImpl {
                def_id: id,
                item_meta: ItemMeta::dummy_public(
                    item_meta.span,
                    name,
                    true,
                    ItemOpacity::Transparent,
                ),
                src: src.clone(),
                impl_trait: binder.skip_binder.trait_decl_ref.clone(),
                is_negative: *is_negative,
                is_unsafe: *is_unsafe,
                generics: binder.params,
                // The alias never gets chosen as the most specialized impl for some type.
                specializes: None,
                implied_trait_refs: implied_trait_refs.clone().substitute(args),
                consts: consts.clone().substitute(args),
                types: types.clone().substitute(args),
                methods: methods.clone().substitute(args),
                vtable: vtable.clone().substitute(args),
            };
            self.translated.trait_impls.set_slot(id, alias);
        }
    }

    /// We give the region parameters of the aliases created by `--alias-large-types` the
    /// mutability of the variables they come from, which may be wrong for the aliases. Now that
    /// all type declarations are translated, we compute the right mutability from the alias
    /// bodies.
    pub(crate) fn compute_alias_region_mutability(&mut self) {
        /// Collects the regions bound by the outermost binder that are used mutably.
        #[derive(derive_generic_visitor::Visitor)]
        struct MutableRegions<'a> {
            krate: &'a TranslatedCrate,
            binder_depth: DeBruijnId,
            mutable: HashSet<RegionId>,
        }
        impl VisitorWithBinderDepth for MutableRegions<'_> {
            fn binder_depth_mut(&mut self) -> &mut DeBruijnId {
                &mut self.binder_depth
            }
        }
        impl VisitAst for MutableRegions<'_> {
            fn visit<T: AstVisitable>(&mut self, x: &T) -> std::ops::ControlFlow<Self::Break> {
                VisitWithBinderDepth::new(self).visit(x)
            }
            fn enter_ty_kind(&mut self, kind: &TyKind) {
                let depth = self.binder_depth;
                let mut mark_mutable = |region: &Region| {
                    if let Region::Var(DeBruijnVar::Bound(dbid, id)) = region
                        && *dbid == depth
                    {
                        self.mutable.insert(*id);
                    }
                };
                match kind {
                    TyKind::Ref(region, _, RefKind::Mut) => mark_mutable(region),
                    TyKind::Adt(tref) => {
                        if let Some(decl) = self.krate.type_decls.get(tref.id) {
                            let params = &decl.generics.regions;
                            for (param, region) in params.iter().zip(&tref.generics.regions) {
                                if param.mutability.is_mutable() {
                                    mark_mutable(region);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // An alias body only mentions aliases created before it, so by going in creation order
        // we always know the mutability of the aliases we find.
        for id in self.type_aliases.values().copied().sorted() {
            let TypeDeclKind::Alias(body) = &self.translated.type_decls[id].kind else {
                unreachable!()
            };
            let mut visitor = MutableRegions {
                krate: &self.translated,
                binder_depth: DeBruijnId::zero(),
                mutable: Default::default(),
            };
            let _ = visitor.visit(body);
            let mutable = visitor.mutable;
            for param in &mut self.translated.type_decls[id].generics.regions {
                param.mutability = if mutable.contains(&param.index) {
                    LifetimeMutability::Mutable
                } else {
                    LifetimeMutability::Shared
                };
            }
        }
    }
}

/// Turns the variables that a value takes from its environment into the parameters of a new
/// binder. See `abstract_over_env`.
struct EnvAbstractor<'a, 'tcx> {
    binding_levels: &'a BindingStack<BindingLevel<'tcx>>,
    params: GenericParams,
    /// The variables we replaced, as arguments for `params`.
    args: GenericArgs,
    regions: HashMap<RegionDbVar, RegionId>,
    types: HashMap<TypeDbVar, TypeVarId>,
    clauses: HashMap<ClauseDbVar, TraitClauseId>,
    /// The clauses whose predicates we still need to express in terms of `params`: where they
    /// are bound in the environment, and their new id.
    clauses_to_rename: Vec<(DeBruijnId, TraitClauseId, TraitClauseId)>,
    /// Whether we found a variable we can't make into a parameter.
    failed: bool,
}

impl EnvAbstractor<'_, '_> {
    /// The parameter of the environment that `var` refers to.
    fn env_param<Id: TypeLevelVar>(&self, var: DeBruijnVar<Id>) -> Option<&Id::Param> {
        let DeBruijnVar::Bound(dbid, id) = var else {
            return None;
        };
        Id::get_param_vec(&self.binding_levels.get(dbid)?.params).get(id)
    }
}

impl VarsVisitor for EnvAbstractor<'_, '_> {
    fn visit_region_var(&mut self, var: RegionDbVar) -> Option<Region> {
        let new_id = if let Some(&new_id) = self.regions.get(&var) {
            new_id
        } else {
            let Some(param) = self.env_param(var).cloned() else {
                self.failed = true;
                return None;
            };
            let new_id = self
                .params
                .regions
                .push_with(|index| RegionParam { index, ..param });
            self.args.regions.push(Region::Var(var));
            self.regions.insert(var, new_id);
            new_id
        };
        Some(Region::Var(DeBruijnVar::bound(DeBruijnId::zero(), new_id)))
    }

    fn visit_type_var(&mut self, var: TypeDbVar) -> Option<Ty> {
        let new_id = if let Some(&new_id) = self.types.get(&var) {
            new_id
        } else {
            let Some(param) = self.env_param(var).cloned() else {
                self.failed = true;
                return None;
            };
            let new_id = self
                .params
                .types
                .push_with(|index| TypeParam { index, ..param });
            self.args.types.push(var.into());
            self.types.insert(var, new_id);
            new_id
        };
        Some(DeBruijnVar::bound(DeBruijnId::zero(), new_id).into())
    }

    fn visit_const_generic_var(&mut self, _var: ConstGenericDbVar) -> Option<ConstantExprKind> {
        // We don't abstract over const generics.
        self.failed = true;
        None
    }

    fn visit_clause_var(&mut self, var: ClauseDbVar) -> Option<ClauseReplacement> {
        let new_id = if let Some(&new_id) = self.clauses.get(&var) {
            new_id
        } else {
            // This fails for the clauses of a binder whose clauses we are still translating.
            let (DeBruijnVar::Bound(dbid, id), Some(clause)) = (var, self.env_param(var)) else {
                self.failed = true;
                return None;
            };
            let tref = clause.identity_tref_at_depth(dbid);
            let clause = clause.clone();
            let new_id = self.params.trait_clauses.push_with(|clause_id| TraitParam {
                clause_id,
                ..clause
            });
            self.args.trait_refs.push(tref);
            self.clauses.insert(var, new_id);
            self.clauses_to_rename.push((dbid, id, new_id));
            new_id
        };
        Some(DeBruijnVar::bound(DeBruijnId::zero(), new_id).into())
    }
}
