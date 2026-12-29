use crate::frontend::prelude::*;
use crate::translate::resolve_path::def_path_def_ids;
use charon_lib::name_matcher::NamePattern;

use itertools::Itertools;
use {
    rustc_attr_ir::LangItem,
    rustc_middle::ty::{
        self, ExistentialPredicateStableCmpExt, TypeFoldable, TypeSuperFoldable,
        TypeSuperVisitable, TypeVisitable, TypeVisitableExt, Upcast,
    },
    rustc_span::{DUMMY_SP, Symbol},
};

/// We create some extra `DefId`s to represent things that rustc doesn't have a `DefId` for. This
/// makes the pipeline much easier to have "real" def_ids for them, as we can then solve traits
/// for them etc, and works well with monomorphization.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum SyntheticItem {
    /// Fake ADT representing the `[T; N]` type.
    Array,
    /// Fake ADT representing the `[T]` type.
    Slice,
    /// Fake ADT representing the length-n tuple `(A, B, ...)`.
    Tuple(usize),
    /// Fake ADT representing `str`, which wraps a `[u8]`.
    Str,
    /// Fake item representing a particular shape of function pointer types.
    /// E.g. `for<'a> fn(&'a u32) -> Adt<'a, u32>` is considered to be an instantiation of the fake
    /// item `for<'a> fn(&'a A) -> Adt<'a, B>` with `A=B=u32`. Note how the item can therefore
    /// have trait clauses if some Adt does.
    /// Every free region, type and constant in the shape is a distinct generic parameter.
    FnPtr(FnPtrShape),
    /// Fake item representing a particular shape of `dyn Trait` types, in the same way as `FnPtr`.
    /// E.g. `dyn Iterator<Item = u32> + Send + 'a` is considered to be an instantiation of the fake
    /// item `dyn Iterator<Item = A> + Send + 'a` with `A=u32`.
    Dyn(DynShape),
}

#[derive(Copy, Clone)]
pub struct SyntheticItemData<'tcx> {
    generics: &'tcx ty::Generics,
    clauses: &'tcx [ty::Clause<'tcx>],
    param_env: ty::ParamEnv<'tcx>,
    /// Dummy DefId used for `liberate_bound_regions`.
    late_bound_scope: Option<RDefId>,
}

/// This is a pretty criminal hack: I want to generate `ty::Generics` for my fake items. This
/// requires `DefId`s for the generic parameters. rustc has an affordance for creating new `DefId`s
/// (`tcx.create_def()`) but I could not figure out a way to use it that didn't end up ICEing
/// during metadata encoding. So instead I'm reusing the `DefId`s of generic parameters from `core`
/// functions.
#[derive(Copy, Clone)]
struct GenericParamDefIds {
    lt: RDefId,
    ty: RDefId,
    ct: RDefId,
}

impl GenericParamDefIds {
    fn construct<'tcx>(s: &impl BaseState<'tcx>) -> Self {
        let tcx = s.base().tcx;
        let pat = NamePattern::parse("core::array::repeat").unwrap();
        let repeat = def_path_def_ids(s, &pat, true)
            .unwrap_or_else(|err| panic!("could not resolve `core::array::repeat`: {err}"))
            .into_iter()
            .exactly_one()
            .unwrap();
        let generics = tcx.generics_of(repeat);
        let ty = generics
            .own_params
            .iter()
            .find(|param| matches!(param.kind, ty::GenericParamDefKind::Type { .. }))
            .unwrap_or_else(|| panic!("`core::array::repeat` has no type parameter"))
            .def_id;
        let ct = generics
            .own_params
            .iter()
            .find(|param| matches!(param.kind, ty::GenericParamDefKind::Const { .. }))
            .unwrap_or_else(|| panic!("`core::array::repeat` has no const parameter"))
            .def_id;
        let panic_info = tcx.require_lang_item(LangItem::PanicInfo, DUMMY_SP);
        let lt = tcx
            .generics_of(panic_info)
            .own_params
            .iter()
            .find(|param| matches!(param.kind, ty::GenericParamDefKind::Lifetime))
            .unwrap_or_else(|| panic!("`PanicInfo` has no lifetime parameter"))
            .def_id;
        GenericParamDefIds { lt, ty, ct }
    }
}

fn lifetime_param_name(index: usize) -> String {
    if index < 26 {
        format!("'{}", (b'a' + index as u8) as char)
    } else {
        format!("'r{index}")
    }
}

/// We don't use `'a` etc. for `dyn` shapes, as the methods of their impls likely have such
/// lifetimes too.
fn dyn_lifetime_param_name(index: usize) -> String {
    format!("'dyn{index}")
}

fn type_param_name(index: usize) -> String {
    if index < 26 {
        format!("{}", (b'A' + index as u8) as char)
    } else {
        format!("T{index}")
    }
}

impl SyntheticItem {
    pub fn name(&self) -> String {
        match self {
            SyntheticItem::Array => "<array>".to_string(),
            SyntheticItem::Slice => "<slice>".to_string(),
            SyntheticItem::Tuple(n) => format!("<tuple_{n}>"),
            SyntheticItem::Str => "<str>".to_string(),
            SyntheticItem::FnPtr(_) => "<fn_ptr>".to_string(),
            SyntheticItem::Dyn(_) => "<dyn>".to_string(),
        }
    }

    pub fn can_have_generics<'tcx>(&self, s: &impl BaseState<'tcx>) -> bool {
        !self.generics_of(s).own_params.is_empty()
    }

    pub fn generics_of<'tcx>(&self, s: &impl BaseState<'tcx>) -> &'tcx ty::Generics {
        self.data(s).generics
    }

    pub fn identity_args<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::GenericArgs<'tcx> {
        let tcx = s.base().tcx;
        tcx.mk_args_from_iter(
            self.generics_of(s)
                .own_params
                .iter()
                .map(|param| tcx.mk_param_from_def(param)),
        )
    }

    pub fn param_env<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::ParamEnv<'tcx> {
        self.data(s).param_env
    }

    pub fn late_bound_scope<'tcx>(&self, s: &impl BaseState<'tcx>) -> RDefId {
        self.data(s).late_bound_scope.unwrap()
    }

    /// Return the type of this constant parameter. `tcx.type_of` can't work here because we're
    /// reusing a dummy `DefId` for the generic parameter.
    pub fn const_param_ty<'tcx>(
        self,
        s: &impl BaseState<'tcx>,
        index: u32,
    ) -> Option<ty::Ty<'tcx>> {
        if let SyntheticItem::FnPtr(_) | SyntheticItem::Dyn(_) = self {
            self.data(s).clauses.iter().find_map(|clause| {
                if let ty::ClauseKind::ConstArgHasType(ct, ty) = clause.kind().skip_binder()
                    && let ty::ConstKind::Param(p) = ct.kind()
                    && p.index == index
                {
                    Some(ty)
                } else {
                    None
                }
            })
        } else {
            None
        }
    }

    pub fn predicates_defined_on<'tcx>(
        &self,
        s: &impl BaseState<'tcx>,
        def_id: DefId,
        direction: PredicateDirection,
    ) -> ItemPredicates<'tcx, DefId> {
        ItemPredicates::new(
            def_id,
            direction,
            self.data(s)
                .clauses
                .iter()
                .copied()
                .map(|clause| (clause, DUMMY_SP)),
        )
    }

    pub fn type_of<'tcx>(&self, s: &impl BaseState<'tcx>) -> ty::EarlyBinder<'tcx, ty::Ty<'tcx>> {
        let tcx = s.base().tcx;
        let args = self.identity_args(s);
        let type_of = match self {
            SyntheticItem::Array => {
                let item_ty = args[0].as_type().unwrap();
                let len = args[1].as_const().unwrap();
                ty::Ty::new_array_with_const_len(tcx, item_ty, len)
            }
            SyntheticItem::Slice => {
                let item_ty = args[0].as_type().unwrap();
                ty::Ty::new_slice(tcx, item_ty)
            }
            SyntheticItem::Tuple(_) => {
                let tys = args.iter().map(|arg| arg.as_type().unwrap());
                let tys = tcx.arena.alloc_from_iter(tys);
                ty::Ty::new_tup(tcx, tys)
            }
            SyntheticItem::Str => tcx.types.str_,
            SyntheticItem::FnPtr(shape) => shape.ty(s),
            SyntheticItem::Dyn(shape) => shape.ty(s),
        };
        ty::EarlyBinder::bind(tcx, type_of)
    }

    fn data<'tcx>(&self, s: &impl BaseState<'tcx>) -> SyntheticItemData<'tcx> {
        if let Some(data) = s.with_global_cache(|c| c.synthetic_item_data.get(self).copied()) {
            return data;
        }
        let borrowed_param_def_ids = GenericParamDefIds::construct(s);
        s.with_global_cache(|c| c.synthetic_data(s, *self, borrowed_param_def_ids))
    }
}

impl<'tcx> GlobalCache<'tcx> {
    fn synthetic_data(
        &mut self,
        s: &impl BaseState<'tcx>,
        item: SyntheticItem,
        borrowed_param_def_ids: GenericParamDefIds,
    ) -> SyntheticItemData<'tcx> {
        if let Some(data) = self.synthetic_item_data.get(&item) {
            return *data;
        }
        let tcx = s.base().tcx;
        let mut generics = ty::Generics {
            parent: None,
            parent_count: 0,
            own_params: Default::default(),
            param_def_id_to_index: Default::default(),
            has_self: false,
            has_arg_pos_consts: false,
            has_late_bound_regions: None,
        };
        // The synthetic item itself is frontend-only. We still need rustc defs for its generic
        // parameters because rustc generic params carry a `DefId`, and const params need a
        // `type_of` entry. We do a little compiler crime to get such `DefId`s, see
        // `GenericParamDefIds`.
        let mut mk_param = |name: &str, kind: ty::GenericParamDefKind| {
            let name = Symbol::intern(name);
            let param_def_id = match kind {
                ty::GenericParamDefKind::Type { .. } => borrowed_param_def_ids.ty,
                ty::GenericParamDefKind::Const { .. } => borrowed_param_def_ids.ct,
                ty::GenericParamDefKind::Lifetime => borrowed_param_def_ids.lt,
            };
            let index = generics.own_params.len() as u32;
            let param_def = ty::GenericParamDef {
                name,
                def_id: param_def_id,
                index,
                kind,
                pure_wrt_drop: true,
            };
            let arg = tcx.mk_param_from_def(&param_def);
            generics.own_params.push(param_def);
            generics.param_def_id_to_index.insert(param_def_id, index);
            arg
        };

        let mut clauses = vec![];
        let sized_trait = tcx.lang_items().sized_trait().unwrap();
        match item {
            SyntheticItem::Array => {
                let t_arg = mk_param(
                    "T",
                    ty::GenericParamDefKind::Type {
                        has_default: false,
                        synthetic: false,
                    },
                );
                let n_arg = mk_param(
                    "N",
                    ty::GenericParamDefKind::Const {
                        has_default: false,
                        arg_pos: None,
                    },
                );

                let item_ty = t_arg.as_type().unwrap();
                let len = n_arg.as_const().unwrap();

                let ty_is_sized = ty::TraitRef::new(tcx, sized_trait, [item_ty]);
                clauses.push(ty_is_sized.upcast(tcx));
                let len_is_usize = ty::ClauseKind::ConstArgHasType(len, tcx.types.usize);
                clauses.push(len_is_usize.upcast(tcx));
            }
            SyntheticItem::Slice => {
                let t_arg = mk_param(
                    "T",
                    ty::GenericParamDefKind::Type {
                        has_default: false,
                        synthetic: false,
                    },
                );

                let item_ty = t_arg.as_type().unwrap();

                let ty_is_sized = ty::TraitRef::new(tcx, sized_trait, [item_ty]);
                clauses.push(ty_is_sized.upcast(tcx));
            }
            SyntheticItem::Tuple(len) => {
                let tys = (0..len).map(|i| {
                    let name = type_param_name(i);
                    let arg = mk_param(
                        &name,
                        ty::GenericParamDefKind::Type {
                            has_default: false,
                            synthetic: false,
                        },
                    );
                    arg.as_type().unwrap()
                });
                let tys = tcx.arena.alloc_from_iter(tys);

                // All types except the last one are sized.
                for ty in tys.iter().rev().skip(1).rev() {
                    let arg: ty::GenericArg = (*ty).into();
                    let ty_is_sized = ty::TraitRef::new(tcx, sized_trait, [arg]);
                    clauses.push(ty_is_sized.upcast(tcx));
                }
            }
            SyntheticItem::Str => {}
            SyntheticItem::FnPtr(_) | SyntheticItem::Dyn(_) => {
                use rustc_trait_selection::infer::TyCtxtInferExt;
                use rustc_trait_selection::traits::{
                    self, query::evaluate_obligation::InferCtxtExt,
                };
                struct Params {
                    params: Vec<Option<(Symbol, ty::GenericParamDefKind)>>,
                }

                impl Params {
                    fn insert(&mut self, index: u32, name: Symbol, kind: ty::GenericParamDefKind) {
                        let index = index as usize;
                        if self.params.len() <= index {
                            self.params.resize(index + 1, None);
                        }
                        self.params[index] = Some((name, kind));
                    }
                }

                impl<'tcx> ty::TypeVisitor<ty::TyCtxt<'tcx>> for Params {
                    type Result = std::ops::ControlFlow<!>;

                    fn visit_ty(&mut self, ty: ty::Ty<'tcx>) -> Self::Result {
                        if let ty::TyKind::Param(param) = ty.kind() {
                            self.insert(
                                param.index,
                                param.name,
                                ty::GenericParamDefKind::Type {
                                    has_default: false,
                                    synthetic: false,
                                },
                            );
                        }
                        ty.super_visit_with(self)
                    }

                    fn visit_region(&mut self, region: ty::Region<'tcx>) -> Self::Result {
                        if let ty::ReEarlyParam(param) = region.kind() {
                            self.insert(param.index, param.name, ty::GenericParamDefKind::Lifetime);
                        }
                        std::ops::ControlFlow::Continue(())
                    }

                    fn visit_const(&mut self, ct: ty::Const<'tcx>) -> Self::Result {
                        if let ty::ConstKind::Param(param) = ct.kind() {
                            self.insert(
                                param.index,
                                param.name,
                                ty::GenericParamDefKind::Const {
                                    has_default: false,
                                    arg_pos: None,
                                },
                            );
                        }
                        ct.super_visit_with(self)
                    }
                }

                let shape_ty = match item {
                    SyntheticItem::FnPtr(shape) => shape.ty(s),
                    SyntheticItem::Dyn(shape) => shape.ty(s),
                    _ => unreachable!(),
                };
                let mut params = Params { params: vec![] };
                shape_ty.visit_with(&mut params);
                for param in params.params {
                    let (name, kind) =
                        param.expect("missing generic parameter in synthetic item shape");
                    mk_param(name.as_str(), kind);
                }

                if let SyntheticItem::FnPtr(shape) = item {
                    let sig = shape.sig(s);
                    clauses.extend(sig.skip_binder().inputs_and_output.iter().map(
                        |ty| -> ty::Clause<'tcx> {
                            sig.rebind(ty::TraitRef::new(tcx, sized_trait, [ty]))
                                .upcast(tcx)
                        },
                    ));
                }

                let infcx = tcx
                    .infer_ctxt()
                    .ignoring_regions()
                    .build(ty::TypingMode::PostAnalysis);
                let mut wf_clauses = traits::wf::obligations(
                    &infcx,
                    ty::ParamEnv::empty(),
                    rustc_hir::def_id::CRATE_DEF_ID,
                    0,
                    shape_ty.into(),
                    DUMMY_SP,
                )
                .into_iter()
                .flatten()
                .filter_map(|obligation| obligation.predicate.as_clause())
                .collect_vec();

                for ty in shape_ty.walk().filter_map(|arg| arg.as_type()) {
                    if let ty::Dynamic(..) = ty.kind() {
                        wf_clauses.extend(DynShape::trait_requirements(tcx, ty));
                    }
                }

                // Remove redundant clauses. This can avoid a silly recursive case where wf for the
                // type may use a clause that references that same type.
                // See the `RecursiveProof` case in the fn-ptr-fn-traits.rs test.
                let mut index = 0;
                while index < wf_clauses.len() {
                    let clause = wf_clauses[index];
                    let follows_by_elaboration = ty::elaborate::elaborate(
                        tcx,
                        wf_clauses
                            .iter()
                            .enumerate()
                            .filter_map(|(i, clause)| (i != index).then_some(*clause)),
                    )
                    .any(|implied| implied == clause);
                    // Such as `for<'a> (&'a T,): Tuple`.
                    let always_holds = clause.as_trait_clause().is_some()
                        && infcx.predicate_must_hold_modulo_regions(&traits::Obligation::new(
                            tcx,
                            traits::ObligationCause::dummy(),
                            ty::ParamEnv::empty(),
                            clause,
                        ));
                    if follows_by_elaboration || always_holds {
                        wf_clauses.remove(index);
                    } else {
                        index += 1;
                    }
                }
                clauses.extend(wf_clauses);
            }
        }

        let clauses = tcx.arena.alloc_from_iter(clauses);
        let data = SyntheticItemData {
            generics: Box::leak(Box::new(generics)),
            clauses,
            param_env: ty::ParamEnv::new(
                tcx,
                ty::elaborate::elaborate(tcx, clauses.iter().copied()),
            ),
            late_bound_scope: matches!(item, SyntheticItem::FnPtr(_) | SyntheticItem::Dyn(_))
                .then(|| tcx.parent(borrowed_param_def_ids.lt)),
        };
        self.synthetic_item_data.insert(item, data);
        data
    }
}

impl<'tcx> ItemRef<'tcx> {
    pub fn translate_synthetic<S: UnderOwnerState<'tcx>>(
        s: &S,
        synthetic: SyntheticItem,
        generics: ty::GenericArgs<'tcx>,
    ) -> ItemRef<'tcx> {
        let frontend_def_id = DefId::make_synthetic(s, synthetic);
        ItemRef::translate_from_frontend_def_id(s, frontend_def_id, generics)
    }

    /// Take a `dyn Trait` type and construct a reference to the corresponding synthetic item.
    pub fn translate_dyn<S: UnderOwnerState<'tcx>>(
        s: &S,
        preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
        region: ty::Region<'tcx>,
    ) -> ItemRef<'tcx> {
        let (shape, args) = DynShape::extract_shape(s, preds, region);
        Self::translate_synthetic(s, SyntheticItem::Dyn(shape), args)
    }

    /// The vtable struct for this trait ref, if the trait is dyn-compatible. The vtable struct is
    /// derived from the synthetic item of `dyn Trait<Args.., Assoc = ..>`: its generics are those
    /// of that `dyn` type, and `Self` is replaced by that `dyn` type in its fields.
    pub fn translate_vtable_def<S: UnderOwnerState<'tcx>>(
        s: &S,
        tref: ty::TraitRef<'tcx>,
    ) -> Option<ItemRef<'tcx>> {
        let tcx = s.base().tcx;
        // Vtables don't depend on lifetimes. Erasing them also removes the regions bound outside
        // of the trait ref, which `dyn_self_ty` can't handle.
        let tref = erase_free_regions(tcx, tref);
        let dyn_ty = dyn_self_ty(tcx, s.typing_env(), tref)?;
        let ty::Dynamic(preds, region) = dyn_ty.kind() else {
            unreachable!()
        };
        Some(Self::translate_dyn(s, preds, *region).make_derived(s, DerivedItemKind::VTableDef))
    }

    /// The vtable struct of the principal trait of a `dyn` type, or the root vtable (that of
    /// `Destruct`) if it only has auto traits.
    pub fn translate_dyn_vtable_def<S: UnderOwnerState<'tcx>>(
        s: &S,
        preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
    ) -> ItemRef<'tcx> {
        let tcx = s.base().tcx;
        // We use the `dyn` type as `Self` so that the associated types of the trait normalize to
        // the values given in the `dyn` type. Normalizing projections on a higher-ranked `dyn` type
        // makes the trait solver ICE, so we erase its lifetimes first; vtables don't depend on
        // them anyway.
        let preds = erase_free_regions(tcx, preds);
        let preds = tcx.mk_poly_existential_predicates_from_iter(
            preds
                .iter()
                .map(|pred| ty::Binder::dummy(tcx.instantiate_bound_regions_with_erased(pred))),
        );
        let dyn_ty = ty::Ty::new_dynamic(tcx, preds, tcx.lifetimes.re_erased);
        let tref = match preds.principal() {
            Some(principal) => principal.skip_binder().with_self_ty(tcx, dyn_ty),
            None => destruct_tref(tcx, dyn_ty),
        };
        Self::translate_vtable_def(s, tref).expect("every `dyn` type has a vtable")
    }

    /// Take a fn pointer and construct a reference to the corresponding synthetic item.
    pub fn translate_fn_ptr<S: UnderOwnerState<'tcx>>(
        s: &S,
        sig: ty::PolyFnSig<'tcx>,
    ) -> ItemRef<'tcx> {
        let (shape, args) = FnPtrShape::extract_shape(s, sig);
        Self::translate_synthetic(s, SyntheticItem::FnPtr(shape), args)
    }
}

/// Represents the "shape" of a function pointer, i.e. the most general signature we can obtain
/// from it without breaking the higher-kinded variables. E.g. `for<'a> fn(&'a u32) -> Adt<'a,
/// u32>` is considered to be an instantiation of the shape `for<'a> fn(&'a A) -> Adt<'a, B>` with
/// `A=B=u32`.
///
/// It's a `PolyFnSig` with erased `'tcx`, to avoid threading that lifetime through `frontend::DefId`.
/// The frontend infrastructure never escapes the compiler session, so this should be fine.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct FnPtrShape(ty::PolyFnSig<'static>);

impl FnPtrShape {
    fn erase<'tcx>(sig: ty::PolyFnSig<'tcx>) -> Self {
        // SAFETY: the extended lifetime never escapes the compiler session.
        Self(unsafe { std::mem::transmute::<ty::PolyFnSig<'tcx>, ty::PolyFnSig<'static>>(sig) })
    }

    fn sig<'tcx>(self, _s: &impl BaseState<'tcx>) -> ty::PolyFnSig<'tcx> {
        // SAFETY: we only use a single compiler session, so this is the same `'tcx`.
        unsafe { std::mem::transmute::<ty::PolyFnSig<'static>, ty::PolyFnSig<'tcx>>(self.0) }
    }

    fn ty<'tcx>(self, s: &impl BaseState<'tcx>) -> ty::Ty<'tcx> {
        ty::Ty::new_fn_ptr(s.base().tcx, self.sig(s))
    }
}
impl std::panic::RefUnwindSafe for FnPtrShape {}
impl std::panic::UnwindSafe for FnPtrShape {}

impl FnPtrShape {
    fn extract_shape<'tcx>(
        s: &impl UnderOwnerState<'tcx>,
        sig: ty::PolyFnSig<'tcx>,
    ) -> (Self, ty::GenericArgs<'tcx>) {
        let (shape, args) = extract_shape(s.base().tcx, s.typing_env(), sig, lifetime_param_name);
        (Self::erase(shape), args)
    }
}

/// Represents the "shape" of a `dyn Trait` type, like `FnPtrShape` does for fn pointers. This is
/// the `dyn` type with the shape's generic parameters, with erased `'tcx`.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct DynShape(ty::Ty<'static>);

impl DynShape {
    fn extract_shape<'tcx>(
        s: &impl UnderOwnerState<'tcx>,
        preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
        region: ty::Region<'tcx>,
    ) -> (Self, ty::GenericArgs<'tcx>) {
        let tcx = s.base().tcx;
        let parts = DynParts::new(tcx, s.typing_env(), preds, region);
        let (parts, args) = extract_shape(tcx, s.typing_env(), parts, dyn_lifetime_param_name);
        // SAFETY: the extended lifetime never escapes the compiler session.
        let ty = unsafe { std::mem::transmute::<ty::Ty<'tcx>, ty::Ty<'static>>(parts.ty(tcx)) };
        (Self(ty), args)
    }

    fn ty<'tcx>(self, _s: &impl BaseState<'tcx>) -> ty::Ty<'tcx> {
        // SAFETY: we only use a single compiler session, so this is the same `'tcx`.
        unsafe { std::mem::transmute::<ty::Ty<'static>, ty::Ty<'tcx>>(self.0) }
    }

    /// Proving that `dyn Trait` implements `Trait` and its supertraits requires their where
    /// clauses and the bounds of their associated types to hold for the `dyn` type. This returns
    /// those that are about the generic parameters of the shape that `dyn_ty` is a part of. The
    /// predicates of `dyn_ty` must agree on the numbering of the variables they bind.
    fn trait_requirements<'tcx>(
        tcx: ty::TyCtxt<'tcx>,
        dyn_ty: ty::Ty<'tcx>,
    ) -> Vec<ty::Clause<'tcx>> {
        // Erase the regions that are bound outside of the type.
        let dyn_ty = ty::fold_regions(tcx, dyn_ty, |region, _| {
            if region.is_bound() {
                tcx.lifetimes.re_erased
            } else {
                region
            }
        });
        let ty::Dynamic(preds, _) = dyn_ty.kind() else {
            unreachable!()
        };
        let Some(principal) = preds.principal() else {
            return vec![];
        };

        // We can't normalize the projections on the `dyn` type yet as that requires the clauses
        // we're computing; instead we replace them with their value.
        let projections = preds
            .projection_bounds()
            .map(|proj| proj.skip_binder().with_self_ty(tcx, dyn_ty))
            .collect_vec();
        struct MentionsTy<'tcx>(ty::Ty<'tcx>);
        impl<'tcx> ty::TypeVisitor<ty::TyCtxt<'tcx>> for MentionsTy<'tcx> {
            type Result = std::ops::ControlFlow<()>;
            fn visit_ty(&mut self, ty: ty::Ty<'tcx>) -> Self::Result {
                if ty == self.0 {
                    std::ops::ControlFlow::Break(())
                } else {
                    ty.super_visit_with(self)
                }
            }
        }
        let mentions_dyn = |clause: &ty::Binder<'tcx, ty::ClauseKind<'tcx>>| {
            clause.visit_with(&mut MentionsTy(dyn_ty)).is_break()
        };

        let mut clauses = vec![];
        for tref in ty::elaborate::supertraits(tcx, principal.with_self_ty(tcx, dyn_ty)) {
            let tref = tref.skip_normalization();
            let where_clauses = tcx
                .clauses_of(tref.def_id())
                .clauses
                .iter()
                .map(|(clause, _)| *clause);
            let assoc_ty_bounds = tcx
                .associated_items(tref.def_id())
                .in_definition_order()
                .filter(|assoc| matches!(assoc.kind, ty::AssocKind::Type { .. }))
                // The `dyn` type doesn't have these.
                .filter(|assoc| !tcx.generics_require_sized_self(assoc.def_id))
                .flat_map(|assoc| tcx.item_bounds(assoc.def_id).skip_binder());
            clauses.extend(
                where_clauses
                    .chain(assoc_ty_bounds)
                    .map(|clause| {
                        // The variables that the `dyn` type binds stay bound in the clause.
                        clause
                            .instantiate_supertrait(tcx, tref)
                            .kind()
                            .map_bound(|kind| replace_projections(tcx, &projections, kind))
                    })
                    .filter(|clause| clause.has_param() && !mentions_dyn(clause))
                    .map(|clause| {
                        // Bind the regions that we erased too.
                        let mut bound_vars = clause.bound_vars().to_vec();
                        let clause =
                            ty::fold_regions(tcx, clause.skip_binder(), |region, depth| {
                                if !region.is_erased() {
                                    return region;
                                }
                                let var = ty::BoundRegion {
                                    var: ty::BoundVar::from_usize(bound_vars.len()),
                                    kind: ty::BoundRegionKind::Anon,
                                };
                                bound_vars.push(ty::BoundVariableKind::Region(var.kind));
                                ty::Region::new_bound(tcx, depth, var)
                            });
                        let bound_vars = tcx.mk_bound_variable_kinds(&bound_vars);
                        // This also removes the variables that the clause doesn't mention.
                        tcx.anonymize_bound_vars(ty::Binder::bind_with_vars(clause, bound_vars))
                    })
                    // We ignore the outlives clauses about a bound region: they would have to hold
                    // for all regions.
                    .filter(|clause| {
                        clause.bound_vars().is_empty()
                            || !matches!(
                                clause.skip_binder(),
                                ty::ClauseKind::RegionOutlives(_) | ty::ClauseKind::TypeOutlives(_)
                            )
                    })
                    .map(|clause| -> ty::Clause<'tcx> { clause.upcast(tcx) }),
            );
        }
        clauses
    }
}
impl std::panic::RefUnwindSafe for DynShape {}
impl std::panic::UnwindSafe for DynShape {}

/// The parts of a `dyn` type that determine the rest of it. The args of the projections are
/// determined by the principal trait, since they are the args of one of its supertraits. So are
/// some of the terms. So to compute the shape of a `dyn` type we only freshen these parts, then
/// recompute the rest from the freshened principal.
#[derive(Debug, Clone, rustc_macros::TypeFoldable, rustc_macros::TypeVisitable)]
struct DynParts<'tcx> {
    /// The predicates of the type we got the parts from.
    #[type_foldable(identity)]
    #[type_visitable(ignore)]
    preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
    /// The principal trait, and the value of each projection unless a bound on the supertrait gives
    /// it. They share a binder so that they agree on the numbering of the bound variables.
    principal_and_terms: ty::Binder<
        'tcx,
        (
            Option<ty::ExistentialTraitRef<'tcx>>,
            Vec<Option<ty::Term<'tcx>>>,
        ),
    >,
    region: ty::Region<'tcx>,
}

impl<'tcx> DynParts<'tcx> {
    /// Note: the `dyn` type can mention variables that are bound outside of it.
    fn new(
        tcx: ty::TyCtxt<'tcx>,
        typing_env: ty::TypingEnv<'tcx>,
        preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
        region: ty::Region<'tcx>,
    ) -> Self {
        let clauses = Self::projections(tcx, preds, preds.principal());
        let known_projections = clauses
            .iter()
            .map(|(clause, _)| clause.skip_binder())
            .collect_vec();
        // Rustc lets the `dyn` type contradict the values that mention `Self`, such as
        // `dyn Trait<A = u8, B = u16>` for `trait Trait: Super<B = Self::A>`. We ignore those.
        let norm = |term| {
            let term = ty::fold_regions(tcx, term, |_, _| tcx.lifetimes.re_erased);
            let term = erase_and_norm(tcx, typing_env, ty::Unnormalized::new_wip(term));
            // This also forgets the names of the variables bound inside of the term.
            tcx.erase_and_anonymize_regions(term)
        };
        let terms = clauses
            .iter()
            .map(|(clause, value)| {
                let is_fixed = value.is_some_and(|value| {
                    let known = replace_projections(tcx, &known_projections, value);
                    // The trait solver can't handle `dummy_self`.
                    !Self::mentions_self(tcx, value)
                        || (!Self::mentions_self(tcx, known)
                            && norm(known) == norm(clause.skip_binder().term))
                });
                (!is_fixed).then(|| clause.skip_binder().term)
            })
            .collect_vec();
        let principal_and_terms = match preds.principal() {
            Some(principal) => principal.map_bound(|tref| (Some(tref), terms)),
            None => ty::Binder::dummy((None, terms)),
        };
        Self {
            preds,
            principal_and_terms,
            region,
        }
    }

    fn mentions_self(tcx: ty::TyCtxt<'tcx>, term: ty::Term<'tcx>) -> bool {
        let dummy_self = tcx.types.trait_object_dummy_self;
        term.walk().any(|arg| arg == dummy_self.into())
    }

    /// For each projection of `preds`, its clause with the args given by `principal`, and its value
    /// if a bound on the supertrait gives it, such as `Out = X` for `trait Trait<X>: Super<Out = X>`.
    /// The value can mention other projections on `Self`. The clauses number the variables bound by
    /// the `dyn` type like `principal` does.
    ///
    /// These are in the order in which the traits declare them. Rustc sorts them by a hash that
    /// depends on how `core` was built, and the order decides the numbering of the parameters.
    fn projections(
        tcx: ty::TyCtxt<'tcx>,
        preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
        principal: Option<ty::PolyExistentialTraitRef<'tcx>>,
    ) -> Vec<(ty::PolyProjectionClause<'tcx>, Option<ty::Term<'tcx>>)> {
        let dummy_self = tcx.types.trait_object_dummy_self;
        let Some(principal) = principal else {
            return vec![];
        };
        let principal = principal.with_self_ty(tcx, dummy_self);
        // Two supertraits can become equal once we substitute the args of `principal`, and `preds`
        // still has the projections of both. Like rustc, we elaborate the trait with its identity
        // args to get the same clauses for all `principal`s, and substitute them after.
        let identity: ty::Clause<'tcx> =
            ty::TraitRef::identity(tcx, principal.def_id()).upcast(tcx);
        let clauses = ty::elaborate::elaborate(tcx, [identity])
            .filter_only_self()
            .collect_vec();
        let mut counts: HashMap<RDefId, usize> = HashMap::default();
        preds
            .projection_bounds()
            .map(|proj| {
                let item_def_id = proj.item_def_id();
                // If a trait is a supertrait several times, with different args, its projections
                // are in the same order.
                let count = counts.entry(item_def_id).or_default();
                let (supertrait_idx, supertrait) = clauses
                    .iter()
                    .filter_map(|clause| clause.as_trait_clause())
                    .enumerate()
                    .filter(|(_, clause)| clause.def_id() == tcx.parent(item_def_id))
                    .nth(*count)
                    .unwrap();
                *count += 1;
                let value = clauses
                    .iter()
                    .filter_map(|clause| clause.as_projection_clause())
                    .filter(|clause| clause.item_def_id() == item_def_id)
                    .find(|clause| {
                        clause.map_bound(|clause| clause.projection_term.trait_ref(tcx))
                            == supertrait.map_bound(|clause| clause.trait_ref)
                    })
                    .map(|clause| {
                        let clause: ty::Clause<'tcx> = clause.upcast(tcx);
                        let clause = clause.instantiate_supertrait(tcx, principal);
                        clause.as_projection_clause().unwrap().skip_binder().term
                    });
                let supertrait: ty::Clause<'tcx> = supertrait.upcast(tcx);
                let supertrait = supertrait
                    .instantiate_supertrait(tcx, principal)
                    .as_trait_clause()
                    .unwrap()
                    .map_bound(|clause| clause.trait_ref);
                // Rustc can number the bound variables of each predicate separately. Since the
                // projection has the args of the supertrait, these tell which ones are the same
                // (unless normalizing them removed some).
                let bound_vars = |args: ty::GenericArgs<'tcx>| {
                    let mut vars = vec![];
                    ty::fold_regions(tcx, args, |region, depth| {
                        if let ty::ReBound(ty::BoundVarIndexKind::Bound(db), var) = region.kind()
                            && db == depth
                        {
                            vars.push(var);
                        }
                        region
                    });
                    vars
                };
                let proj = proj.skip_binder().with_self_ty(tcx, dummy_self);
                let proj_vars = bound_vars(proj.projection_term.args);
                let supertrait_vars = bound_vars(supertrait.skip_binder().args);
                let term = ty::fold_regions(tcx, proj.term, |region, depth| {
                    if let ty::ReBound(ty::BoundVarIndexKind::Bound(db), var) = region.kind()
                        && db == depth
                        && proj_vars.len() == supertrait_vars.len()
                        && let Some(i) = proj_vars.iter().position(|v| v.var == var.var)
                    {
                        ty::Region::new_bound(tcx, db, supertrait_vars[i])
                    } else {
                        region
                    }
                });
                let clause = supertrait.map_bound(|tref| {
                    let alias_kind = ty::AliasTyKind::Projection {
                        def_id: proj.def_id(),
                    };
                    ty::ProjectionClause {
                        projection_term: ty::AliasTy::new(tcx, alias_kind, tref.args).into(),
                        term,
                    }
                });
                ((supertrait_idx, item_def_id.index), (clause, value))
            })
            .sorted_by_key(|(position, _)| *position)
            .map(|(_, projection)| projection)
            .collect_vec()
    }

    /// The `dyn` type with these parts.
    fn ty(self, tcx: ty::TyCtxt<'tcx>) -> ty::Ty<'tcx> {
        let terms = self.principal_and_terms.as_ref().skip_binder().1.clone();
        let principal = self
            .principal_and_terms
            .map_bound(|(tref, _)| tref)
            .transpose();
        let mut clauses = Self::projections(tcx, self.preds, principal);
        for ((clause, value), term) in clauses.iter_mut().zip(terms) {
            let term = term.or(*value).unwrap();
            *clause = clause.map_bound(|clause| ty::ProjectionClause { term, ..clause });
        }
        // The fixed terms can mention one another. Rustc rejects cycles, so each round completes at
        // least one.
        for _ in 0..clauses.len() {
            let known_projections = clauses
                .iter()
                .map(|(clause, _)| clause.skip_binder())
                .collect_vec();
            for (clause, _) in &mut clauses {
                *clause = clause.map_bound(|clause| ty::ProjectionClause {
                    term: replace_projections(tcx, &known_projections, clause.term),
                    ..clause
                });
            }
        }
        let principal = principal.map(|p| p.map_bound(ty::ExistentialPredicate::Trait));
        let projections = clauses.into_iter().map(|(clause, _)| {
            assert!(!Self::mentions_self(tcx, clause.skip_binder().term));
            clause.map_bound(|clause| {
                let proj = ty::ExistentialProjection::erase_self_ty(tcx, clause);
                ty::ExistentialPredicate::Projection(proj)
            })
        });
        let auto_traits = self
            .preds
            .iter()
            .filter(|pred| matches!(pred.skip_binder(), ty::ExistentialPredicate::AutoTrait(_)));
        // Rustc requires this order.
        let preds = principal
            .into_iter()
            .chain(projections)
            .chain(auto_traits)
            .sorted_by(|a, b| a.skip_binder().stable_cmp(tcx, &b.skip_binder()));
        let preds = tcx.mk_poly_existential_predicates_from_iter(preds);
        ty::Ty::new_dynamic(tcx, preds, self.region)
    }
}

/// Replace the projections that `projections` gives a term for with that term.
fn replace_projections<'tcx, T: TypeFoldable<ty::TyCtxt<'tcx>>>(
    tcx: ty::TyCtxt<'tcx>,
    projections: &[ty::ProjectionClause<'tcx>],
    value: T,
) -> T {
    struct ReplaceProjections<'a, 'tcx> {
        tcx: ty::TyCtxt<'tcx>,
        projections: &'a [ty::ProjectionClause<'tcx>],
        /// The number of binders we entered.
        binder_depth: u32,
    }
    impl<'tcx> ty::TypeFolder<ty::TyCtxt<'tcx>> for ReplaceProjections<'_, 'tcx> {
        fn cx(&self) -> ty::TyCtxt<'tcx> {
            self.tcx
        }

        fn fold_binder<T>(&mut self, binder: ty::Binder<'tcx, T>) -> ty::Binder<'tcx, T>
        where
            T: ty::TypeFoldable<ty::TyCtxt<'tcx>>,
        {
            self.binder_depth += 1;
            let binder = binder.super_fold_with(self);
            self.binder_depth -= 1;
            binder
        }

        fn fold_ty(&mut self, ty: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
            let ty = ty.super_fold_with(self);
            if let ty::Alias(_, alias) = ty.kind()
                && let Some(proj) = self.projections.iter().find(|proj| {
                    ty::shift_vars(self.tcx, proj.projection_term, self.binder_depth)
                        == (*alias).into()
                })
                && let Some(value) =
                    ty::shift_vars(self.tcx, proj.term, self.binder_depth).as_type()
            {
                value
            } else {
                ty
            }
        }
    }
    value.fold_with(&mut ReplaceProjections {
        tcx,
        projections,
        binder_depth: 0,
    })
}

/// Replace each maximal type, region or constant that does not mention a locally-bound variable
/// with a distinct generic parameter. We retain only the structure needed to keep higher-order
/// variables correctly bound, and the `dyn` types well-formed (see `DynParts`).
fn extract_shape<'tcx, T>(
    tcx: ty::TyCtxt<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    value: T,
    lifetime_name: fn(usize) -> String,
) -> (T, ty::GenericArgs<'tcx>)
where
    T: TypeFoldable<ty::TyCtxt<'tcx>>,
{
    fn should_freshen<'tcx>(
        value: &impl ty::TypeVisitable<ty::TyCtxt<'tcx>>,
        binder_depth: u32,
    ) -> bool {
        /// Finds the variables bound by the binders that surround `value` in the shape. Variables
        /// bound inside `value` don't prevent freshening it.
        struct MentionsBoundVar {
            /// The number of binders around `value`.
            outer: u32,
            /// The number of binders we entered inside `value`.
            inner: u32,
        }

        impl MentionsBoundVar {
            fn is_outer(&self, db: ty::DebruijnIndex) -> bool {
                (self.inner..self.inner + self.outer).contains(&db.as_u32())
            }
        }

        impl<'tcx> ty::TypeVisitor<ty::TyCtxt<'tcx>> for MentionsBoundVar {
            type Result = std::ops::ControlFlow<()>;

            fn visit_binder<T>(&mut self, binder: &ty::Binder<'tcx, T>) -> Self::Result
            where
                T: ty::TypeVisitable<ty::TyCtxt<'tcx>>,
            {
                self.inner += 1;
                let result = binder.super_visit_with(self);
                self.inner -= 1;
                result
            }

            fn visit_ty(&mut self, ty: ty::Ty<'tcx>) -> Self::Result {
                if matches!(
                    ty.kind(),
                    ty::TyKind::Bound(ty::BoundVarIndexKind::Bound(db), _)
                        if self.is_outer(*db)
                ) {
                    std::ops::ControlFlow::Break(())
                } else {
                    ty.super_visit_with(self)
                }
            }

            fn visit_region(&mut self, region: ty::Region<'tcx>) -> Self::Result {
                if matches!(
                    region.kind(),
                    ty::ReBound(ty::BoundVarIndexKind::Bound(db), _)
                        if self.is_outer(db)
                ) {
                    std::ops::ControlFlow::Break(())
                } else {
                    std::ops::ControlFlow::Continue(())
                }
            }

            fn visit_const(&mut self, ct: ty::Const<'tcx>) -> Self::Result {
                if matches!(
                    ct.kind(),
                    ty::ConstKind::Bound(ty::BoundVarIndexKind::Bound(db), _)
                        if self.is_outer(db)
                ) {
                    std::ops::ControlFlow::Break(())
                } else {
                    ct.super_visit_with(self)
                }
            }
        }

        value
            .visit_with(&mut MentionsBoundVar {
                outer: binder_depth,
                inner: 0,
            })
            .is_continue()
    }

    // Counts the number of parameters of each kind we'll need.
    struct Counter<'tcx> {
        tcx: ty::TyCtxt<'tcx>,
        typing_env: ty::TypingEnv<'tcx>,
        regions: u32,
        tys: u32,
        consts: u32,
        binder_depth: u32,
    }
    impl<'tcx> ty::TypeVisitor<ty::TyCtxt<'tcx>> for Counter<'tcx> {
        type Result = std::ops::ControlFlow<!>;

        fn visit_binder<T>(&mut self, binder: &ty::Binder<'tcx, T>) -> Self::Result
        where
            T: ty::TypeVisitable<ty::TyCtxt<'tcx>>,
        {
            self.binder_depth += 1;
            let result = binder.super_visit_with(self);
            self.binder_depth -= 1;
            result
        }

        fn visit_ty(&mut self, ty: ty::Ty<'tcx>) -> Self::Result {
            if should_freshen(&ty, self.binder_depth) {
                self.tys += 1;
                std::ops::ControlFlow::Continue(())
            } else if let ty::Dynamic(preds, region) = ty.kind() {
                DynParts::new(self.tcx, self.typing_env, preds, *region).visit_with(self)
            } else {
                ty.super_visit_with(self)
            }
        }

        fn visit_region(&mut self, region: ty::Region<'tcx>) -> Self::Result {
            if should_freshen(&region, self.binder_depth) {
                self.regions += 1;
            }
            std::ops::ControlFlow::Continue(())
        }

        fn visit_const(&mut self, ct: ty::Const<'tcx>) -> Self::Result {
            if should_freshen(&ct, self.binder_depth) {
                self.consts += 1;
                std::ops::ControlFlow::Continue(())
            } else {
                ct.super_visit_with(self)
            }
        }
    }

    // Replaces each ty/region/const with a fresh param. We assign all lifetime indices first,
    // then types, then constants, to match rustc's generic argument ordering.
    struct Freshener<'tcx> {
        tcx: ty::TyCtxt<'tcx>,
        typing_env: ty::TypingEnv<'tcx>,
        next_region: u32,
        next_ty: u32,
        next_const: u32,
        region_count: u32,
        ty_count: u32,
        binder_depth: u32,
        args: Vec<Option<ty::GenericArg<'tcx>>>,
        lifetime_name: fn(usize) -> String,
    }
    impl<'tcx> ty::TypeFolder<ty::TyCtxt<'tcx>> for Freshener<'tcx> {
        fn cx(&self) -> ty::TyCtxt<'tcx> {
            self.tcx
        }

        fn fold_binder<T>(&mut self, binder: ty::Binder<'tcx, T>) -> ty::Binder<'tcx, T>
        where
            T: ty::TypeFoldable<ty::TyCtxt<'tcx>>,
        {
            self.binder_depth += 1;
            let binder = binder.super_fold_with(self);
            self.binder_depth -= 1;
            self.tcx.anonymize_bound_vars(binder)
        }

        fn fold_ty(&mut self, ty: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
            if should_freshen(&ty, self.binder_depth) {
                let index = self.region_count + self.next_ty;
                let name = type_param_name(self.next_ty as usize);
                self.next_ty += 1;
                self.args[index as usize] = Some(ty.into());
                ty::Ty::new_param(self.tcx, index, Symbol::intern(&name))
            } else if let ty::Dynamic(preds, region) = ty.kind() {
                DynParts::new(self.tcx, self.typing_env, preds, *region)
                    .fold_with(self)
                    .ty(self.tcx)
            } else {
                ty.super_fold_with(self)
            }
        }

        fn fold_region(&mut self, region: ty::Region<'tcx>) -> ty::Region<'tcx> {
            if should_freshen(&region, self.binder_depth) {
                let index = self.next_region;
                let name = (self.lifetime_name)(self.next_region as usize);
                self.next_region += 1;
                self.args[index as usize] = Some(region.into());
                ty::Region::new_early_param(
                    self.tcx,
                    ty::EarlyParamRegion {
                        index,
                        name: Symbol::intern(&name),
                    },
                )
            } else {
                region
            }
        }

        fn fold_const(&mut self, ct: ty::Const<'tcx>) -> ty::Const<'tcx> {
            if should_freshen(&ct, self.binder_depth) {
                let index = self.region_count + self.ty_count + self.next_const;
                self.next_const += 1;
                self.args[index as usize] = Some(ct.into());
                ty::Const::new_param(
                    self.tcx,
                    ty::ParamConst {
                        index,
                        name: Symbol::intern(&format!("C{index}")),
                    },
                )
            } else {
                ct.super_fold_with(self)
            }
        }
    }

    let mut counts = Counter {
        tcx,
        typing_env,
        regions: 0,
        tys: 0,
        consts: 0,
        binder_depth: 0,
    };
    value.visit_with(&mut counts);
    let mut freshener = Freshener {
        tcx,
        typing_env,
        next_region: 0,
        next_ty: 0,
        next_const: 0,
        region_count: counts.regions,
        ty_count: counts.tys,
        binder_depth: 0,
        args: vec![None; (counts.regions + counts.tys + counts.consts) as usize],
        lifetime_name,
    };
    let shape = value.fold_with(&mut freshener);
    let args = tcx.mk_args_from_iter(freshener.args.into_iter().map(Option::unwrap));
    (shape, args)
}
