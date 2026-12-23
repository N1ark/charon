use crate::frontend::prelude::*;
use annotate_snippets::Level;
use rustc_data_structures::sync::Lock;
use rustc_middle::ty::{self, TyCtxt};
use std::sync::Arc;

mod base {
    use crate::frontend::prelude::*;
    use itertools::Itertools;
    use rustc_data_structures::sharded::Sharded;
    use rustc_data_structures::sync::Lock;
    use rustc_hash::FxHashMap;
    use rustc_hir::def_id::{CrateNum, LOCAL_CRATE};
    use rustc_middle::ty;
    use rustc_span::symbol::Symbol;
    use rustc_trait_elaboration::{ElaborationCtx, ItemRefKey, intern::Interner};
    use std::sync::{Arc, OnceLock};

    /// Global caches
    #[derive(Default)]
    pub struct GlobalCache<'tcx> {
        /// Per-item cache.
        pub per_item: Sharded<HashMap<DefId, Arc<Lock<ItemCache<'tcx>>>>>,
        /// Map rustc def ids to their frontend counterpart.
        pub def_ids: Sharded<HashMap<RDefId, DefId>>,
        /// Data for synthetic items. See the `synthetic_items` module.
        pub synthetic_item_data: Sharded<HashMap<SyntheticItem, SyntheticItemData<'tcx>>>,
        /// The state shared by the constant readers.
        pub const_reader_state: rustc_const_uneval::ReaderState<'tcx>,
        /// Cached names and disambiguators for crate names.
        pub disambiguated_crate_names: OnceLock<FxHashMap<CrateNum, (Symbol, u32)>>,
    }

    impl<'tcx> GlobalCache<'tcx> {
        pub fn crate_name(&self, tcx: ty::TyCtxt<'tcx>, krate: CrateNum) -> (Symbol, u32) {
            self.disambiguated_crate_names
                .get_or_compute(|| {
                    std::iter::once(LOCAL_CRATE)
                        .chain(tcx.crates(()).iter().copied())
                        .into_group_map_by(|&cnum| tcx.crate_name(cnum))
                        .into_iter()
                        .filter(|(_, crates_by_this_name)| crates_by_this_name.len() > 1)
                        .flat_map(|(name, mut crates_by_this_name)| {
                            crates_by_this_name.sort_by_key(|&cnum| {
                                // `tcx.stable_crate_id` isn't actually so stable across machines.
                                // We try our own stability here based on paths.
                                let source_file = tcx
                                    .sess
                                    .source_map()
                                    .span_to_filename(tcx.def_span(cnum.as_def_id()))
                                    .prefer_remapped_unconditionally()
                                    .to_string_lossy()
                                    .into_owned();
                                let extern_paths = if cnum == LOCAL_CRATE {
                                    Vec::new()
                                } else {
                                    tcx.crate_extern_paths(cnum)
                                        .iter()
                                        .map(|path| path.display().to_string())
                                        .collect_vec()
                                };
                                (
                                    cnum != LOCAL_CRATE,
                                    source_file,
                                    extern_paths,
                                    cnum.as_u32(),
                                )
                            });
                            crates_by_this_name.into_iter().enumerate().map(
                                move |(disambiguator, cnum)| (cnum, (name, disambiguator as u32)),
                            )
                        })
                        .collect()
                })
                .get(&krate)
                .copied()
                .unwrap_or_else(|| (tcx.crate_name(krate), 0))
        }
    }

    /// Per-item cache
    #[derive(Default)]
    pub struct ItemCache<'tcx> {
        /// The translated definition, optionally instantiated with generic arguments.
        pub full_defs: HashMap<Option<ty::GenericArgs<'tcx>>, Arc<FullDef<'tcx>>>,
        /// Cache the `Ty` translations.
        pub tys: HashMap<ty::Ty<'tcx>, Ty<'tcx>>,
        /// The `Ty` translations in progress for each thread, to detect cycles. We only care about
        /// threads within a given thread (i.e. two threads can translate the same type).
        pub translating_tys: rustc_hash::FxHashSet<(ty::Ty<'tcx>, std::thread::ThreadId)>,
        /// Cache the `ItemRef` translations. This is fast because `GenericArgs` is interned.
        pub item_refs: HashMap<ItemRefKey<'tcx, DefId>, ItemRef<'tcx>>,
        /// Cache of trait refs to resolved trait proofs.
        pub trait_proofs:
            HashMap<ty::PolyTraitRef<'tcx>, crate::frontend::traits::TraitProof<'tcx>>,
        /// Generics for this item, if it is virtual.
        pub virtual_generics: Option<rustc_trait_elaboration::GenericParams<'tcx, DefId>>,
        /// Trait clauses required to make this type alias well-formed.
        pub alias_clauses: Option<Vec<ty::Clause<'tcx>>>,
    }

    #[derive(Clone)]
    pub struct Base<'tcx> {
        pub ty_interner: &'tcx Interner<'tcx, TyKind<'tcx>>,
        pub trait_proof_interner: &'tcx Interner<'tcx, TraitProofContents<'tcx>>,
        pub item_ref_interner: &'tcx Interner<'tcx, ItemRefContents<'tcx>>,
        pub options: &'tcx crate::frontend::options::Options,
        pub opt_def_id: Option<rustc_hir::def_id::DefId>,
        pub cache: Arc<GlobalCache<'tcx>>,
        pub elab_ctx: crate::frontend::traits::ElaborationCtx<'tcx, DefId>,
        pub tcx: ty::TyCtxt<'tcx>,
    }

    impl<'tcx> Base<'tcx> {
        pub fn new(
            tcx: rustc_middle::ty::TyCtxt<'tcx>,
            options: crate::frontend::options::Options,
            bounds_options: crate::frontend::options::BoundsOptions,
        ) -> Self {
            Self {
                tcx,
                ty_interner: Box::leak(Box::default()),
                trait_proof_interner: Box::leak(Box::default()),
                item_ref_interner: Box::leak(Box::default()),
                cache: Default::default(),
                // We leak the options rather than using an `Arc`, for performance.
                options: Box::leak(Box::new(options)),
                // Always prefer `s.owner_id()` to `s.base().opt_def_id`.
                // `opt_def_id` is used in `utils` for error reporting
                opt_def_id: None,
                elab_ctx: ElaborationCtx::new(tcx, bounds_options),
            }
        }
    }
}

pub use self::base::*;

pub trait BaseState<'tcx>: Sized {
    fn base(&self) -> &Base<'tcx>;

    fn tcx(&self) -> TyCtxt<'tcx> {
        self.base().tcx
    }

    /// Raise an error or warning.
    fn raise(&self, level: Level, span: Span, msg: String) {
        let backtrace = std::backtrace::Backtrace::capture();
        eprintln!("{}", backtrace);
        let dcx = self.tcx().dcx();
        if level == Level::ERROR {
            dcx.span_err(span, msg);
        } else {
            dcx.span_warn(span, msg);
        }
    }

    /// Create a state with the given owner.
    fn with_frontend_owner(&self, owner: &DefId) -> StateWithOwner<'tcx> {
        let mut base = self.base().clone();
        base.opt_def_id = owner.as_real_or_promoted();
        State {
            owner: Owner {
                def_id: owner.clone(),
                cache: self.item_cache(owner),
            },
            base,
        }
    }
    /// Create a state with the given owner.
    fn with_rustc_owner(&self, owner_id: RDefId) -> StateWithOwner<'tcx> {
        let owner = &owner_id.sinto(self);
        Self::with_frontend_owner(self, owner)
    }

    /// State with only access to the global state.
    fn base_state(&self) -> StateWithBase<'tcx> {
        State {
            base: self.base().clone(),
            owner: (),
        }
    }

    /// Access the global cache.
    fn global_cache(&self) -> &GlobalCache<'tcx> {
        &self.base().cache
    }
    /// The cache for a given item.
    fn item_cache(&self, def_id: &DefId) -> Arc<Lock<ItemCache<'tcx>>> {
        let mut per_item = self.global_cache().per_item.lock_shard_by_value(def_id);
        per_item.entry(def_id.clone()).or_default().clone()
    }
    /// Access the cache for a given item. You must not call `sinto` within this function as this
    /// this locks the cache while `f` runs, and `sinto` might try using the lock.
    fn with_item_cache<T>(&self, def_id: &DefId, f: impl FnOnce(&mut ItemCache<'tcx>) -> T) -> T {
        f(&mut self.item_cache(def_id).lock())
    }
}

pub trait UnderOwnerState<'tcx>: BaseState<'tcx> {
    fn owner(&self) -> DefId;
    fn owner_cache(&self) -> &Arc<Lock<ItemCache<'tcx>>>;

    fn param_env(&self) -> ty::ParamEnv<'tcx> {
        self.owner().param_env(self)
    }
    fn typing_env(&self) -> ty::TypingEnv<'tcx> {
        self.owner().typing_env(self)
    }

    fn as_state_with_owner(&self) -> StateWithOwner<'tcx> {
        State {
            base: self.base().clone(),
            owner: Owner {
                def_id: self.owner(),
                cache: self.owner_cache().clone(),
            },
        }
    }

    /// Access the cache for the current item. You must not call `sinto` within this function as
    /// this locks the cache while `f` runs, and `sinto` might try using the lock.
    fn with_cache<T>(&self, f: impl FnOnce(&mut ItemCache<'tcx>) -> T) -> T {
        f(&mut self.owner_cache().lock())
    }
    fn with_predicate_searcher<T>(
        &self,
        f: impl FnOnce(&mut PredicateSearcher<'tcx>, &StateWithBase<'tcx>) -> T,
    ) -> T {
        let s = self;
        let base = s.base();
        let owner = s.owner();
        let base_state = s.base_state();
        let mut predicate_searcher = base.elab_ctx.predicate_searcher_for(&base_state, owner);
        f(&mut predicate_searcher, &base_state)
    }
}

#[derive(Clone)]
pub struct State<'tcx, Owner> {
    pub base: Base<'tcx>,
    pub owner: Owner,
}

/// The item whose context we are in, with its cache.
// We keep the cache here rather than going through `GlobalCache` for perf reasons.
#[derive(Clone)]
pub struct Owner<'tcx> {
    def_id: DefId,
    cache: Arc<Lock<ItemCache<'tcx>>>,
}

pub type StateWithBase<'tcx> = State<'tcx, ()>;
pub type StateWithOwner<'tcx> = State<'tcx, Owner<'tcx>>;

impl<'tcx> StateWithBase<'tcx> {
    pub fn new(
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
        options: crate::frontend::options::Options,
        bounds_options: crate::frontend::options::BoundsOptions,
    ) -> Self {
        Self {
            base: Base::new(tcx, options, bounds_options),
            owner: (),
        }
    }
}
impl<'tcx, O> BaseState<'tcx> for State<'tcx, O> {
    fn base(&self) -> &Base<'tcx> {
        &self.base
    }
}
impl<'tcx> UnderOwnerState<'tcx> for StateWithOwner<'tcx> {
    fn owner(&self) -> DefId {
        self.owner.def_id.clone()
    }
    fn owner_cache(&self) -> &Arc<Lock<ItemCache<'tcx>>> {
        &self.owner.cache
    }
}

impl<'tcx, A: BaseState<'tcx>, B> BaseState<'tcx> for (A, B) {
    fn base(&self) -> &Base<'tcx> {
        self.0.base()
    }
}
impl<'tcx, A: UnderOwnerState<'tcx>, B> UnderOwnerState<'tcx> for (A, B) {
    fn owner(&self) -> DefId {
        self.0.owner()
    }
    fn owner_cache(&self) -> &Arc<Lock<ItemCache<'tcx>>> {
        self.0.owner_cache()
    }
}
