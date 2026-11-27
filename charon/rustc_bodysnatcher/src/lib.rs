//! Read the MIR of local items even once rustc steals it.
//!
//! Rustc steals the MIR of a local item once a later pass needs it, e.g. to evaluate a constant,
//! and panics if another thread is reading that MIR meanwhile. So between [`start_reading`] and
//! [`stop_reading`], the providers of the passes that steal it (see [`override_providers`]) keep a
//! copy of what they steal, and [`read_body`] and [`read_promoted`] read the copy.
#![feature(rustc_private)]

extern crate rustc_data_structures;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_interface;
extern crate rustc_middle;

use rustc_data_structures::steal::Steal;
use rustc_hash::FxHashMap;
use rustc_index::IndexVec;
use rustc_interface::DEFAULT_QUERY_PROVIDERS;
use rustc_middle::mir::{Body, Promoted};
use rustc_middle::util::Providers;
use std::sync::RwLock;

/// A level of MIR. Rustc steals the bodies at every level but `Optimized`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirLevel {
    Built,
    Promoted,
    Elaborated,
    Optimized,
}

/// The copies of the MIR rustc stole while we read it, by the address of their `Steal`. The
/// `'static` stands for the `'tcx` of the only compilation session.
struct Stolen {
    /// The level of the bodies we read.
    level: MirLevel,
    bodies: FxHashMap<usize, Body<'static>>,
    promoteds: FxHashMap<usize, IndexVec<Promoted, Body<'static>>>,
}

/// Set while we read MIR. We hold this lock while reading a `Steal`, and the providers that steal
/// take it to copy the value first, so that they don't steal it while we read it. We never hold it
/// while running queries.
static STOLEN: RwLock<Option<Stolen>> = RwLock::new(None);

/// Copy the bodies at `level` and the promoted constants that rustc steals until `stop_reading`.
pub fn start_reading(level: MirLevel) {
    *STOLEN.write().unwrap() = Some(Stolen {
        level,
        bodies: Default::default(),
        promoteds: Default::default(),
    });
}

/// Stop copying the MIR rustc steals, and free the copies.
pub fn stop_reading() {
    *STOLEN.write().unwrap() = None;
}

/// The body of this `Steal`, unless it was stolen without us copying it.
pub fn read_body<'tcx>(steal: &Steal<Body<'tcx>>) -> Option<Body<'tcx>> {
    let stolen = STOLEN.read().unwrap();
    let copy = stolen
        .as_ref()
        .and_then(|stolen| stolen.bodies.get(&addr(steal)));
    match copy {
        // SAFETY: see `Stolen`.
        Some(body) => {
            Some(unsafe { std::mem::transmute::<Body<'static>, Body<'tcx>>(body.clone()) })
        }
        None => (!steal.is_stolen()).then(|| steal.borrow().clone()),
    }
}

/// The promoted constant `promoted` of this `Steal`, unless it was stolen without us copying it.
pub fn read_promoted<'tcx>(
    steal: &Steal<IndexVec<Promoted, Body<'tcx>>>,
    promoted: Promoted,
) -> Option<Body<'tcx>> {
    let stolen = STOLEN.read().unwrap();
    let copy = stolen
        .as_ref()
        .and_then(|stolen| stolen.promoteds.get(&addr(steal)));
    match copy {
        // SAFETY: see `Stolen`.
        Some(promoteds) => Some(unsafe {
            std::mem::transmute::<Body<'static>, Body<'tcx>>(promoteds[promoted].clone())
        }),
        None => (!steal.is_stolen()).then(|| steal.borrow()[promoted].clone()),
    }
}

fn addr<T>(steal: &Steal<T>) -> usize {
    steal as *const Steal<T> as usize
}

/// Called by the providers that steal a body at `level`, before they steal it.
fn copy_body<'tcx>(level: MirLevel, steal: &Steal<Body<'tcx>>) {
    if let Some(stolen) = &mut *STOLEN.write().unwrap()
        && stolen.level == level
        && !steal.is_stolen()
    {
        // SAFETY: see `Stolen`.
        let body =
            unsafe { std::mem::transmute::<Body<'tcx>, Body<'static>>(steal.borrow().clone()) };
        stolen.bodies.insert(addr(steal), body);
    }
}

/// Called by the providers that steal promoted constants, before they steal them.
fn copy_promoteds<'tcx>(steal: &Steal<IndexVec<Promoted, Body<'tcx>>>) {
    if let Some(stolen) = &mut *STOLEN.write().unwrap()
        && !steal.is_stolen()
    {
        // SAFETY: see `Stolen`.
        let promoteds = unsafe {
            std::mem::transmute::<IndexVec<Promoted, Body<'tcx>>, IndexVec<Promoted, Body<'static>>>(
                steal.borrow().clone(),
            )
        };
        stolen.promoteds.insert(addr(steal), promoteds);
    }
}

/// Make the queries that steal MIR copy it first.
pub fn override_providers(providers: &mut Providers) {
    providers.queries.mir_promoted = |tcx, def| {
        copy_body(MirLevel::Built, tcx.mir_built(def));
        (DEFAULT_QUERY_PROVIDERS.queries.mir_promoted)(tcx, def)
    };
    providers.queries.mir_drops_elaborated_and_const_checked = |tcx, def| {
        copy_body(MirLevel::Promoted, tcx.mir_promoted(def).0);
        (DEFAULT_QUERY_PROVIDERS
            .queries
            .mir_drops_elaborated_and_const_checked)(tcx, def)
    };
    providers.queries.promoted_mir = |tcx, def| {
        if !tcx.is_constructor(def.to_def_id()) {
            copy_promoteds(tcx.mir_promoted(def).1);
        }
        (DEFAULT_QUERY_PROVIDERS.queries.promoted_mir)(tcx, def)
    };
    providers.queries.mir_for_ctfe = |tcx, def| {
        // Only the bodies of consts and statics are stolen, the ones of const fns are cloned.
        if matches!(
            tcx.hir_body_const_context(def),
            Some(rustc_hir::ConstContext::Const { .. } | rustc_hir::ConstContext::Static(_))
        ) {
            copy_body(
                MirLevel::Elaborated,
                tcx.mir_drops_elaborated_and_const_checked(def),
            );
        }
        (DEFAULT_QUERY_PROVIDERS.queries.mir_for_ctfe)(tcx, def)
    };
    providers.queries.optimized_mir = |tcx, def| {
        if !tcx.is_constructor(def.to_def_id()) {
            copy_body(
                MirLevel::Elaborated,
                tcx.mir_drops_elaborated_and_const_checked(def),
            );
        }
        (DEFAULT_QUERY_PROVIDERS.queries.optimized_mir)(tcx, def)
    };
}
