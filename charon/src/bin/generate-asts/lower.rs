//! Translate the bodies of the pretty-printer's functions to the IR.
use anyhow::{Context, Result, bail};
use charon_lib::ast::*;
use charon_lib::formatter::IntoFormatter;
use charon_lib::llbc_ast::{Block, Statement, StatementKind};
use charon_lib::pretty::FmtWithCtx;
use itertools::Itertools;
use std::collections::{HashMap, HashSet};

use crate::ir;

/// The trait of the types the pretty-printer can print.
pub const PRETTY_TRAIT: &str = "charon_lib::pretty::print::Pretty";

/// The functions the pretty-printer uses without translating them: each target implements them by
/// hand.
pub const PRINTER_PRIMS: &[&str] = &[
    "charon_lib::pretty::print::prim",
    "charon_lib::pretty::formatter",
    "{impl index_vec::Idx for _}",
    "charon_lib::ast::bodies::_::index",
    "charon_lib::ast::bodies::_::new",
    "charon_lib::ast::bodies::unstructured::_::index",
    "charon_lib::ast::bodies::values::_::kind",
    "charon_lib::ast::bodies::values::_::to_bits",
    "charon_lib::ast::bodies::values::_::ty",
    "charon_lib::ast::items::item_ids::_::index",
    "charon_lib::ast::items::layout::_::kind",
    "charon_lib::ast::items::layout_guarantees::_::kind",
    "charon_lib::ast::items::type_decl::_::new",
    "charon_lib::ast::krate::_::item_short_name",
    "charon_lib::ast::type_level::types::_::as_tuple_fields",
    "charon_lib::ast::type_level::types::_::into_ty",
    "charon_lib::ast::type_level::types::_::is_unit",
    "charon_lib::ast::type_level::types::_::kind",
    "charon_lib::ids::index_map::_::get",
    "charon_lib::ids::index_map::_::is_empty",
    "charon_lib::ids::index_map::_::iter_enumerated",
    "charon_lib::ids::index_map::_::iter",
    "charon_lib::ids::index_map::_::iter_indexed",
    "charon_lib::ids::index_vec::_::index",
];

/// The library items the pretty-printer translates like its own.
pub const PRINTER_LIBRARY_ITEMS: &[&str] = &[
    "core::bool::_::then_some",
    "core::ops::control_flow::ControlFlow",
    "core::option::_::and_then",
    "core::option::_::copied",
    "core::option::_::is_none",
    "core::option::_::is_some",
    "core::option::_::map",
    "core::option::_::or",
    "core::option::_::unwrap",
    "core::option::_::unwrap_or",
];

/// The library functions the pretty-printer uses on lists, with their OCaml implementation.
#[rustfmt::skip]
pub const PRINTER_LIST_FUNS: &[(&str, &str)] = &[
    ("alloc::vec::_::is_empty", "List.is_empty"),
    ("alloc::vec::_::len", "List.length"),
    ("core::iter::sources::repeat_n::repeat_n", "(fun x n -> List.init n (fun _ -> x))"),
    ("core::iter::traits::iterator::Iterator::enumerate", "(List.mapi (fun i x -> (i, x)))"),
    ("core::iter::traits::iterator::Iterator::filter", "(fun xs f -> List.filter f xs)"),
    ("core::iter::traits::iterator::Iterator::find", "(fun xs f -> List.find_opt f xs)"),
    ("core::iter::traits::iterator::Iterator::find_map", "(fun xs f -> List.find_map f xs)"),
    ("core::iter::traits::iterator::Iterator::map", "(fun xs f -> List.map f xs)"),
    ("core::iter::traits::iterator::Iterator::skip", "(fun xs n -> List.filteri (fun i _ -> i >= n) xs)"),
    ("core::iter::traits::iterator::Iterator::take", "(fun xs n -> List.filteri (fun i _ -> i < n) xs)"),
    ("core::iter::traits::iterator::Iterator::zip", "(fun xs ys -> List.of_seq (Seq.zip (List.to_seq xs) (List.to_seq ys)))"),
    ("core::ops::range::_::end", "snd"),
    ("core::ops::range::_::start", "fst"),
    ("core::option::_::iter", "Option.to_list"),
    ("core::slice::_::first", "(function x :: _ -> Some x | [] -> None)"),
    ("core::slice::_::iter", "Fun.id"),
    ("core::slice::_::split_first", "(function x :: xs -> Some (x, xs) | [] -> None)"),
    ("core::slice::iter::{impl core::iter::traits::iterator::Iterator for _}::any", "(fun xs f -> List.exists f xs)"),
    ("core::slice::iter::{impl core::iter::traits::iterator::Iterator for _}::find", "(fun xs f -> List.find_opt f xs)"),
    ("core::slice::iter::{impl core::iter::traits::iterator::Iterator for _}::find_map", "(fun xs f -> List.find_map f xs)"),
    ("index_vec::idxslice::_::is_empty", "List.is_empty"),
    ("index_vec::idxslice::_::iter", "Fun.id"),
    ("index_vec::idxslice::_::len", "List.length"),
    ("indexmap::map::_::iter", "Fun.id"),
    ("indexmap::map::_::len", "List.length"),
    ("indexmap::map::_::values", "(List.map snd)"),
    ("indexmap::map::iter::{impl core::iter::traits::iterator::Iterator for _}::next", "(function x :: _ -> Some x | [] -> None)"),
    ("itertools::Itertools::collect_vec", "Fun.id"),
];

/// Whether this is the trait of the types the pretty-printer can print.
pub fn is_pretty(krate: &TranslatedCrate, trait_id: TraitDeclId) -> bool {
    krate.item_name(trait_id).debug_repr(krate) == PRETTY_TRAIT
}

/// Whether this is one of the traits of closures.
pub fn is_fn_trait(krate: &TranslatedCrate, trait_id: TraitDeclId) -> bool {
    let name = krate.item_name(trait_id).debug_repr(krate);
    ["Fn", "FnMut", "FnOnce"]
        .map(|t| format!("core::ops::function::{t}"))
        .contains(&name)
}

/// Whether this is a mutable reference to the context that printers write in, which comes with
/// the OCaml formatter they write in.
pub fn is_writing_ctx(krate: &TranslatedCrate, ty: &Ty) -> bool {
    if let TyKind::Ref(_, ty, RefKind::Mut) = ty.kind()
        && let Some(tref) = ty.as_adt()
    {
        krate.item_name(tref.id).debug_repr(krate) == "charon_lib::pretty::formatter::FmtCtx"
    } else {
        false
    }
}

/// The OCaml formatter that comes with a context that printers write in.
const FORMATTER: &str = "fmt";

/// Whether this is a trait of the ids of vectors: `Idx`, or `IdxSliceIndex` for indexing.
fn is_idx(krate: &TranslatedCrate, trait_id: TraitDeclId) -> bool {
    let name = krate.item_name(trait_id).debug_repr(krate);
    name == "index_vec::Idx" || name == "index_vec::indexing::IdxSliceIndex"
}

/// The `Pretty` impls and the functions with a body they call, translated to the IR, and the
/// functions without a body they call.
pub fn lower_printer(
    krate: &TranslatedCrate,
    decls: &ir::Decls,
) -> Result<(Vec<ir::Fun>, HashSet<FunDeclId>)> {
    let mut todo: Vec<FunDeclId> = krate
        .fun_decls
        .iter()
        .filter(|decl| {
            matches!(&decl.src, FunSource::TraitImpl { trait_ref, .. } if is_pretty(krate, trait_ref.id))
                && matches!(decl.body, Body::Structured(_))
        })
        .map(|decl| decl.def_id)
        .collect();
    let mut seen: HashSet<FunDeclId> = todo.iter().copied().collect();
    let mut funs = vec![];
    let mut prims = HashSet::new();
    while let Some(id) = todo.pop() {
        let decl = &krate.fun_decls[id];
        let Body::Structured(body) = &decl.body else {
            unreachable!()
        };
        let mut ctx = BodyCtx::new(krate, decls, decl, &body.locals);
        let fun = ctx
            .lower_fun(decl, &body.body)
            .with_context(|| format!("in `{}`", decl.item_meta.name.with_ctx(&krate.into_fmt())))?;
        for callee in ctx.callees {
            if !matches!(krate.fun_decls[callee].body, Body::Structured(_)) {
                prims.insert(callee);
            } else if seen.insert(callee) {
                todo.push(callee);
            }
        }
        funs.push(fun);
    }
    funs.sort_by_key(|fun| fun.id);
    Ok((funs, prims))
}

/// What comes after a block that doesn't return.
enum Cont<'b> {
    /// These statements, then the continuation.
    Stmts(&'b [Statement], &'b Cont<'b>),
    /// A call to the join point of that name with the values of these locals.
    Join(String, Vec<LocalId>),
    /// The tuple of the values of these locals.
    Values(Vec<LocalId>),
    /// Nothing: the body of a function must return.
    None,
}

/// The translation of one function body.
struct BodyCtx<'a> {
    krate: &'a TranslatedCrate,
    decls: &'a ir::Decls<'a>,
    locals: &'a Locals,
    /// The value of each initialized local.
    values: HashMap<LocalId, ir::Expr>,
    /// The number of times each local is read.
    reads: HashMap<LocalId, usize>,
    /// The variables bound to the fields of the enum places being matched on.
    variant_fields: Vec<(Place, VariantId, FieldId, ir::Expr)>,
    /// The variable that holds the dictionary of each `Pretty` bound of the function.
    dicts: HashMap<TraitClauseId, String>,
    /// The values captured by the closure whose body this is.
    captures: Option<(TypeDeclId, Vec<ir::Expr>)>,
    /// The locals that hold `Try::branch(x)` for an option `x`, with the type of `x`.
    try_branches: HashMap<LocalId, TypeDeclId>,
    used_names: HashSet<String>,
    /// The functions this body calls.
    callees: Vec<FunDeclId>,
}

impl<'a> BodyCtx<'a> {
    fn new(
        krate: &'a TranslatedCrate,
        decls: &'a ir::Decls<'a>,
        decl: &'a FunDecl,
        locals: &'a Locals,
    ) -> Self {
        let mut ctx = BodyCtx {
            krate,
            decls,
            locals,
            values: HashMap::new(),
            reads: HashMap::new(),
            variant_fields: vec![],
            dicts: HashMap::new(),
            captures: None,
            try_branches: HashMap::new(),
            used_names: HashSet::new(),
            callees: vec![],
        };
        for clause in &decl.generics.trait_clauses {
            if is_pretty(krate, clause.trait_.skip_binder.id) {
                let name = ctx.fresh("dict");
                ctx.dicts.insert(clause.clause_id, name);
            }
        }
        ctx
    }

    fn fresh(&mut self, base: &str) -> String {
        let mut name = base.to_string();
        let mut i = 0;
        while !self.used_names.insert(name.clone()) {
            i += 1;
            name = format!("{base}{i}");
        }
        name
    }

    /// Bind the parameters to fresh variables; returns their names.
    fn bind_params(&mut self) -> Vec<String> {
        let mut names = vec![];
        for local in self
            .locals
            .locals
            .iter()
            .skip(1)
            .take(self.locals.arg_count)
        {
            let name = self.fresh(local.name.as_deref().unwrap_or("x"));
            self.values.insert(local.index, ir::Expr::Var(name.clone()));
            names.push(name);
            if is_writing_ctx(self.krate, &local.ty) {
                names.push(FORMATTER.to_string());
            }
        }
        names
    }

    fn lower_fun(&mut self, decl: &FunDecl, body: &Block) -> Result<ir::Fun> {
        let dicts = decl
            .generics
            .trait_clauses
            .iter()
            .filter_map(|clause| self.dicts.get(&clause.clause_id).cloned())
            .collect::<Vec<_>>();
        let params = self.bind_params();
        count_reads(body, &mut self.reads);
        let body = self.block(&body.statements, &Cont::None)?;
        Ok(ir::Fun {
            id: decl.def_id,
            params: dicts.into_iter().chain(params).collect(),
            body,
        })
    }

    fn block(&mut self, stmts: &[Statement], k: &Cont) -> Result<ir::Expr> {
        let Some((st, rest)) = stmts.split_first() else {
            return self.cont(k);
        };
        match &st.kind {
            StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::Borrowck(_)
            | StatementKind::Drop { .. }
            | StatementKind::DropEmptyBox { .. }
            | StatementKind::Assert { .. }
            | StatementKind::Nop => self.block(rest, k),
            StatementKind::Assign(place, rvalue) => {
                let value = self.rvalue(rvalue)?;
                self.assign(place, value, rest, k)
            }
            // A call that doesn't return panics.
            StatementKind::Call { dest, .. } if dest.ty().kind().is_never() => Ok(ir::Expr::Panic),
            StatementKind::Call { call, dest, .. } => {
                let value = match self.try_method(call) {
                    Some(method) => self.try_call(method, call, dest)?,
                    None => self.call(call)?,
                };
                self.assign(dest, value, rest, k)
            }
            StatementKind::Switch { data, branches } => {
                self.switch(data, branches, &Cont::Stmts(rest, k))
            }
            StatementKind::Return => self.local(LocalId::ZERO),
            StatementKind::Panic { .. }
            | StatementKind::UndefinedBehavior
            | StatementKind::UnwindTerminate(..)
            | StatementKind::UnwindResume => Ok(ir::Expr::Panic),
            StatementKind::SetDiscriminant(..)
            | StatementKind::InlineAsm { .. }
            | StatementKind::Loop(_)
            | StatementKind::Break(_)
            | StatementKind::Continue(_) => bail!("unsupported statement: {:?}", st.kind),
        }
    }

    fn cont(&mut self, k: &Cont) -> Result<ir::Expr> {
        match k {
            Cont::Stmts(stmts, k) => self.block(stmts, k),
            Cont::Join(name, vars) => {
                let args = if vars.is_empty() {
                    vec![ir::Expr::Literal(ir::Literal::Unit)]
                } else {
                    vars.iter()
                        .map(|&var| self.local(var))
                        .collect::<Result<_>>()?
                };
                Ok(ir::Expr::Call(ir::Callee::Var(name.clone()), args))
            }
            Cont::Values(vars) => {
                let mut values = vars
                    .iter()
                    .map(|&var| self.local(var))
                    .collect::<Result<Vec<_>>>()?;
                Ok(match values.len() {
                    0 => ir::Expr::Literal(ir::Literal::Unit),
                    1 => values.pop().unwrap(),
                    _ => ir::Expr::Tuple(values),
                })
            }
            Cont::None => bail!("the function doesn't return"),
        }
    }

    fn assign(
        &mut self,
        place: &Place,
        value: ir::Expr,
        rest: &[Statement],
        k: &Cont,
    ) -> Result<ir::Expr> {
        let Some(local) = place.as_local() else {
            bail!("assignment to a place that isn't a local")
        };
        let reads = self.reads.get(&local).copied().unwrap_or(0);
        let trivial = matches!(
            value,
            ir::Expr::Var(_) | ir::Expr::Literal(_) | ir::Expr::Fun(_)
        );
        if place.ty().is_unit() && !trivial {
            // The value writes, so it happens here.
            self.values
                .insert(local, ir::Expr::Literal(ir::Literal::Unit));
            let body = self.block(rest, k)?;
            Ok(ir::Expr::Let(
                ir::Pat::Literal(ir::Literal::Unit),
                Box::new(value),
                Box::new(body),
            ))
        } else if reads > 1 && !trivial {
            let name = self.fresh(self.locals.locals[local].name.as_deref().unwrap_or("x"));
            self.values.insert(local, ir::Expr::Var(name.clone()));
            let body = self.block(rest, k)?;
            Ok(ir::Expr::Let(
                ir::Pat::Var(name),
                Box::new(value),
                Box::new(body),
            ))
        } else {
            self.values.insert(local, value);
            self.block(rest, k)
        }
    }

    fn local(&self, local: LocalId) -> Result<ir::Expr> {
        self.values
            .get(&local)
            .cloned()
            .with_context(|| format!("uninitialized local `_{local}`"))
    }

    fn switch(
        &mut self,
        data: &SwitchData,
        branches: &IndexVec<BranchId, Block>,
        k: &Cont,
    ) -> Result<ir::Expr> {
        // The pattern of each branch.
        let mut pats: Vec<(ir::Pat, BranchId)> = vec![];
        let scrutinee = match &data.scrutinee {
            SwitchScrutinee::Discriminant(place) => {
                let Some(tref) = place.ty.as_adt() else {
                    bail!("discriminant of a non-ADT")
                };
                for (value, branch) in &data.branches {
                    let ConstantExprKind::Discriminant(_, variant) = value.kind() else {
                        bail!("unexpected discriminant {value:?}")
                    };
                    let variant_decl = match &self.krate.type_decls[tref.id].kind {
                        TypeDeclKind::Enum(variants) => &variants[*variant],
                        _ => bail!("discriminant of a non-enum"),
                    };
                    let mut fields = vec![];
                    for (field, f) in variant_decl.fields.iter_enumerated() {
                        let block = &branches[*branch];
                        let reads = |stmts: &[Statement]| {
                            reads_variant_field(stmts, place, *variant, field)
                        };
                        let read = reads(&block.statements)
                            || (falls_through(block) && cont_any(k, &reads));
                        let name =
                            self.variant_field_name(&block.statements, place, *variant, field, f);
                        // A boxed tuple is represented by its components.
                        let names = match ir::boxed_tuple(&f.ty) {
                            Some(tys) => tys.iter().map(|_| self.fresh(&name)).collect(),
                            None => vec![self.fresh(&name)],
                        };
                        fields.extend(names.iter().map(|name| match read {
                            true => ir::Pat::Var(name.clone()),
                            false => ir::Pat::Wildcard,
                        }));
                        if read {
                            let mut vars = names.into_iter().map(ir::Expr::Var).collect_vec();
                            let value = match ir::boxed_tuple(&f.ty) {
                                Some(_) => ir::Expr::Tuple(vars),
                                None => vars.pop().unwrap(),
                            };
                            self.variant_fields
                                .push((place.clone(), *variant, field, value));
                        }
                    }
                    let option = place
                        .as_local()
                        .and_then(|local| self.try_branches.get(&local).copied());
                    let pat = match option {
                        // `x?`: the match on `Try::branch(x)` is a match on the option `x`, whose
                        // `Break` branch holds `None`.
                        Some(option) if variant_decl.name == "Continue" => {
                            ir::Pat::Variant(option, self.variant_named(option, "Some"), fields)
                        }
                        Some(option) => {
                            let none = self.variant_named(option, "None");
                            for (p, v, _, value) in &mut self.variant_fields {
                                if p == place && v == variant {
                                    *value = ir::Expr::Adt(option, Some(none), vec![]);
                                }
                            }
                            ir::Pat::Variant(option, none, vec![])
                        }
                        None => ir::Pat::Variant(tref.id, *variant, fields),
                    };
                    pats.push((pat, *branch));
                }
                self.place(place)?
            }
            SwitchScrutinee::Value(op) => {
                for (value, branch) in &data.branches {
                    pats.push((ir::Pat::Literal(self.literal(value)?), *branch));
                }
                self.operand(op)?
            }
        };
        if let Some(fallback) = data.fallback {
            pats.push((ir::Pat::Wildcard, fallback));
        }

        let falling: Vec<BranchId> = branches
            .iter_enumerated()
            .filter(|(_, block)| falls_through(block))
            .map(|(id, _)| id)
            .collect();
        let saved = self.values.clone();
        let lower_arms = |this: &mut Self, k: &Cont| -> Result<Vec<(ir::Pat, ir::Expr)>> {
            pats.iter()
                .map(|(pat, branch)| {
                    this.values = saved.clone();
                    let body = this.block(&branches[*branch].statements, k)?;
                    Ok((pat.clone(), body))
                })
                .collect()
        };
        let mk_switch = |scrutinee: ir::Expr, arms: Vec<(ir::Pat, ir::Expr)>| match arms.as_slice()
        {
            [(ir::Pat::Literal(ir::Literal::Bool(true)), then), (_, els)]
            | [(ir::Pat::Literal(ir::Literal::Bool(false)), els), (_, then)] => ir::Expr::If(
                Box::new(scrutinee),
                Box::new(then.clone()),
                Box::new(els.clone()),
            ),
            _ => ir::Expr::Match(Box::new(scrutinee), arms),
        };
        if falling.len() <= 1 {
            let arms = lower_arms(self, k)?;
            return Ok(mk_switch(scrutinee, arms));
        }
        // The locals the continuation needs from the branches.
        let mut assigned = HashSet::new();
        for id in &falling {
            assigned_locals(&branches[*id], &mut assigned);
        }
        let mut read = HashSet::new();
        cont_reads(k, &mut read);
        let mut vars: Vec<LocalId> = assigned.intersection(&read).copied().collect();
        vars.sort();
        let names: Vec<String> = vars
            .iter()
            .map(|var| self.fresh(self.locals.locals[*var].name.as_deref().unwrap_or("x")))
            .collect();
        if !branches.iter().any(|b| b.statements.iter().any(returns)) {
            // No branch returns: they compute the values of `vars`.
            let arms = lower_arms(self, &Cont::Values(vars.clone()))?;
            self.values = saved;
            for (var, name) in vars.iter().zip(&names) {
                self.values.insert(*var, ir::Expr::Var(name.clone()));
            }
            let pat = match names.as_slice() {
                [] => ir::Pat::Wildcard,
                [name] => ir::Pat::Var(name.clone()),
                _ => ir::Pat::Tuple(names.iter().cloned().map(ir::Pat::Var).collect()),
            };
            let switch = mk_switch(scrutinee, arms);
            // The continuation may only return the values.
            if let Cont::Stmts([], Cont::Values(values)) = k
                && *values == vars
            {
                return Ok(switch);
            }
            let rest = self.cont(k)?;
            Ok(ir::Expr::Let(pat, Box::new(switch), Box::new(rest)))
        } else {
            // Some branches return: the others call a join point.
            let join = self.fresh("k");
            let arms = lower_arms(self, &Cont::Join(join.clone(), vars.clone()))?;
            self.values = saved;
            for (var, name) in vars.iter().zip(&names) {
                self.values.insert(*var, ir::Expr::Var(name.clone()));
            }
            let rest = self.cont(k)?;
            let params = if names.is_empty() {
                vec!["()".to_string()]
            } else {
                names
            };
            Ok(ir::Expr::Let(
                ir::Pat::Var(join),
                Box::new(ir::Expr::Lambda(params, Box::new(rest))),
                Box::new(mk_switch(scrutinee, arms)),
            ))
        }
    }

    /// A name for the variable bound to this field of this variant of the place: the name of a
    /// local the statements assign it to, or the name of the field.
    fn variant_field_name(
        &self,
        stmts: &[Statement],
        place: &Place,
        variant: VariantId,
        field: FieldId,
        decl: &Field,
    ) -> String {
        for st in stmts {
            if let StatementKind::Assign(dest, rvalue) = &st.kind
                && let Some(local) = dest.as_local()
                && let Some(name) = &self.locals.locals[local].name
                && let Rvalue::Ref { place: p, .. }
                | Rvalue::Use(Operand::Copy(p, _) | Operand::Move(p) | Operand::Read(p), _) =
                    rvalue.as_ref()
                && is_variant_field(p, place, variant, field)
            {
                return name.clone();
            }
        }
        if decl.is_positional {
            "x".to_string()
        } else {
            decl.name.clone()
        }
    }

    fn rvalue(&mut self, rvalue: &Rvalue) -> Result<ir::Expr> {
        Ok(match rvalue {
            Rvalue::Use(op, _) => self.operand(op)?,
            Rvalue::Ref { place, .. } | Rvalue::RawPtr { place, .. } => self.place(place)?,
            Rvalue::BinaryOp(op, a, b) => {
                ir::Expr::BinOp(*op, Box::new(self.operand(a)?), Box::new(self.operand(b)?))
            }
            Rvalue::UnaryOp(UnOp::Not, op) => ir::Expr::Not(Box::new(self.operand(op)?)),
            // Arrays and slices are both lists.
            Rvalue::UnaryOp(
                UnOp::Cast(
                    CastKind::Scalar(_)
                    | CastKind::FnDefToFnPtr
                    | CastKind::Unsize(_, UnsizingMetadata::Length(_), _),
                ),
                op,
            ) => self.operand(op)?,
            Rvalue::Aggregate(AggregateKind::Adt(tref, variant, None), ops) => {
                let ops = ops
                    .iter()
                    .map(|op| self.operand(op))
                    .collect::<Result<Vec<_>>>()?;
                if tref.is_tuple() {
                    if ops.is_empty() {
                        ir::Expr::Literal(ir::Literal::Unit)
                    } else {
                        ir::Expr::Tuple(ops)
                    }
                } else if let TypeSource::Closure { info } = &self.krate.type_decls[tref.id].src {
                    self.closure(tref.id, info, ops)?
                } else {
                    ir::Expr::Adt(tref.id, *variant, ops)
                }
            }
            // The discriminant of an enum value is a match on its variant.
            Rvalue::Discriminant(place) => {
                let Some(tref) = place.ty.as_adt() else {
                    bail!("discriminant of a non-ADT")
                };
                let TypeDeclKind::Enum(variants) = &self.krate.type_decls[tref.id].kind else {
                    bail!("discriminant of a non-enum")
                };
                let arms = variants
                    .iter_enumerated()
                    .map(|(id, variant)| {
                        let discriminant = match variant.discriminant {
                            IntegerValue::Signed(_, v) => v,
                            IntegerValue::Unsigned(_, v) => i128::try_from(v)?,
                        };
                        let fields = vec![ir::Pat::Wildcard; variant.fields.len()];
                        Ok((
                            ir::Pat::Variant(tref.id, id, fields),
                            ir::Expr::Literal(ir::Literal::Int(discriminant)),
                        ))
                    })
                    .collect::<Result<_>>()?;
                ir::Expr::Match(Box::new(self.place(place)?), arms)
            }
            Rvalue::Aggregate(AggregateKind::Array(..), ops) => ir::Expr::List(
                ops.iter()
                    .map(|op| self.operand(op))
                    .collect::<Result<_>>()?,
            ),
            _ => bail!("unsupported rvalue: {rvalue:?}"),
        })
    }

    /// A closure, as a function that takes the closure's arguments.
    fn closure(
        &mut self,
        id: TypeDeclId,
        info: &ClosureInfo,
        captures: Vec<ir::Expr>,
    ) -> Result<ir::Expr> {
        let decl = &self.krate.fun_decls[info.closure_body.id];
        let Body::Structured(body) = &decl.body else {
            bail!("closure without a body")
        };
        let mut ctx = BodyCtx::new(self.krate, self.decls, decl, &body.locals);
        ctx.dicts = self.dicts.clone();
        ctx.used_names = self.used_names.clone();
        ctx.captures = Some((id, captures));
        // The first parameter is the closure itself, the second the tuple of its arguments.
        if ctx.bind_params().len() != 2 {
            bail!("unexpected closure signature")
        }
        let tupled = LocalId::new(2);
        let arity = match body.locals[tupled].ty.as_adt() {
            Some(tref) if tref.is_tuple() => tref.generics.types.len(),
            _ => bail!("unexpected closure arguments"),
        };
        let arg_tys = body.locals[tupled]
            .ty
            .as_adt()
            .unwrap()
            .generics
            .types
            .clone();
        let args = (0..arity)
            .map(|i| {
                // The name of the local the body moves the argument to.
                let name = body.body.statements.iter().find_map(|st| {
                    if let StatementKind::Assign(dest, rvalue) = &st.kind
                        && let Rvalue::Use(Operand::Move(arg), _) = rvalue.as_ref()
                        && let PlaceKind::Projection(proj) = &arg.kind
                        && let (base, ProjectionElem::Field(None, field)) = proj.as_ref()
                        && base.as_local() == Some(tupled)
                        && field.index() == i
                    {
                        body.locals[dest.as_local()?].name.clone()
                    } else {
                        None
                    }
                });
                ctx.fresh(name.as_deref().unwrap_or("x"))
            })
            .collect::<Vec<_>>();
        ctx.values.insert(
            tupled,
            ir::Expr::Tuple(args.iter().cloned().map(ir::Expr::Var).collect()),
        );
        let params = if args.is_empty() {
            vec!["()".to_string()]
        } else {
            let mut params = vec![];
            for (arg, ty) in args.into_iter().zip(&arg_tys) {
                params.push(arg);
                if is_writing_ctx(self.krate, ty) {
                    params.push(FORMATTER.to_string());
                }
            }
            params
        };
        count_reads(&body.body, &mut ctx.reads);
        let lowered = ctx.block(&body.body.statements, &Cont::None)?;
        self.used_names = ctx.used_names;
        self.callees.extend(ctx.callees);
        Ok(ir::Expr::Lambda(params, Box::new(lowered)))
    }

    fn call(&mut self, call: &Call) -> Result<ir::Expr> {
        let FnOperand::Regular(fn_ptr) = &call.func else {
            bail!("call through a function pointer")
        };
        let mut args = vec![];
        for op in &call.args {
            args.push(self.operand(op)?);
            if is_writing_ctx(self.krate, op.ty()) {
                args.push(ir::Expr::Var(FORMATTER.to_string()));
            }
        }
        // A call to a closure takes the tuple of its arguments.
        let is_closure_call = match fn_ptr.kind.as_ref() {
            FnPtrKind::Trait(tref, _) => {
                matches!(tref.kind, TraitRefKind::Clause(..))
                    && is_fn_trait(self.krate, tref.trait_id())
            }
            FnPtrKind::Fun(id) => matches!(&self.krate.fun_decls[*id].src,
                FunSource::TraitImpl { trait_ref, .. } if is_fn_trait(self.krate, trait_ref.id)),
        };
        if is_closure_call {
            let (Some(tuple), Some(f)) = (args.pop(), args.pop()) else {
                bail!("unsupported closure call")
            };
            let tys = &call.args[1].ty().as_adt().unwrap().generics.types;
            let tuple = match tuple {
                ir::Expr::Tuple(args) => args,
                arg if tys.len() == 1 => vec![arg],
                tuple => (0..tys.len())
                    .map(|i| ir::Expr::TupleField(Box::new(tuple.clone()), i, tys.len()))
                    .collect(),
            };
            let mut args = vec![];
            for (arg, ty) in tuple.into_iter().zip(tys) {
                args.push(arg);
                if is_writing_ctx(self.krate, ty) {
                    args.push(ir::Expr::Var(FORMATTER.to_string()));
                }
            }
            return Ok(match f {
                ir::Expr::Var(f) => ir::Expr::Call(ir::Callee::Var(f), args),
                // A closure used once is inlined.
                f => {
                    let name = self.fresh("f");
                    let call = ir::Expr::Call(ir::Callee::Var(name.clone()), args);
                    ir::Expr::Let(ir::Pat::Var(name), Box::new(f), Box::new(call))
                }
            });
        }
        let callee = self.callee(fn_ptr)?;
        if let ir::Callee::Fun(id, _) = &callee {
            if self.is_identity(*id) {
                return Ok(args.into_iter().next().unwrap());
            }
            // The printers used as arguments of `pretty!` have already written.
            if let FunSource::TraitImpl { impl_ref, .. } = &self.krate.fun_decls[*id].src {
                let timpl = &self.krate.trait_impls[impl_ref.id];
                if is_pretty(self.krate, timpl.impl_trait.id)
                    && timpl.impl_trait.generics.types[0].is_unit()
                {
                    return Ok(ir::Expr::Literal(ir::Literal::Unit));
                }
            }
            // Equality is structural.
            if let FunSource::TraitImpl {
                trait_ref, item_id, ..
            } = &self.krate.fun_decls[*id].src
                && self.krate.item_name(trait_ref.id).debug_repr(self.krate)
                    == "core::cmp::PartialEq"
                && let [a, b] = args.as_slice()
            {
                let op = match self.krate.trait_decls[trait_ref.id].methods[*item_id]
                    .skip_binder
                    .name
                    .0
                    .as_str()
                {
                    "eq" => BinOp::Eq,
                    "ne" => BinOp::Ne,
                    name => bail!("unsupported comparison: {name}"),
                };
                return Ok(ir::Expr::BinOp(
                    op,
                    Box::new(a.clone()),
                    Box::new(b.clone()),
                ));
            }
            self.callees.push(*id);
        }
        Ok(ir::Expr::Call(callee, args))
    }

    /// The method of `Try` or `FromResidual` this calls, if any.
    fn try_method(&self, call: &Call) -> Option<&'a str> {
        let FnOperand::Regular(fn_ptr) = &call.func else {
            return None;
        };
        let (trait_id, method) = match fn_ptr.kind.as_ref() {
            FnPtrKind::Trait(tref, method) => (tref.trait_id(), *method),
            FnPtrKind::Fun(id) => match &self.krate.fun_decls[*id].src {
                FunSource::TraitImpl {
                    trait_ref, item_id, ..
                } => (trait_ref.id, *item_id),
                _ => return None,
            },
        };
        let name = self.krate.item_name(trait_id).debug_repr(self.krate);
        if name == "core::ops::try_trait::Try" || name == "core::ops::try_trait::FromResidual" {
            Some(
                self.krate.trait_decls[trait_id].methods[method]
                    .skip_binder
                    .name
                    .0
                    .as_str(),
            )
        } else {
            None
        }
    }

    /// `x?` on an option `x`: `Try::branch(x)` stands for `x`, and `FromResidual::from_residual`
    /// for `None`.
    fn try_call(&mut self, method: &str, call: &Call, dest: &Place) -> Result<ir::Expr> {
        let option = |ty: &Ty| match ty.as_adt() {
            Some(tref)
                if self.krate.item_name(tref.id).debug_repr(self.krate)
                    == "core::option::Option" =>
            {
                Ok(tref.id)
            }
            _ => bail!("`?` on a value that isn't an option"),
        };
        match method {
            "branch" => {
                let option = option(call.args[0].ty())?;
                let Some(local) = dest.as_local() else {
                    bail!("`Try::branch` into a place that isn't a local")
                };
                self.try_branches.insert(local, option);
                self.operand(&call.args[0])
            }
            "from_residual" => {
                let option = option(dest.ty())?;
                let none = self.variant_named(option, "None");
                Ok(ir::Expr::Adt(option, Some(none), vec![]))
            }
            _ => bail!("unsupported method of `Try`: {method}"),
        }
    }

    /// The variant of an enum with this name.
    fn variant_named(&self, id: TypeDeclId, name: &str) -> VariantId {
        let TypeDeclKind::Enum(variants) = &self.krate.type_decls[id].kind else {
            panic!("not an enum")
        };
        variants
            .iter_enumerated()
            .find(|(_, variant)| variant.name == name)
            .unwrap()
            .0
    }

    /// Whether this is `Box::new` or the method of an implementation of `Deref` or `Clone`, which
    /// are the identity on the IR.
    fn is_identity(&self, id: FunDeclId) -> bool {
        let decl = &self.krate.fun_decls[id];
        match &decl.src {
            FunSource::TraitImpl { trait_ref, .. } => {
                let name = self.krate.item_name(trait_ref.id).debug_repr(self.krate);
                name == "core::ops::deref::Deref" || name == "core::clone::Clone"
            }
            _ => decl.item_meta.name.short_str() == Some("new") && decl.signature.output.is_box(),
        }
    }

    fn callee(&mut self, fn_ptr: &FnPtr) -> Result<ir::Callee> {
        let callee = match fn_ptr.kind.as_ref() {
            FnPtrKind::Fun(id) => {
                let decl = &self.krate.fun_decls[*id];
                let dicts =
                    self.dicts_for(&decl.generics, &fn_ptr.generics, Some(&decl.signature))?;
                ir::Callee::Fun(*id, dicts)
            }
            FnPtrKind::Trait(tref, method) => match &tref.kind {
                TraitRefKind::TraitImpl(impl_ref) => {
                    let id = self.impl_method(impl_ref.id, *method)?;
                    let impl_decl = &self.krate.trait_impls[impl_ref.id];
                    let dicts = self.dicts_for(&impl_decl.generics, &impl_ref.generics, None)?;
                    ir::Callee::Fun(id, dicts)
                }
                TraitRefKind::Clause(
                    DeBruijnVar::Free(clause) | DeBruijnVar::Bound(_, clause),
                    _,
                ) => {
                    let Some(dict) = self.dicts.get(clause) else {
                        bail!("call through a non-`Pretty` bound")
                    };
                    ir::Callee::Var(dict.clone())
                }
                kind => bail!("unsupported trait method call: {kind:?}"),
            },
        };
        Ok(callee)
    }

    /// The function that implements this method in this impl.
    fn impl_method(&self, impl_id: TraitImplId, method: TraitMethodId) -> Result<FunDeclId> {
        let impl_decl = &self.krate.trait_impls[impl_id];
        if let Some(binder) = impl_decl.methods.get(method) {
            return Ok(binder.skip_binder.id);
        }
        let trait_decl = &self.krate.trait_decls[impl_decl.impl_trait.id];
        trait_decl
            .methods
            .get(method)
            .and_then(|binder| binder.skip_binder.default.as_ref())
            .map(|fref| fref.id)
            .context("missing method")
    }

    /// The dictionaries for the `Pretty` bounds of an item, given its arguments, and for the
    /// `Idx` bounds of the id types that the representation of its signature mentions.
    fn dicts_for(
        &mut self,
        params: &GenericParams,
        args: &GenericArgs,
        sig: Option<&FunSig>,
    ) -> Result<Vec<ir::Dict>> {
        let mut dicts = vec![];
        for clause in &params.trait_clauses {
            let pred = &clause.trait_.skip_binder;
            if is_pretty(self.krate, pred.id) {
                dicts.push(self.dict(&args.trait_refs[clause.clause_id].0.skip_binder)?);
            } else if is_idx(self.krate, pred.id)
                && let TyKind::TypeVar(DeBruijnVar::Free(var) | DeBruijnVar::Bound(_, var)) =
                    pred.generics.types[0].kind()
                && let Some(sig) = sig
                && sig
                    .inputs
                    .iter()
                    .chain([&sig.output])
                    .any(|ty| self.decls.represents_type_var(ty, *var))
            {
                let Some(tref) = args.types[*var].as_adt() else {
                    bail!("`Idx` bound on a non-id type")
                };
                dicts.push(ir::Dict::Idx(tref.id));
            }
        }
        Ok(dicts)
    }

    fn dict(&mut self, tref: &TraitRef) -> Result<ir::Dict> {
        Ok(match &tref.kind {
            TraitRefKind::TraitImpl(impl_ref) => {
                let impl_decl = &self.krate.trait_impls[impl_ref.id];
                let method = impl_decl
                    .methods
                    .iter_enumerated()
                    .next()
                    .context("`Pretty` impl without a method")?
                    .0;
                let id = self.impl_method(impl_ref.id, method)?;
                self.callees.push(id);
                let dicts = self.dicts_for(&impl_decl.generics, &impl_ref.generics, None)?;
                ir::Dict::Impl(id, dicts)
            }
            TraitRefKind::Clause(DeBruijnVar::Free(clause) | DeBruijnVar::Bound(_, clause), _) => {
                ir::Dict::Var(self.dicts[clause].clone())
            }
            kind => bail!("unsupported `Pretty` proof: {kind:?}"),
        })
    }

    fn operand(&mut self, op: &Operand) -> Result<ir::Expr> {
        match op {
            Operand::Copy(place, _) | Operand::Read(place) | Operand::Move(place) => {
                self.place(place)
            }
            Operand::Const(c) => self.constant(c),
        }
    }

    fn literal(&self, c: &ConstantExpr) -> Result<ir::Literal> {
        Ok(match c.kind() {
            ConstantExprKind::Bool(b) => ir::Literal::Bool(*b),
            ConstantExprKind::Integer(IntegerValue::Signed(IntTy::I128, v)) => {
                ir::Literal::BigInt(v.to_string())
            }
            ConstantExprKind::Integer(IntegerValue::Unsigned(UIntTy::U128, v)) => {
                ir::Literal::BigInt(v.to_string())
            }
            ConstantExprKind::Integer(IntegerValue::Signed(_, v)) => ir::Literal::Int(*v),
            ConstantExprKind::Integer(IntegerValue::Unsigned(_, v)) => {
                ir::Literal::Int(i128::try_from(*v)?)
            }
            ConstantExprKind::Char(c) => ir::Literal::Char(*c),
            ConstantExprKind::Str(s) => ir::Literal::Str(s.clone()),
            kind => bail!("unsupported literal: {kind:?}"),
        })
    }

    fn constant(&mut self, c: &ConstantExpr) -> Result<ir::Expr> {
        Ok(match c.kind() {
            ConstantExprKind::FnDef(fn_ptr) | ConstantExprKind::FnPtr(fn_ptr) => {
                let callee = self.callee(fn_ptr)?;
                if let ir::Callee::Fun(id, _) = &callee {
                    self.callees.push(*id);
                }
                ir::Expr::Fun(callee)
            }
            ConstantExprKind::Cast(c, _) => self.constant(c)?,
            // The initializer of a global.
            ConstantExprKind::Call(fn_ptr, args)
                if args.is_empty()
                    && let FnPtrKind::Fun(id) = fn_ptr.kind.as_ref()
                    && let decl = &self.krate.fun_decls[*id]
                    && let FunSource::GlobalInitializer(_) = decl.src
                    && let Body::Structured(body) = &decl.body =>
            {
                let mut ctx = BodyCtx::new(self.krate, self.decls, decl, &body.locals);
                ctx.used_names = self.used_names.clone();
                count_reads(&body.body, &mut ctx.reads);
                let value = ctx.block(&body.body.statements, &Cont::None)?;
                self.used_names = ctx.used_names;
                self.callees.extend(ctx.callees);
                value
            }
            ConstantExprKind::Global(gref) => {
                let value = &self.krate.global_decls[gref.id].value;
                self.constant(value)?
            }
            ConstantExprKind::Ref(place, _) => self.global_place(place)?,
            ConstantExprKind::Adt(variant, fields) => {
                let fields = fields
                    .iter()
                    .map(|c| self.constant(c))
                    .collect::<Result<Vec<_>>>()?;
                match c.ty().as_adt() {
                    Some(tref) if tref.is_tuple() && fields.is_empty() => {
                        ir::Expr::Literal(ir::Literal::Unit)
                    }
                    Some(tref) => ir::Expr::Adt(tref.id, *variant, fields),
                    None => bail!("unsupported constant: {c:?}"),
                }
            }
            _ => ir::Expr::Literal(self.literal(c)?),
        })
    }

    fn global_place(&mut self, place: &GlobalPlace) -> Result<ir::Expr> {
        match &place.kind {
            GlobalPlaceKind::Global(GlobalProvenance::Global(gref)) => {
                let value = &self.krate.global_decls[gref.id].value;
                self.constant(value)
            }
            GlobalPlaceKind::Value(c) => self.constant(c),
            kind => bail!("unsupported global place: {kind:?}"),
        }
    }

    fn place(&mut self, place: &Place) -> Result<ir::Expr> {
        Ok(match &place.kind {
            PlaceKind::Local(local) => self.local(*local)?,
            PlaceKind::Global(gref) => {
                let value = &self.krate.global_decls[gref.id].value;
                self.constant(value)?
            }
            PlaceKind::Projection(proj) => {
                let (base, elem) = proj.as_ref();
                match elem {
                    ProjectionElem::Deref => self.place(base)?,
                    ProjectionElem::Field(Some(variant), field) => {
                        let Some((.., value)) = self
                            .variant_fields
                            .iter()
                            .rfind(|(p, v, f, _)| p == base && v == variant && f == field)
                        else {
                            bail!("field of a variant outside of a match on it")
                        };
                        value.clone()
                    }
                    ProjectionElem::Field(None, field) => {
                        let Some(tref) = base.ty.as_adt() else {
                            bail!("field of a non-ADT")
                        };
                        let base = self.place(base)?;
                        if tref.is_tuple() {
                            match base {
                                ir::Expr::Tuple(mut fields) => fields.swap_remove(field.index()),
                                base => ir::Expr::TupleField(
                                    Box::new(base),
                                    tref.generics.types.len(),
                                    field.index(),
                                ),
                            }
                        } else if let Some((id, captures)) = &self.captures
                            && *id == tref.id
                        {
                            captures[field.index()].clone()
                        } else {
                            match self.decls.decls.get(&tref.id).map(|decl| &decl.kind) {
                                Some(ir::DeclKind::Struct(_)) => {
                                    ir::Expr::Field(Box::new(base), tref.id, *field)
                                }
                                Some(ir::DeclKind::Alias(_)) => base,
                                _ => bail!("unsupported field access: {place:?}"),
                            }
                        }
                    }
                    _ => bail!("unsupported projection: {elem:?}"),
                }
            }
        })
    }
}

/// Whether control can reach the end of the block.
fn falls_through(block: &Block) -> bool {
    match block.statements.last().map(|st| &st.kind) {
        Some(
            StatementKind::Return
            | StatementKind::Panic { .. }
            | StatementKind::UndefinedBehavior
            | StatementKind::UnwindTerminate(..)
            | StatementKind::UnwindResume,
        ) => false,
        Some(StatementKind::Switch { branches, .. }) => branches.iter().any(falls_through),
        _ => true,
    }
}

/// Whether the statements read that field of that variant of the place.
fn reads_variant_field(
    stmts: &[Statement],
    place: &Place,
    variant: VariantId,
    field: FieldId,
) -> bool {
    let mut found = false;
    for st in stmts {
        st.dyn_visit(|p: &Place| found |= is_variant_field(p, place, variant, field));
    }
    found
}

/// Whether `p` is that field of that variant of the place.
fn is_variant_field(p: &Place, place: &Place, variant: VariantId, field: FieldId) -> bool {
    if let PlaceKind::Projection(proj) = &p.kind
        && let (base, ProjectionElem::Field(Some(v), f)) = proj.as_ref()
    {
        base == place && *v == variant && *f == field
    } else {
        false
    }
}

/// Whether `pred` holds for some statements of the continuation.
fn cont_any(k: &Cont, pred: &impl Fn(&[Statement]) -> bool) -> bool {
    match k {
        Cont::Stmts(stmts, k) => pred(stmts) || cont_any(k, pred),
        Cont::Join(..) | Cont::Values(_) | Cont::None => false,
    }
}

/// The locals assigned on the paths that reach the end of the block.
fn assigned_locals(block: &Block, locals: &mut HashSet<LocalId>) {
    for st in &block.statements {
        match &st.kind {
            StatementKind::Assign(place, _) => locals.extend(place.as_local()),
            StatementKind::Call { dest, .. } => locals.extend(dest.as_local()),
            StatementKind::Switch { branches, .. } => {
                for branch in branches.iter().filter(|b| falls_through(b)) {
                    assigned_locals(branch, locals);
                }
            }
            _ => {}
        }
    }
}

/// The locals the continuation may read.
fn cont_reads(k: &Cont, locals: &mut HashSet<LocalId>) {
    match k {
        Cont::Stmts(stmts, k) => {
            for st in stmts.iter() {
                visit_reads(st, &mut |local| {
                    locals.insert(local);
                });
                if returns(st) {
                    locals.insert(LocalId::ZERO);
                }
            }
            cont_reads(k, locals)
        }
        Cont::Join(_, vars) | Cont::Values(vars) => locals.extend(vars),
        Cont::None => {}
    }
}

/// Whether the statement contains a `return`.
fn returns(st: &Statement) -> bool {
    let mut found = false;
    st.dyn_visit(|st: &Statement| found |= matches!(st.kind, StatementKind::Return));
    found
}

/// Call `f` on each read of a local in the statement, except the read of the return value by
/// `return`.
fn visit_reads(st: &Statement, f: &mut impl FnMut(LocalId)) {
    st.dyn_visit(|st: &Statement| match &st.kind {
        StatementKind::Assign(_, rvalue) => match rvalue.as_ref() {
            // The metadata of a reference is that of the place, which we don't represent.
            Rvalue::Ref { place, .. } | Rvalue::RawPtr { place, .. } => {
                place.dyn_visit(|local: &LocalId| f(*local))
            }
            rvalue => rvalue.dyn_visit(|local: &LocalId| f(*local)),
        },
        StatementKind::Call { call, .. } => call.dyn_visit(|local: &LocalId| f(*local)),
        StatementKind::Switch { data, .. } => data.scrutinee.dyn_visit(|local: &LocalId| f(*local)),
        _ => {}
    });
}

/// Count the reads of each local in the block.
fn count_reads(block: &Block, reads: &mut HashMap<LocalId, usize>) {
    for st in &block.statements {
        visit_reads(st, &mut |local| *reads.entry(local).or_default() += 1);
    }
}
