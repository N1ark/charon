//! Translate the bodies of the pretty-printer's functions to the IR.
use anyhow::{Context, Result, bail};
use charon_lib::ast::*;
use charon_lib::formatter::IntoFormatter;
use charon_lib::llbc_ast::{Block, Statement, StatementKind};
use charon_lib::name_matcher::Pattern;
use charon_lib::pretty::Pretty;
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
    "charon_lib::ast::bodies::asm::_::index",
    "charon_lib::ast::bodies::_::new",
    "charon_lib::ast::bodies::unstructured::_::index",
    "charon_lib::ast::bodies::values::_::kind",
    "charon_lib::ast::bodies::values::_::to_bits",
    "charon_lib::ast::bodies::values::_::ty",
    "charon_lib::ast::items::item_ids::_::index",
    "charon_lib::ast::items::layout::_::kind",
    "charon_lib::ast::items::layout_guarantees::_::kind",
    "charon_lib::ast::items::type_decl::_::new",
    "charon_lib::ast::krate::_::get_item",
    "charon_lib::ast::krate::_::item_short_name",
    "charon_lib::ast::meta::names::_::elems",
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
    "charon_lib::transform::add_missing_info::reorder_decls::_::get_ids",
];

/// The library items the pretty-printer translates like its own.
pub const PRINTER_LIBRARY_ITEMS: &[&str] = &[
    "core::bool::_::then_some",
    "core::option::_::and_then",
    "core::option::_::copied",
    "core::option::_::map",
    "core::option::_::or",
    "core::option::_::unwrap",
    "core::option::_::unwrap_or",
];

/// The library functions the pretty-printer uses that the IR can't express.
#[rustfmt::skip]
const PRINTER_LIST_FUNS: &[(&str, ir::LibFun)] = &[
    ("alloc::vec::_::len", ir::LibFun::ListLen),
    ("charon_lib::ids::index_map::_::get", ir::LibFun::IndexMapGet),
    ("charon_lib::ids::index_map::_::is_empty", ir::LibFun::IndexMapIsEmpty),
    ("charon_lib::ids::index_map::_::iter", ir::LibFun::IndexMapValues),
    ("charon_lib::ids::index_map::_::iter_enumerated", ir::LibFun::IndexMapBindings),
    ("charon_lib::ids::index_map::_::iter_indexed", ir::LibFun::IndexMapBindings),
    ("charon_lib::ids::index_vec::_::index", ir::LibFun::IndexVecNth),
    ("core::iter::sources::repeat_n::repeat_n", ir::LibFun::ListRepeat),
    ("core::iter::traits::iterator::Iterator::any", ir::LibFun::ListAny),
    ("core::iter::traits::iterator::Iterator::enumerate", ir::LibFun::ListEnumerate),
    ("core::iter::traits::iterator::Iterator::filter", ir::LibFun::ListFilter),
    ("core::iter::traits::iterator::Iterator::find", ir::LibFun::ListFind),
    ("core::iter::traits::iterator::Iterator::find_map", ir::LibFun::ListFindMap),
    ("core::iter::traits::iterator::Iterator::map", ir::LibFun::ListMap),
    ("core::iter::traits::iterator::Iterator::skip", ir::LibFun::ListSkip),
    ("core::iter::traits::iterator::Iterator::take", ir::LibFun::ListTake),
    ("core::iter::traits::iterator::Iterator::zip", ir::LibFun::ListZip),
    ("index_vec::_::get", ir::LibFun::IndexVecGet),
    ("index_vec::idxslice::_::iter_enumerated", ir::LibFun::IndexVecEnumerate),
    ("index_vec::idxslice::_::len", ir::LibFun::ListLen),
    ("indexmap::map::_::get", ir::LibFun::PairsGet),
    ("indexmap::map::_::len", ir::LibFun::ListLen),
];

/// The implementation of a library function in the IR.
type IrFun = fn(&mut BodyCtx) -> ir::Expr;

/// The library functions the pretty-printer uses that the IR can express.
#[rustfmt::skip]
const PRINTER_IR_FUNS: &[(&str, IrFun)] = &[
    ("alloc::vec::_::is_empty", |c| c.list_is_empty()),
    // Names are lists in the targets.
    ("charon_lib::ast::meta::names::_::elems", |c| c.identity()),
    // Equality is structural.
    ("core::cmp::PartialEq::eq", |c| c.bin_op(BinOp::Eq)),
    ("core::cmp::PartialEq::ne", |c| c.bin_op(BinOp::Ne)),
    ("core::option::_::as_deref", |c| c.identity()),
    ("core::option::_::is_none", |c| c.option_is(false)),
    ("core::option::_::is_some", |c| c.option_is(true)),
    ("core::option::_::iter", |c| c.option_iter()),
    ("core::slice::_::iter", |c| c.identity()),
    ("index_vec::idxslice::_::is_empty", |c| c.list_is_empty()),
    ("index_vec::idxslice::_::iter", |c| c.identity()),
    ("indexmap::map::_::iter", |c| c.identity()),
    ("indexmap::map::_::values", |c| c.pairs_values()),
    ("itertools::Itertools::collect_vec", |c| c.identity()),
    ("nonmax::_::get", |c| c.identity()),
    ("thin_vec::_::is_empty", |c| c.list_is_empty()),
];

/// The value of the first pattern of `table` that matches this function, if any. The methods of
/// trait impls also match the methods of the trait.
fn find_lib_fun<T: Copy>(krate: &TranslatedCrate, id: FunDeclId, table: &[(&str, T)]) -> Option<T> {
    let decl = &krate.fun_decls[id];
    let mut names = vec![decl.item_meta.name.clone()];
    if let FunSource::TraitImpl {
        trait_ref, item_id, ..
    } = &decl.src
    {
        let method = &krate.trait_decls[trait_ref.id].methods[*item_id].skip_binder;
        let mut name = krate.item_name(trait_ref.id).clone();
        name.push(PathElem::Ident(method.name.0, Disambiguator::ZERO));
        names.push(name);
    }
    let (_, f) = table.iter().find(|(pat, _)| {
        let pat = Pattern::parse(pat).unwrap();
        names.iter().any(|name| pat.matches(krate, name))
    })?;
    Some(*f)
}

/// What the lowering needs to know about the target language.
pub trait Target {
    /// The names the variables can't take.
    fn reserved(&self) -> Vec<&'static str>;
    /// The implementation of a library function, given the id type of its `Idx` clause, if any.
    fn lib(&self, names: &mut Names, f: ir::LibFun, idx: Option<TypeDeclId>) -> ir::Expr;
}

/// The names of the variables of a function, which are all distinct.
#[derive(Default)]
pub struct Names(HashSet<String>);

impl Names {
    pub fn fresh(&mut self, base: &str) -> String {
        let mut name = base.to_string();
        let mut i = 0;
        while !self.0.insert(name.clone()) {
            i += 1;
            name = format!("{base}{i}");
        }
        name
    }

    /// A lambda whose parameters have fresh names based on `names`.
    pub fn lam<const N: usize>(
        &mut self,
        names: [&str; N],
        body: impl FnOnce(&mut Self, [ir::Expr; N]) -> ir::Expr,
    ) -> ir::Expr {
        let names = names.map(|name| self.fresh(name));
        let body = body(self, names.clone().map(ir::Expr::Var));
        ir::Expr::lambda(names.into(), body)
    }
}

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
    target: &dyn Target,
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
        let mut ctx = BodyCtx::new(krate, decls, target, &body.locals);
        ctx.names = Names(target.reserved().into_iter().map(String::from).collect());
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
    target: &'a dyn Target,
    locals: &'a Locals,
    /// The value of each initialized local.
    values: HashMap<LocalId, ir::Expr>,
    /// The number of times each local is read.
    reads: HashMap<LocalId, usize>,
    /// The variables bound to the fields of the enum places being matched on.
    variant_fields: Vec<(Place, VariantId, FieldId, ir::Expr)>,
    /// The variable bound to the `pretty` method for each `Pretty` clause of the function.
    clauses: HashMap<TraitClauseId, String>,
    /// The values captured by the closure whose body this is.
    captures: Option<(TypeDeclId, Vec<ir::Expr>)>,
    names: Names,
    /// The functions this body calls.
    callees: Vec<FunDeclId>,
}

impl<'a> BodyCtx<'a> {
    fn new(
        krate: &'a TranslatedCrate,
        decls: &'a ir::Decls<'a>,
        target: &'a dyn Target,
        locals: &'a Locals,
    ) -> Self {
        BodyCtx {
            krate,
            decls,
            target,
            locals,
            values: HashMap::new(),
            reads: HashMap::new(),
            variant_fields: vec![],
            clauses: HashMap::new(),
            captures: None,
            names: Names::default(),
            callees: vec![],
        }
    }

    fn fresh(&mut self, base: &str) -> String {
        self.names.fresh(base)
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
        }
        names
    }

    fn lower_fun(&mut self, decl: &FunDecl, body: &Block) -> Result<ir::Fun> {
        let mut params = vec![];
        for clause in &decl.generics.trait_clauses {
            if is_pretty(self.krate, clause.trait_.skip_binder.id) {
                let name = self.fresh("pp");
                self.clauses.insert(clause.clause_id, name.clone());
                params.push(name);
            }
        }
        params.extend(self.bind_params());
        count_reads(body, &mut self.reads);
        let body = self.block(&body.statements, &Cont::None)?;
        Ok(ir::Fun {
            id: decl.def_id,
            params,
            body,
        })
    }

    /// Lower the body of a closure or of the initializer of a global with `lower`, in a context
    /// that shares the names and clauses of this one.
    fn nested<T>(
        &mut self,
        decl: &'a FunDecl,
        lower: impl FnOnce(&mut BodyCtx<'a>, &'a charon_lib::llbc_ast::ExprBody) -> Result<T>,
    ) -> Result<T> {
        let Body::Structured(body) = &decl.body else {
            bail!("missing body")
        };
        let mut ctx = BodyCtx::new(self.krate, self.decls, self.target, &body.locals);
        ctx.clauses = self.clauses.clone();
        ctx.names = std::mem::take(&mut self.names);
        count_reads(&body.body, &mut ctx.reads);
        let lowered = lower(&mut ctx, body)?;
        self.names = ctx.names;
        self.callees.extend(ctx.callees);
        Ok(lowered)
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
            | StatementKind::Drop { .. } => self.block(rest, k),
            StatementKind::Assign(place, rvalue) => {
                let value = self.rvalue(rvalue)?;
                self.assign(place, value, rest, k)
            }
            // A call that doesn't return panics.
            StatementKind::Call { dest, .. } if dest.ty().kind().is_never() => Ok(ir::Expr::Panic),
            StatementKind::Call { call, dest, .. } => {
                let value = self.call(call)?;
                self.assign(dest, value, rest, k)
            }
            StatementKind::Switch { data, branches } => {
                self.switch(data, branches, &Cont::Stmts(rest, k))
            }
            StatementKind::Return => self.local(LocalId::ZERO),
            StatementKind::Panic { .. }
            | StatementKind::UndefinedBehavior
            | StatementKind::UnwindTerminate(..)
            | StatementKind::UnwindResume
            | StatementKind::DropEmptyBox { .. }
            | StatementKind::Assert { .. }
            | StatementKind::Nop
            | StatementKind::SetDiscriminant(..)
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
                let args = vars
                    .iter()
                    .map(|&var| self.local(var))
                    .collect::<Result<_>>()?;
                Ok(ir::Expr::call(ir::Expr::Var(name.clone()), args))
            }
            Cont::Values(vars) => {
                let values = vars
                    .iter()
                    .map(|&var| self.local(var))
                    .collect::<Result<Vec<_>>>()?;
                Ok(ir::Expr::tuple(values))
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
        let trivial = value.is_trivial();
        if place.ty().is_unit() && !trivial {
            // The value writes, so it happens here.
            self.values.insert(local, ir::Expr::unit());
            let body = self.block(rest, k)?;
            Ok(ir::Expr::seq(vec![value, body]))
        } else if reads > 1 && !trivial {
            let name = self.fresh(self.locals.locals[local].name.as_deref().unwrap_or("x"));
            self.values.insert(local, ir::Expr::Var(name.clone()));
            let body = self.block(rest, k)?;
            Ok(ir::Expr::let_(ir::Pat::Var(name), value, body))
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
                        let name = if f.is_positional { "x" } else { &f.name };
                        // A boxed tuple is represented by its components.
                        let names: Vec<String> = match ir::boxed_tuple(&f.ty) {
                            Some(tys) => tys.iter().map(|_| self.fresh(name)).collect(),
                            None => vec![self.fresh(name)],
                        };
                        fields.extend(names.iter().cloned().map(ir::Pat::Var));
                        let value = ir::Expr::tuple(names.into_iter().map(ir::Expr::Var).collect());
                        self.variant_fields
                            .push((place.clone(), *variant, field, value));
                    }
                    pats.push((ir::Pat::Variant(tref.id, *variant, fields), *branch));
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
        if falling.len() <= 1 {
            let arms = lower_arms(self, k)?;
            return Ok(ir::Expr::match_(scrutinee, arms));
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
            let pat = ir::Pat::tuple(names.into_iter().map(ir::Pat::Var).collect());
            let rest = self.cont(k)?;
            Ok(ir::Expr::let_(pat, ir::Expr::match_(scrutinee, arms), rest))
        } else {
            // Some branches return: the others call a join point.
            let join = self.fresh("k");
            let arms = lower_arms(self, &Cont::Join(join.clone(), vars.clone()))?;
            self.values = saved;
            for (var, name) in vars.iter().zip(&names) {
                self.values.insert(*var, ir::Expr::Var(name.clone()));
            }
            let rest = self.cont(k)?;
            Ok(ir::Expr::let_(
                ir::Pat::Var(join),
                ir::Expr::lambda(names, rest),
                ir::Expr::match_(scrutinee, arms),
            ))
        }
    }

    fn rvalue(&mut self, rvalue: &Rvalue) -> Result<ir::Expr> {
        Ok(match rvalue {
            Rvalue::Use(op, _) => self.operand(op)?,
            Rvalue::Ref { place, .. } => self.place(place)?,
            Rvalue::BinaryOp(op, a, b) => ir::Expr::bin_op(*op, self.operand(a)?, self.operand(b)?),
            Rvalue::UnaryOp(UnOp::Not, op) => ir::Expr::not(self.operand(op)?),
            // Arrays and slices are both lists.
            Rvalue::UnaryOp(
                UnOp::Cast(
                    CastKind::Scalar(_) | CastKind::Unsize(_, UnsizingMetadata::Length(_), _),
                ),
                op,
            ) => self.operand(op)?,
            Rvalue::Aggregate(AggregateKind::Adt(tref, variant, None), ops) => {
                let ops = ops
                    .iter()
                    .map(|op| self.operand(op))
                    .collect::<Result<Vec<_>>>()?;
                if tref.is_tuple() {
                    ir::Expr::tuple(ops)
                } else if let TypeSource::Closure { info } = &self.krate.type_decls[tref.id].src {
                    self.closure(tref.id, info, ops)?
                } else {
                    ir::Expr::Adt(tref.id, *variant, ops)
                }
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
        self.nested(decl, |ctx, body| {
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
            let args: Vec<String> = (0..arity).map(|_| ctx.fresh("x")).collect();
            ctx.values.insert(
                tupled,
                ir::Expr::tuple(args.iter().cloned().map(ir::Expr::Var).collect()),
            );
            let body = ctx.block(&body.body.statements, &Cont::None)?;
            Ok(ir::Expr::lambda(args, body))
        })
    }

    fn call(&mut self, call: &Call) -> Result<ir::Expr> {
        let FnOperand::Regular(fn_ptr) = &call.func else {
            bail!("call through a function pointer")
        };
        let mut args = call
            .args
            .iter()
            .map(|op| self.operand(op))
            .collect::<Result<Vec<_>>>()?;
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
            let args = (0..tys.len())
                .map(|i| ir::Expr::tuple_field(tuple.clone(), tys.len(), i))
                .collect();
            return Ok(ir::Expr::call(f, args));
        }
        Ok(ir::Expr::call(self.callee(fn_ptr)?, args))
    }

    fn callee(&mut self, fn_ptr: &FnPtr) -> Result<ir::Expr> {
        match fn_ptr.kind.as_ref() {
            FnPtrKind::Fun(id) => {
                let decl = &self.krate.fun_decls[*id];
                let (clauses, idx) =
                    self.clause_args(&decl.generics, &fn_ptr.generics, Some(&decl.signature))?;
                self.fun(*id, clauses, idx)
            }
            FnPtrKind::Trait(tref, method) => self.trait_method(tref, *method),
        }
    }

    /// A function of the crate, applied to the `pretty` methods for its `Pretty` clauses, or its
    /// implementation in the IR.
    fn fun(
        &mut self,
        id: FunDeclId,
        clauses: Vec<ir::Expr>,
        idx: Option<TypeDeclId>,
    ) -> Result<ir::Expr> {
        let decl = &self.krate.fun_decls[id];
        if let Some(f) = find_lib_fun(self.krate, id, PRINTER_IR_FUNS) {
            return Ok(f(self));
        }
        if let Some(f) = find_lib_fun(self.krate, id, PRINTER_LIST_FUNS) {
            return Ok(self.target.lib(&mut self.names, f, idx));
        }
        match &decl.src {
            // `Box::new` and the implementations of `Deref` and `Clone` are the identity.
            FunSource::TraitImpl { trait_ref, .. }
                if ["core::ops::deref::Deref", "core::clone::Clone"].contains(
                    &self
                        .krate
                        .item_name(trait_ref.id)
                        .debug_repr(self.krate)
                        .as_str(),
                ) =>
            {
                return Ok(self.identity());
            }
            _ if decl.item_meta.name.short_str() == Some("new")
                && decl.signature.output.is_box() =>
            {
                return Ok(self.identity());
            }
            // The printers used as arguments of `pretty!` have already written.
            FunSource::TraitImpl { impl_ref, .. }
                if let timpl = &self.krate.trait_impls[impl_ref.id]
                    && is_pretty(self.krate, timpl.impl_trait.id)
                    && timpl.impl_trait.generics.types[0].is_unit() =>
            {
                return Ok(self.names.lam(["x", "c", "out"], |_, _| ir::Expr::unit()));
            }
            _ => {}
        }
        if idx.is_some() {
            bail!("function with an `Idx` clause that isn't in `PRINTER_LIST_FUNS`")
        }
        self.callees.push(id);
        Ok(ir::Expr::Fun(id, clauses))
    }

    /// `fun x -> x`.
    fn identity(&mut self) -> ir::Expr {
        self.names.lam(["x"], |_, [x]| x)
    }

    fn bin_op(&mut self, op: BinOp) -> ir::Expr {
        self.names
            .lam(["a", "b"], |_, [a, b]| ir::Expr::bin_op(op, a, b))
    }

    /// Whether a list is empty.
    fn list_is_empty(&mut self) -> ir::Expr {
        self.names.lam(["xs"], |_, [xs]| {
            ir::Expr::match_(
                xs,
                vec![
                    (ir::Pat::Nil, ir::Expr::Literal(ir::Literal::Bool(true))),
                    (
                        ir::Pat::Wildcard,
                        ir::Expr::Literal(ir::Literal::Bool(false)),
                    ),
                ],
            )
        })
    }

    /// The values of a list of pairs.
    fn pairs_values(&mut self) -> ir::Expr {
        let map = self.target.lib(&mut self.names, ir::LibFun::ListMap, None);
        let value = self
            .names
            .lam(["p"], |_, [p]| ir::Expr::tuple_field(p, 2, 1));
        self.names
            .lam(["xs"], |_, [xs]| ir::Expr::call(map, vec![xs, value]))
    }

    /// Whether an option is `Some` if `some`, `None` otherwise.
    fn option_is(&mut self, some: bool) -> ir::Expr {
        let (id, some_id, none_id) = self.option();
        let pat = match some {
            true => ir::Pat::Variant(id, some_id, vec![ir::Pat::Wildcard]),
            false => ir::Pat::Variant(id, none_id, vec![]),
        };
        self.names.lam(["o"], |_, [o]| {
            ir::Expr::match_(
                o,
                vec![
                    (pat, ir::Expr::Literal(ir::Literal::Bool(true))),
                    (
                        ir::Pat::Wildcard,
                        ir::Expr::Literal(ir::Literal::Bool(false)),
                    ),
                ],
            )
        })
    }

    /// The list of the value of an option.
    fn option_iter(&mut self) -> ir::Expr {
        let (id, some, none) = self.option();
        self.names.lam(["o"], |c, [o]| {
            let x = c.fresh("x");
            ir::Expr::match_(
                o,
                vec![
                    (
                        ir::Pat::Variant(id, some, vec![ir::Pat::Var(x.clone())]),
                        ir::Expr::List(vec![ir::Expr::Var(x)]),
                    ),
                    (ir::Pat::Variant(id, none, vec![]), ir::Expr::List(vec![])),
                ],
            )
        })
    }

    /// The type `Option` and its variants `Some` and `None`.
    fn option(&self) -> (TypeDeclId, VariantId, VariantId) {
        let option = self
            .krate
            .type_decls
            .iter()
            .find(|decl| decl.item_meta.name.debug_repr(self.krate) == "core::option::Option")
            .expect("`Option` isn't translated");
        let TypeDeclKind::Enum(variants) = &option.kind else {
            panic!("`Option` isn't an enum")
        };
        let variant = |name| {
            variants
                .iter_enumerated()
                .find(|(_, v)| v.name == name)
                .unwrap()
                .0
        };
        (option.def_id, variant("Some"), variant("None"))
    }

    /// The function that implements this method of the trait.
    fn trait_method(&mut self, tref: &TraitRef, method: TraitMethodId) -> Result<ir::Expr> {
        match &tref.kind {
            TraitRefKind::TraitImpl(impl_ref) => {
                let impl_decl = &self.krate.trait_impls[impl_ref.id];
                let Some(binder) = impl_decl.methods.get(method) else {
                    bail!("call to a default method through an impl")
                };
                let id = binder.skip_binder.id;
                let (clauses, idx) =
                    self.clause_args(&impl_decl.generics, &impl_ref.generics, None)?;
                self.fun(id, clauses, idx)
            }
            TraitRefKind::Clause(DeBruijnVar::Free(clause), _) => {
                let Some(var) = self.clauses.get(clause) else {
                    bail!("call through a non-`Pretty` clause")
                };
                Ok(ir::Expr::Var(var.clone()))
            }
            kind => bail!("unsupported trait method call: {kind:?}"),
        }
    }

    /// The `pretty` methods for the `Pretty` clauses of an item, given its arguments, and the id
    /// type of its `Idx` clauses, if the representation of its signature mentions it.
    fn clause_args(
        &mut self,
        params: &GenericParams,
        args: &GenericArgs,
        sig: Option<&FunSig>,
    ) -> Result<(Vec<ir::Expr>, Option<TypeDeclId>)> {
        let mut clauses = vec![];
        let mut idx = None;
        for clause in &params.trait_clauses {
            let pred = &clause.trait_.skip_binder;
            if is_pretty(self.krate, pred.id) {
                let tref = &args.trait_refs[clause.clause_id].0.skip_binder;
                // `pretty` is the first method of `Pretty`.
                clauses.push(self.trait_method(tref, TraitMethodId::ZERO)?);
            } else if is_idx(self.krate, pred.id)
                && let TyKind::TypeVar(DeBruijnVar::Free(var)) = pred.generics.types[0].kind()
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
                if idx.is_some_and(|idx| idx != tref.id) {
                    bail!("`Idx` bounds on two id types")
                }
                idx = Some(tref.id);
            }
        }
        Ok((clauses, idx))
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
            // The initializer of a global.
            ConstantExprKind::Call(fn_ptr, args)
                if args.is_empty()
                    && let FnPtrKind::Fun(id) = fn_ptr.kind.as_ref()
                    && let decl = &self.krate.fun_decls[*id]
                    && let FunSource::GlobalInitializer(_) = decl.src =>
            {
                self.nested(decl, |ctx, body| {
                    ctx.block(&body.body.statements, &Cont::None)
                })?
            }
            _ => ir::Expr::Literal(self.literal(c)?),
        })
    }

    fn place(&mut self, place: &Place) -> Result<ir::Expr> {
        Ok(match &place.kind {
            PlaceKind::Local(local) => self.local(*local)?,
            // A promoted constant.
            PlaceKind::Global(gref) => self.constant(&self.krate.global_decls[gref.id].value)?,
            PlaceKind::Projection(proj) => {
                let (base, elem) = proj.as_ref();
                match elem {
                    ProjectionElem::Deref => self.place(base)?,
                    ProjectionElem::Field(Some(variant), field) => {
                        let Some((.., value)) = self
                            .variant_fields
                            .iter()
                            .rfind(|(p, v, f, _)| p.same_place(base) && v == variant && f == field)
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
                            ir::Expr::tuple_field(base, tref.generics.types.len(), field.index())
                        } else if let Some((id, captures)) = &self.captures
                            && *id == tref.id
                        {
                            captures[field.index()].clone()
                        } else {
                            match self.decls.decls.get(&tref.id).map(|decl| &decl.kind) {
                                Some(ir::DeclKind::Struct(_)) => {
                                    ir::Expr::field(base, tref.id, *field)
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
        Some(StatementKind::Return) => false,
        Some(StatementKind::Call { dest, .. }) if dest.ty().kind().is_never() => false,
        Some(StatementKind::Switch { branches, .. }) => branches.iter().any(falls_through),
        _ => true,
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
            Rvalue::Ref { place, .. } => place.dyn_visit(|local: &LocalId| f(*local)),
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
