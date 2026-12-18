//! Translate the bodies of the pretty-printer's functions to the IR.
//!
//! This is a very patchy and incompletely lowering of LLBC to a pure expression language, which
//! hopefully is simple enough to work for all target languages we need. It is vaguely inspired from
//! how  Aeneas can lower to a pure language, though this is done in a more ad-hoc and limited way,
//! as we can edit our printers to fit whatever constraints we have.
//!
//! The input LLBC is restricted to assignments, calls and switches, which we naturally lower to our
//! IR. We do not allow assignments to non-locals (e.g. field projections), and we don't allow
//! mutable references. This means we can treat assignments as just further let-bindings, and
//! because we are in safe Rust we can also treat `&T` as `T`, à la Aeneas.
//!
//! The main problem is control flow: LLBC is statement-based, with returns mid-blocks and
//! assignments to locals shared by branches, like `x: T; if b { x = 1 } else { x = 2 }; rest`,
//! which we can't express in an expression-based language. We could copy `rest` (in the above
//! example) into the if-statement, but that would severely increase the size of the output (10x!).
//! Instead we go for something a bit cleverer, by using continuations!
//!
//! We always keep track of the continuation `k`, i.e. what needs to get executed after a given
//! expression. When lowering a match-statement (the only forking statement we get), we figure out
//! what branches need the continuation (i.e. whether they don't diverge), and what locals they
//! write that the continuation reads. From that, we attempt three possible constructions:
//! - At most one branch needs the continuation (all others diverge): we just put the continuation
//!   in that branch, as this doesn't duplicate code. `match x { y => { ...; k}, ... => ... }`
//! - No branch early-returns: figure out what locals are written by the branches, and make each
//!   branch return that tuples. `let (a, b...) = match x { y => ..., ... => ... } in k`
//! - Otherwise, some branch early returns, and we can't encode that in an expression language, so
//!   we encode the continuation as a lambda that takes the locals that are accessed by it.
//!   `let k (a, b...) -> k in match x { y => { ...; k (a, b...) }, ... => ...}`
//!
//! Some additional details:
//! - we give a unit argument to functions with no arguments, as ML can't express `f()`
//! - we inline closures to lambda terms, and untuple their arguments for nicer output
//! - we also inline globals to their initialisers
//! - polymorphic calls pass the methods of traits by value (i.e. runtime dictionary passing!)
//! - for functions polymorphic over the `I: Idx` bound we explicitly specify the `TypeDeclId` of
//!   this index, as the target will usually have a module for it.
//! - the whole lowering is a bit ad-hoc and hacky. We don't need to trust it much: if it is wrong,
//!   the generated code wouldn't compile, or the printer equivalence tests would fail!
//!
use anyhow::{Context, Result, bail};
use charon_lib::ast::from_rustc::LangItem;
use charon_lib::ast::*;
use charon_lib::formatter::IntoFormatter;
use charon_lib::llbc_ast::{Block, Statement, StatementKind};
use charon_lib::name_matcher::Pattern;
use charon_lib::pretty::Pretty;
use std::collections::{HashMap, HashSet};

use crate::ir::{self, Expr, LibFun, Pat};

pub const PRETTY_TRAIT: &str = "charon_lib::pretty::print::Pretty";

/// What the lowering needs to know about the target language.
pub trait Target {
    /// The names the variables can't take.
    fn reserved(&self) -> Vec<&'static str>;
    /// The implementation of a library function, given the id type of its `Idx` clause, if any.
    /// Its fresh variables come from `names`.
    fn lib(&self, f: LibFun, idx: Option<TypeDeclId>, names: &mut Names) -> Expr;
}

/// The names bound in a function.
#[derive(Default)]
pub struct Names {
    bound: HashSet<String>,
    /// Counter used to make fresh variable names.
    fresh: usize,
}

impl Names {
    /// A name with `prefix` that isn't bound yet.
    fn fresh_named(&mut self, prefix: &str) -> String {
        let mut name = prefix.to_string();
        let mut i = 0;
        while !self.bound.insert(name.clone()) {
            i += 1;
            name = format!("{prefix}{i}");
        }
        name
    }

    /// A fresh variable for the binders the lowering introduces.
    pub fn fresh(&mut self) -> String {
        self.fresh += 1;
        // we use `'` as a separator to avoid collisions, as Rust can't use it in identifiers.
        format!("x'{}", self.fresh - 1)
    }

    /// A lambda with fresh parameters.
    pub fn lam<const N: usize>(&mut self, body: impl FnOnce([Expr; N]) -> Expr) -> Expr {
        let params = [(); N].map(|()| self.fresh());
        let body = body(params.clone().map(Expr::Var));
        Expr::lambda(params.into(), body)
    }
}

/// Lower all the `Pretty` impls into the ML-esque IR.
pub fn lower_printer(
    krate: &TranslatedCrate,
    decls: &ir::Decls,
    target: &dyn Target,
) -> Result<Vec<ir::Fun>> {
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
    while let Some(id) = todo.pop() {
        let decl = &krate.fun_decls[id];
        let body = decl.body.as_structured().unwrap();
        let mut ctx = BodyCtx::new(krate, decls, target, &body.locals);
        ctx.names.bound = target.reserved().into_iter().map(String::from).collect();
        let fun = ctx
            .lower_fun(decl, &body.body)
            .with_context(|| format!("in `{}`", decl.item_meta.name.with_ctx(&krate.into_fmt())))?;
        for callee in ctx.callees {
            if seen.insert(callee) {
                todo.push(callee);
            }
        }
        funs.push(fun);
    }
    funs.sort_by_key(|fun| fun.id);
    Ok(funs)
}

/// What comes after a block, if it doesn't return early.
enum Cont<'b> {
    /// These statements, then another continuation.
    Stmts(&'b [Statement], &'b Cont<'b>),
    /// Joins the given locals with this functions.
    Join(Vec<LocalId>, &'b dyn Fn(Vec<Expr>) -> Expr),
    /// Nothing: the body of a function must return.
    None,
}

impl Cont<'_> {
    /// Adds the locals this continuation may read to `locals`.
    fn reads(&self, locals: &mut HashSet<LocalId>) {
        match self {
            Cont::Stmts(stmts, k) => {
                for st in stmts.iter() {
                    visit_reads(st, &mut |local| {
                        locals.insert(local);
                    });
                    if returns(st) {
                        locals.insert(LocalId::ZERO);
                    }
                }
                k.reads(locals)
            }
            Cont::Join(vars, _) => locals.extend(vars),
            Cont::None => {}
        }
    }
}

/// The translation of one function body.
struct BodyCtx<'a> {
    krate: &'a TranslatedCrate,
    decls: &'a ir::Decls<'a>,
    target: &'a dyn Target,
    locals: &'a Locals,
    /// The value of each initialized local.
    values: HashMap<LocalId, Expr>,
    /// The number of times each local is read.
    reads: HashMap<LocalId, usize>,
    /// Rust will lower matches from:
    /// ```text
    /// match v {
    ///     Foo(x, y) => (x, y)
    /// }
    /// ```
    /// into
    /// ```text
    /// match v.discriminant() {
    ///   Foo => (<v as Foo>.x, <v as Foo>.y)
    /// }
    /// ```
    /// which we can't do in a ML language. Instead, we bind all fields of the enum in the match,
    /// and then use this list to retrieve what expression each field corresponds to, getting us the
    /// initial sugared form back.
    downcast_fields: Vec<(Place, VariantId, Vec<Expr>)>,
    /// The variable bound to the `pretty` method for each `Pretty` clause of the function.
    clauses: HashMap<TraitClauseId, String>,
    /// The values captured by the closure whose body this is.
    captures: Option<(TypeDeclId, Vec<Expr>)>,
    /// The names already bound in this body.
    names: Names,
    /// The functions this body calls. This is needed to keep track of what functions we need to
    /// translate.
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
            downcast_fields: vec![],
            clauses: HashMap::new(),
            captures: None,
            names: Names::default(),
            callees: vec![],
        }
    }

    fn fresh(&mut self) -> String {
        self.names.fresh()
    }
    fn lam<const N: usize>(&mut self, body: impl FnOnce([Expr; N]) -> Expr) -> Expr {
        self.names.lam(body)
    }
    fn fresh_n(&mut self, n: usize) -> Vec<String> {
        (0..n).map(|_| self.fresh()).collect()
    }
    /// A fresh variable for this local, named after it if it has a name.
    fn fresh_as(&mut self, local: LocalId) -> String {
        match &self.locals[local].name {
            Some(name) => self.names.fresh_named(name),
            None => self.fresh(),
        }
    }
    /// A fresh variable for this field, named after it unless it is positional.
    fn fresh_as_field(&mut self, field: &Field) -> String {
        match field.is_positional {
            true => self.fresh(),
            false => self.names.fresh_named(&field.name),
        }
    }

    /// Bind the parameters to fresh variables; returns their names.
    fn bind_params(&mut self) -> Vec<String> {
        self.locals
            .arguments()
            .map(|local| {
                let name = self.fresh_as(local.index);
                self.values.insert(local.index, Expr::Var(name.clone()));
                name
            })
            .collect()
    }

    fn lower_fun(&mut self, decl: &FunDecl, body: &Block) -> Result<ir::Fun> {
        // The parameters and their types. This includes the `pretty` methods of the `Pretty`
        // clauses, followed by the parameters of the Rust function (or `unit` if none).
        let mut params = vec![];
        let mut inputs = vec![];
        // Detect what closures this function depends on, as they become lambda arguments.
        let mut closures = HashMap::new();

        for clause in &decl.generics.trait_clauses {
            let pred = &clause.trait_.skip_binder;
            // Find `Pretty` clauses and add them to `params`, `inputs` and the local clauses.
            if is_pretty(self.krate, pred.id) {
                let name = self.fresh();
                self.clauses.insert(clause.clause_id, name.clone());
                params.push(Pat::Var(name));
                // `pretty` is the first method of `Pretty`.
                let methods = &self.krate.trait_decls[pred.id].methods;
                let sig = &methods[TraitMethodId::ZERO].skip_binder.signature;
                let mut args: Vec<_> = sig.inputs.iter().map(|ty| self.decls.ty(ty)).collect();
                args[0] = self.decls.ty(&pred.generics.types[0]);
                inputs.push(ir::Ty::Fun(args, Box::new(self.decls.ty(&sig.output))));
            }
            // Find closures: they become lambda arguments
            else if is_fn_trait(self.krate, pred.id)
                && let TyKind::TypeVar(DeBruijnVar::Free(var)) = pred.generics.types[0].kind()
                && let Some(args) = pred.generics.types[1].as_adt()
            {
                // The output is constrained on `FnOnce`, which is this clause or a parent of it.
                let output = (decl.generics.trait_type_constraints.iter())
                    .find(|cstr| {
                        let root = cstr.skip_binder.trait_ref.strip_parent_clauses();
                        matches!(root.kind, TraitRefKind::Clause(DeBruijnVar::Free(id), _)
                            if id == clause.clause_id)
                    })
                    .context("closure without `Output`")?;
                let output = self.decls.ty(&output.skip_binder.ty);
                let mut args: Vec<_> = (args.generics.types.iter())
                    .map(|ty| self.decls.ty(ty))
                    .collect();
                // Like other functions, 0-argument tuples gain a unit argument.
                if args.is_empty() {
                    args.push(ir::Ty::Tuple(vec![]));
                }
                closures.insert(*var, ir::Ty::Fun(args, Box::new(output)));
            }
        }

        // Bind the arguments, substituting closures by their id.
        let names = self.bind_params();
        for (name, ty) in names.into_iter().zip(&decl.signature.inputs) {
            params.push(Pat::Var(name));
            let maybe_closure = match ty.kind() {
                TyKind::TypeVar(DeBruijnVar::Free(var)) => closures.get(var).cloned(),
                _ => None,
            };
            inputs.push(maybe_closure.unwrap_or_else(|| self.decls.ty(ty)));
        }
        // Add the dummy unit argument of argument-less functions.
        if decl.signature.inputs.is_empty() {
            params.push(Pat::tuple(vec![]));
            inputs.push(ir::Ty::Tuple(vec![]));
        }
        // Keep the type parameters, except closures that are just values.
        let ty_params = (decl.generics.types.iter())
            .filter_map(|param| (!closures.contains_key(&param.index)).then_some(param.index))
            .collect();
        let sig = ir::FunSig {
            ty_params,
            inputs,
            output: self.decls.ty(&decl.signature.output),
        };

        // Finally, make the body!
        count_reads(body, &mut self.reads);
        let body = self.block(&body.statements, &Cont::None)?;
        Ok(ir::Fun {
            id: decl.def_id,
            sig,
            params,
            body,
        })
    }

    /// Inline the lowering of a body. We use this for globals and closures, that we inline.
    fn nested<T>(
        &mut self,
        decl: &'a FunDecl,
        lower: impl FnOnce(&mut BodyCtx<'a>, &'a charon_lib::llbc_ast::ExprBody) -> Result<T>,
    ) -> Result<T> {
        let body = decl.body.as_structured().context("missing body")?;
        let mut ctx = BodyCtx::new(self.krate, self.decls, self.target, &body.locals);
        // The inlined body can reuse trait methods (e.g. closures), and can't shadow names.
        ctx.clauses = self.clauses.clone();
        ctx.names = std::mem::take(&mut self.names);
        count_reads(&body.body, &mut ctx.reads);
        ctx.bind_params();
        let lowered = lower(&mut ctx, body)?;
        self.names = ctx.names;
        self.callees.extend(ctx.callees);
        Ok(lowered)
    }

    /// Evaluates a set of statements, leading to the continuation `k`: `stmts; k`
    fn block(&mut self, stmts: &[Statement], k: &Cont) -> Result<Expr> {
        let Some((st, rest)) = stmts.split_first() else {
            // No more statements: we now evaluate the continuation.
            return self.cont(k);
        };
        match &st.kind {
            StatementKind::Assign(place, rvalue) => {
                let value = self.rvalue(rvalue)?;
                self.assign(place, value, rest, k)
            }
            StatementKind::Call { call, dest, .. } => {
                if dest.ty().kind().is_never() {
                    Ok(Expr::Panic)
                } else {
                    let value = self.call(call)?;
                    self.assign(dest, value, rest, k)
                }
            }
            StatementKind::Switch { data, branches } => {
                self.switch(data, branches, &Cont::Stmts(rest, k))
            }
            StatementKind::Return => self.local(LocalId::ZERO),
            StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::Borrowck(_)
            | StatementKind::Drop { .. } => self.block(rest, k),
            _ => bail!("unsupported statement: {:?}", st.kind),
        }
    }

    /// Evaluates a continuation.
    fn cont(&mut self, k: &Cont) -> Result<Expr> {
        match k {
            // More recursion!
            Cont::Stmts(stmts, k) => self.block(stmts, k),
            // Get all the variables this join needs, and call the function.
            Cont::Join(vars, fun) => {
                let args = vars
                    .iter()
                    .map(|&var| self.local(var))
                    .collect::<Result<_>>()?;
                Ok(fun(args))
            }
            Cont::None => bail!("the function doesn't return"),
        }
    }

    /// Perform an assignment.
    fn assign(&mut self, place: &Place, value: Expr, rest: &[Statement], k: &Cont) -> Result<Expr> {
        let local = place.as_local().context("non-local assignment")?;
        let is_unit = place.ty().is_unit();
        let reads = self.reads.get(&local).copied().unwrap_or(0);
        if value.is_pure() || (!is_unit && reads <= 1) {
            // The value is pure or read at most once: substitute it at its use.
            // We only allow unit-typed expression to write, so this re-ordering evaluation is fine!
            self.values.insert(local, value);
            self.block(rest, k)
        } else if is_unit {
            // The value writes, so it must happen here: `e; rest`.
            self.values.insert(local, Expr::unit());
            let body = self.block(rest, k)?;
            Ok(Expr::seq(vec![value, body]))
        } else {
            // The value is read several times, so we bind it: `let v = e in rest`
            let name = self.fresh_as(local);
            self.values.insert(local, Expr::Var(name.clone()));
            let body = self.block(rest, k)?;
            Ok(Expr::let_(Pat::Var(name), value, body))
        }
    }

    fn local(&self, local: LocalId) -> Result<Expr> {
        (self.values.get(&local).cloned()).context("uninitialised local")
    }

    /// Possibly the most important part of the lowering: converting statement-based branching to
    /// expressions, with minimal duplication. This analyses the given switch statement and converts
    /// it into an expression, defining the next the continuation.
    fn switch(
        &mut self,
        data: &SwitchData,
        branches: &IndexVec<BranchId, Block>,
        k: &Cont,
    ) -> Result<Expr> {
        // Lower down the patterns this switch will lower to, along with the scrutinee expression.
        // For `SwitchScrutinee::Discriminant`, we also unpack the entire enum and update
        // `downcast_fields` so that following variant accesses can be lowered.
        let (scrutinee, mut pats) = match &data.scrutinee {
            SwitchScrutinee::Discriminant(place) => {
                let tref = place.ty.as_adt().context("discriminant of a non-ADT")?;
                let variants = self.krate.type_decls[tref.id]
                    .kind
                    .as_enum()
                    .context("discriminant of a non-enum")?;
                let pats = data
                    .branches
                    .iter()
                    .map(|(value, branch)| -> Result<(Pat, BranchId)> {
                        let (_, variant) = value.kind().as_discriminant().unwrap();
                        let v = self.decls.variant(&variants[*variant]);
                        let vars: Vec<String> = v
                            .fields
                            .iter()
                            .map(|f| self.fresh_as_field(&f.field))
                            .collect();
                        let fields: Vec<Expr> = vars.iter().cloned().map(Expr::Var).collect();

                        // We unpacked all fields; we can now add them to `downcast_fields`.
                        let values = if v.boxed_tuple {
                            // Rust lowers this variant as if it was tupled up!
                            vec![Expr::tuple(fields)]
                        } else {
                            fields
                        };
                        self.downcast_fields.push((place.clone(), *variant, values));

                        let fields = vars.into_iter().map(Pat::Var).collect();
                        Ok((Pat::Variant(tref.id, *variant, fields), *branch))
                    })
                    .collect::<Result<Vec<_>>>()?;
                (self.place(place)?, pats)
            }
            SwitchScrutinee::Value(op) => {
                let pats = data
                    .branches
                    .iter()
                    .map(|(value, branch)| Ok((Pat::Literal(self.literal(value)?), *branch)))
                    .collect::<Result<Vec<_>>>()?;
                (self.operand(op)?, pats)
            }
        };
        if let Some(fallback) = data.fallback {
            pats.push((Pat::Wildcard, fallback));
        }

        // Setup the code that will lower the arms.
        let saved = self.values.clone();
        let lower_arms = |this: &mut Self, k: &Cont| -> Result<Vec<(Pat, Expr)>> {
            pats.iter()
                .map(|(pat, branch)| {
                    let body = this.block(&branches[*branch].statements, k)?;
                    this.values = saved.clone(); // restore values we know to the initial state
                    Ok((pat.clone(), body))
                })
                .collect()
        };

        // Check what branches won't have an early return and will reach the continuation.
        let nondiverging: Vec<BranchId> = branches
            .iter_enumerated()
            .filter_map(|(id, block)| (!diverges(block)).then_some(id))
            .collect();
        // If it's at most one branch, we don't have to do any fancy join: we will only copy the
        // whole continuation at most once, which is as cheap as it gets.
        // i.e. `if x { return } else { ... }; k` becomes `if x { return } else { ...; k }`
        if nondiverging.len() <= 1 {
            let arms = lower_arms(self, k)?;
            return Ok(Expr::match_(scrutinee, arms));
        }

        // Otherwise, we want to perform a join, so that we don't have to duplicate the
        // continuation. We need to figure out:
        // - what locals the non-diverging branches write to
        // - what locals the continuation reads
        // From this, we get the intersection: locals written by the match that we read later. These
        // are the locals we care about preserving for the join (`vars`)!
        let mut assigned = HashSet::new();
        for id in &nondiverging {
            assigned_locals(&branches[*id], &mut assigned);
        }
        let mut read = HashSet::new();
        k.reads(&mut read);
        let mut vars: Vec<LocalId> = assigned.intersection(&read).copied().collect();
        vars.sort();
        let names: Vec<String> = vars.iter().map(|&var| self.fresh_as(var)).collect();

        // If no branch returns, the branches just compute the values of `vars`, which we tuple:
        // `let (v1, v2...) = if x { ... } else { ... } in k`
        // If any of the branches have an early return, we instead need to make the continuation a
        // lambda, that will receive `vars` at the end of each branch:
        // `let k (v1, v2...) -> k in if x { ...; k (v1...) } else { ...; k (v1...)}`
        let join = (branches.iter())
            .any(|b| b.statements.iter().any(returns))
            .then(|| self.fresh());
        let do_join = |args| match &join {
            None => Expr::tuple(args),
            Some(join) => Expr::call(Expr::Var(join.clone()), args),
        };
        let arms = lower_arms(self, &Cont::Join(vars.clone(), &do_join))?;
        for (var, name) in vars.iter().zip(&names) {
            self.values.insert(*var, Expr::Var(name.clone()));
        }
        let rest = self.cont(k)?;
        let match_ = Expr::match_(scrutinee, arms);
        Ok(match join {
            None => {
                let pat = Pat::tuple(names.into_iter().map(Pat::Var).collect());
                Expr::let_(pat, match_, rest)
            }
            Some(join) => Expr::let_(Pat::Var(join), Expr::lambda(names, rest), match_),
        })
    }

    fn rvalue(&mut self, rvalue: &Rvalue) -> Result<Expr> {
        Ok(match rvalue {
            Rvalue::Use(op, _) => self.operand(op)?,
            Rvalue::Ref { place, .. } => self.place(place)?,
            Rvalue::BinaryOp(op, a, b) => Expr::bin_op(*op, self.operand(a)?, self.operand(b)?),
            Rvalue::UnaryOp(UnOp::Not, op) => Expr::not(self.operand(op)?),
            // Arrays and slices are both lists, so this is a no-op
            Rvalue::UnaryOp(
                UnOp::Cast(
                    CastKind::Scalar(_) | CastKind::Unsize(_, UnsizingMetadata::Length(_), _),
                ),
                op,
            ) => self.operand(op)?,
            Rvalue::Aggregate(AggregateKind::Adt(tref, variant, None), ops) => {
                let ops = self.operands(ops)?;
                if tref.is_tuple() {
                    Expr::tuple(ops)
                } else if let TypeSource::Closure { info } = &self.krate.type_decls[tref.id].src {
                    self.closure(tref.id, info, ops)?
                } else {
                    Expr::Adt(tref.id, *variant, ops)
                }
            }
            Rvalue::Aggregate(AggregateKind::Array(..), ops) => Expr::List(self.operands(ops)?),
            _ => bail!("unsupported rvalue: {rvalue:?}"),
        })
    }

    /// Inline a closure definition, with the given captured values; these are then re-used when
    /// trying to access fields of the closure, within the body.
    fn closure(&mut self, id: TypeDeclId, info: &ClosureInfo, captures: Vec<Expr>) -> Result<Expr> {
        let decl = &self.krate.fun_decls[info.closure_body.id];
        self.nested(decl, |ctx, body| {
            ctx.captures = Some((id, captures));
            // The parameters are the closure itself, which we don't have to handle as we keep the
            // capture in [`BodyCtx::captures`], and the arguments tupled up, that we untuple.
            let tupled = body.locals.arguments().nth(1).unwrap();
            let tref = tupled.ty.as_adt().context("unexpected closure arguments")?;
            let arity = tref.generics.types.len();
            let args = ctx.fresh_n(arity);
            ctx.values.insert(
                tupled.index,
                Expr::tuple(args.iter().cloned().map(Expr::Var).collect()),
            );
            let body = ctx.block(&body.body.statements, &Cont::None)?;
            Ok(Expr::lambda(args, body))
        })
    }

    /// Evaluates this function call.
    fn call(&mut self, call: &Call) -> Result<Expr> {
        let FnOperand::Regular(fn_ptr) = &call.func else {
            bail!("call through a function pointer")
        };
        let args = self.operands(&call.args)?;
        let is_closure_call = match fn_ptr.kind.as_ref() {
            FnPtrKind::Trait(tref, _) => {
                matches!(tref.kind, TraitRefKind::Clause(..))
                    && is_fn_trait(self.krate, tref.trait_id())
            }
            FnPtrKind::Fun(id) => matches!(&self.krate.fun_decls[*id].src,
                FunSource::TraitImpl { trait_ref, .. } if is_fn_trait(self.krate, trait_ref.id)),
        };
        if is_closure_call {
            // The closure take tupled arguments according to rustc, but we untuple them for nicer
            // target outputs.
            let [f, tuple] = TryInto::<[_; 2]>::try_into(args).unwrap();
            let tys = &call.args[1].ty().as_adt().unwrap().generics.types;
            let args = (0..tys.len())
                .map(|i| Expr::tuple_field(tuple.clone(), tys.len(), i))
                .collect();
            // We convert closure structs to lambdas, which means `f` is callable!
            Ok(Expr::call(f, args))
        } else {
            // Normal call: lower it to an expression. For polymorphic functions, `callee` will be
            // a partially evaluated call, where the trait clauses will have been evaluated and
            // passed.
            let callee = match fn_ptr.kind.as_ref() {
                FnPtrKind::Fun(id) => {
                    let decl = &self.krate.fun_decls[*id];
                    let (clauses, idx) = self.clause_args(&decl.generics, &fn_ptr.generics)?;
                    self.fun(*id, clauses, idx)?
                }
                FnPtrKind::Trait(tref, method) => self.trait_method(tref, *method)?,
            };
            Ok(Expr::call(callee, args))
        }
    }

    /// Gets the callable expression for this function, given its concretised clauses as the given
    /// expressions (i.e. the callable expressions for each clause method). `idx`, if any, is the
    /// type of the `Idx` trait (e.g. `TraitDeclId`, etc.).
    fn fun(&mut self, id: FunDeclId, clauses: Vec<Expr>, idx: Option<TypeDeclId>) -> Result<Expr> {
        let decl = &self.krate.fun_decls[id];
        // Figure out what type this is about; possibly `idx`, possibly the self type of this
        // function. We care about making sure we know the type, but it's ok if this is not `Idx`,
        // as in that case it won't be used at all and we can just ignore it.
        let self_ty = idx.or_else(|| self_ty(self.krate, decl)?.as_adt_id());
        let f = if let Some(f) = find_lib_fun(self.krate, id, PRINTER_IR_FUNS) {
            f(self, self_ty)
        } else if let Some(f) = find_lib_fun(self.krate, id, PRINTER_LIB_FUNS) {
            self.target.lib(f, self_ty, &mut self.names)
        } else {
            self.callees.push(id);
            Expr::Fun(id)
        };
        // Do a partial application of `f` with the clauses it takes.
        Ok(Expr::apply(f, clauses))
    }

    /// The callable expression for the method of this trait ref.
    fn trait_method(&mut self, tref: &TraitRef, method: TraitMethodId) -> Result<Expr> {
        match &tref.kind {
            TraitRefKind::TraitImpl(impl_ref) => {
                let impl_decl = &self.krate.trait_impls[impl_ref.id];
                let id = impl_decl.methods[method].skip_binder.id;
                let (clauses, idx) = self.clause_args(&impl_decl.generics, &impl_ref.generics)?;
                self.fun(id, clauses, idx)
            }
            TraitRefKind::Clause(DeBruijnVar::Free(clause), _) => {
                Ok(Expr::Var(self.clauses[clause].clone()))
            }
            kind => bail!("unsupported trait method call: {kind:?}"),
        }
    }

    /// Lowers these generics to the list of methods the trait clauses imply, along with the `Idx`
    /// type it is polymorphic over, if any.
    /// Note we only lower `Pretty` clauses!
    fn clause_args(
        &mut self,
        params: &GenericParams,
        args: &GenericArgs,
    ) -> Result<(Vec<Expr>, Option<TypeDeclId>)> {
        let mut clauses = vec![];
        let mut idx = None;
        // We only care about `T: Pretty` clauses and `I: Idx`. The rest we ignore and hope for the
        // best, knowing that anyways if something goes wrong the generated code wouldn't compile.
        for clause in &params.trait_clauses {
            let pred = &clause.trait_.skip_binder;
            if is_pretty(self.krate, pred.id) {
                // `pretty` is the only method of `Pretty`.
                let tref = &args.trait_refs[clause.clause_id].0.skip_binder;
                clauses.push(self.trait_method(tref, TraitMethodId::ZERO)?);
            } else if is_idx(self.krate, pred.id)
                && let TyKind::TypeVar(DeBruijnVar::Free(var)) = pred.generics.types[0].kind()
            {
                let tref = args.types[*var].as_adt().context("`Idx` on a non-ADT")?;
                idx = Some(tref.id);
            }
        }
        Ok((clauses, idx))
    }

    fn operand(&mut self, op: &Operand) -> Result<Expr> {
        use Operand::*;
        match op {
            Copy(place, _) | Read(place) | Move(place) => self.place(place),
            Operand::Const(c) => self.constant(c),
        }
    }

    fn operands<'b>(&mut self, ops: impl IntoIterator<Item = &'b Operand>) -> Result<Vec<Expr>> {
        ops.into_iter().map(|op| self.operand(op)).collect()
    }

    fn literal(&self, c: &ConstantExpr) -> Result<ir::Literal> {
        use ConstantExprKind::*;
        Ok(match c.kind() {
            Bool(b) => ir::Literal::Bool(*b),
            Integer(IntegerValue::Signed(IntTy::I128, v)) => ir::Literal::BigInt(v.to_string()),
            Integer(IntegerValue::Unsigned(UIntTy::U128, v)) => ir::Literal::BigInt(v.to_string()),
            Integer(v) => ir::Literal::Int(v.to_bits().try_into()?),
            Char(c) => ir::Literal::Char(*c),
            Str(s) => ir::Literal::Str(s.clone()),
            kind => bail!("unsupported literal: {kind:?}"),
        })
    }

    // Converts a constant to an expression, inlining globals.
    fn constant(&mut self, c: &ConstantExpr) -> Result<Expr> {
        Ok(match c.kind() {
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
            _ => Expr::Literal(self.literal(c)?),
        })
    }

    /// Lowers an LLBC place into an expression; this is only usable for reads!
    fn place(&mut self, place: &Place) -> Result<Expr> {
        Ok(match &place.kind {
            PlaceKind::Local(local) => self.local(*local)?,
            PlaceKind::Global(gref) => self.constant(&self.krate.global_decls[gref.id].value)?,
            PlaceKind::Projection(proj) => {
                let (base, elem) = proj.as_ref();
                match elem {
                    // Reminder: we consider `&x == x == *x` thanks to the borrow checker!
                    ProjectionElem::Deref => self.place(base)?,
                    ProjectionElem::Field(Some(variant), field) => {
                        // We are projecting `<v as Some>.0` -- this must be in a pattern match,
                        // where we already appropriately destructured the enum!
                        let (.., fields) = self
                            .downcast_fields
                            .iter()
                            .rfind(|(p, v, _)| p.same_place(base) && v == variant)
                            .context("field of a variant outside of a match on it")?;
                        fields[field.index()].clone()
                    }
                    ProjectionElem::Field(None, field) => {
                        let tref = base.ty.as_adt().context("field of a non-ADT")?;
                        let base = self.place(base)?;
                        if tref.is_tuple() {
                            // Tuple access
                            Expr::tuple_field(base, tref.generics.types.len(), field.index())
                        } else if let Some((id, captures)) = &self.captures
                            && *id == tref.id
                        {
                            // Closure access: we use the capture of this context
                            captures[field.index()].clone()
                        } else {
                            match self.decls.decls.get(&tref.id).map(|decl| &decl.kind) {
                                Some(ir::DeclKind::Struct(_)) => Expr::field(base, tref.id, *field),
                                // This is a newtype, so there is a single field which we flattened.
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

// Builtin handling, i.e. all functions that don't belong to `Pretty` impls that we need to handle
// in one of three buckets:
// - The function can be lowered like the rest: `PRINTER_LIBRARY_ITEMS`
// - The function can't be lowered or expressed: `PRINTER_LIB_FUNS`
// - The function can't be lowered, but can be expressed in the IR: `PRINTER_IR_FUNS`

/// The functions we can just lower with the rest because they're simple enough.
pub const PRINTER_LIBRARY_ITEMS: &[&str] = &[
    "core::bool::_::then_some",
    "core::option::_::and_then",
    "core::option::_::copied",
    "core::option::_::map",
    "core::option::_::or",
    "core::option::_::unwrap",
    "core::option::_::unwrap_or",
];

/// The functions we can't lower and can't express in the existing IR operations. Each target has
/// to provide an implementation for them.
#[rustfmt::skip]
const PRINTER_LIB_FUNS: &[(&str, LibFun)] = &[
    ("alloc::vec::_::len", LibFun::ListLen),
    ("charon_lib::ast::bodies::_::index", LibFun::IdToInt),
    ("charon_lib::ast::bodies::_::new", LibFun::IdFromInt),
    ("charon_lib::ast::bodies::asm::_::index", LibFun::IdToInt),
    ("charon_lib::ast::bodies::unstructured::_::index", LibFun::IdToInt),
    ("charon_lib::ast::items::item_ids::_::index", LibFun::IdToInt),
    ("charon_lib::ast::items::item_map::_::get", LibFun::ItemMapGet),
    ("charon_lib::ast::items::item_map::_::iter", LibFun::ItemMapValues),
    ("charon_lib::ast::items::item_map::_::iter_indexed", LibFun::ItemMapBindings),
    ("charon_lib::ast::items::type_decl::_::new", LibFun::IdFromInt),
    ("charon_lib::ast::krate::_::get_item", LibFun::CrateGetItem),
    ("charon_lib::ast::krate::_::item_short_name", LibFun::CrateItemShortName),
    ("charon_lib::ast::type_level::types::_::as_tuple_fields", LibFun::TyAsTupleFields),
    ("charon_lib::ast::type_level::types::_::is_unit", LibFun::TyIsUnit),
    ("charon_lib::ids::index_map::_::get", LibFun::IndexMapGet),
    ("charon_lib::ids::index_map::_::is_empty", LibFun::IndexMapIsEmpty),
    ("charon_lib::ids::index_map::_::iter", LibFun::IndexMapValues),
    ("charon_lib::ids::index_map::_::iter_enumerated", LibFun::IndexMapBindings),
    ("charon_lib::ids::index_map::_::iter_indexed", LibFun::IndexMapBindings),
    ("charon_lib::pretty::formatter::_::binder_depth", LibFun::FmtCtxBinderDepth),
    ("charon_lib::pretty::formatter::_::bound_param", LibFun::FmtCtxBoundParam),
    ("charon_lib::pretty::formatter::_::current_field_name", LibFun::FmtCtxCurrentFieldName),
    ("charon_lib::pretty::formatter::_::current_variant_name", LibFun::FmtCtxCurrentVariantName),
    ("charon_lib::pretty::formatter::_::get_crate", LibFun::FmtCtxGetCrate),
    ("charon_lib::pretty::formatter::_::hide_storage_statements", LibFun::FmtCtxHideStorageStatements),
    ("charon_lib::pretty::formatter::_::include_layouts", LibFun::FmtCtxIncludeLayouts),
    ("charon_lib::pretty::formatter::_::include_safety", LibFun::FmtCtxIncludeSafety),
    ("charon_lib::pretty::formatter::_::increase_indent", LibFun::FmtCtxIncreaseIndent),
    ("charon_lib::pretty::formatter::_::join_with", LibFun::FmtCtxJoinWith),
    ("charon_lib::pretty::formatter::_::list", LibFun::FmtCtxList),
    ("charon_lib::pretty::formatter::_::local_name", LibFun::FmtCtxLocalName),
    ("charon_lib::pretty::formatter::_::newline", LibFun::FmtCtxNewline),
    ("charon_lib::pretty::formatter::_::no_generics", LibFun::FmtCtxNoGenerics),
    ("charon_lib::pretty::formatter::_::push_anonymized_params", LibFun::FmtCtxPushAnonymizedParams),
    ("charon_lib::pretty::formatter::_::push_bound_regions", LibFun::FmtCtxPushBoundRegions),
    ("charon_lib::pretty::formatter::_::push_params", LibFun::FmtCtxPushParams),
    ("charon_lib::pretty::formatter::_::quoted", LibFun::FmtCtxQuoted),
    ("charon_lib::pretty::formatter::_::set_current_type", LibFun::FmtCtxSetCurrentType),
    ("charon_lib::pretty::formatter::_::set_generics", LibFun::FmtCtxSetGenerics),
    ("charon_lib::pretty::formatter::_::set_line_prefix", LibFun::FmtCtxSetLinePrefix),
    ("charon_lib::pretty::formatter::_::set_locals", LibFun::FmtCtxSetLocals),
    ("charon_lib::pretty::formatter::escape_char", LibFun::EscapeChar),
    ("charon_lib::pretty::formatter::escape_str", LibFun::EscapeStr),
    ("charon_lib::pretty::formatter::hex_byte", LibFun::HexByte),
    ("charon_lib::pretty::printers::_::split_self", LibFun::TraitDeclRefSplitSelf),
    ("charon_lib::pretty::printers::safety_comment", LibFun::SafetyComment),
    ("charon_lib::transform::add_missing_info::reorder_decls::_::get_ids", LibFun::DeclarationGroupGetIds),
    ("core::iter::sources::repeat_n::repeat_n", LibFun::ListRepeat),
    ("core::iter::traits::iterator::Iterator::any", LibFun::ListAny),
    ("core::iter::traits::iterator::Iterator::enumerate", LibFun::ListEnumerate),
    ("core::iter::traits::iterator::Iterator::filter", LibFun::ListFilter),
    ("core::iter::traits::iterator::Iterator::find", LibFun::ListFind),
    ("core::iter::traits::iterator::Iterator::find_map", LibFun::ListFindMap),
    ("core::iter::traits::iterator::Iterator::map", LibFun::ListMap),
    ("core::iter::traits::iterator::Iterator::skip", LibFun::ListSkip),
    ("core::iter::traits::iterator::Iterator::take", LibFun::ListTake),
    ("core::iter::traits::iterator::Iterator::zip", LibFun::ListZip),
    ("core::str::_::chars", LibFun::StrChars),
    ("core::str::_::lines", LibFun::StrLines),
    ("index_vec::idxslice::_::len", LibFun::ListLen),
    ("indexmap::map::_::get", LibFun::ItemIdMapGet),
    ("indexmap::map::_::len", LibFun::ListLen),
    ("{impl charon_lib::pretty::print::Pretty for alloc::string::String}::pretty", LibFun::PrettyStr),
    ("{impl charon_lib::pretty::print::Pretty for bool}::pretty", LibFun::PrettyBool),
    ("{impl charon_lib::pretty::print::Pretty for char}::pretty", LibFun::PrettyChar),
    ("{impl charon_lib::pretty::print::Pretty for i128}::pretty", LibFun::PrettyBigInt),
    ("{impl charon_lib::pretty::print::Pretty for str}::pretty", LibFun::PrettyStr),
    ("{impl charon_lib::pretty::print::Pretty for u128}::pretty", LibFun::PrettyBigInt),
    ("{impl charon_lib::pretty::print::Pretty for u16}::pretty", LibFun::PrettyInt),
    ("{impl charon_lib::pretty::print::Pretty for u64}::pretty", LibFun::PrettyInt),
    ("{impl charon_lib::pretty::print::Pretty for u8}::pretty", LibFun::PrettyInt),
    ("{impl charon_lib::pretty::print::Pretty for usize}::pretty", LibFun::PrettyInt),
    ("{impl charon_lib::pretty::print::Pretty for ustr::Ustr}::pretty", LibFun::PrettyStr),
    ("{impl index_vec::Idx for _}::index", LibFun::IdToInt),
];

/// The implementation of a library function in the IR, given the id type it is about, if any.
type IrFun = fn(&mut BodyCtx, Option<TypeDeclId>) -> Expr;

/// The library functions the pretty-printer uses that we can't lower like the rest but can express
/// through the rest of the IR. The impls are below, documented as their desugaring.
#[rustfmt::skip]
const PRINTER_IR_FUNS: &[(&str, IrFun)] = &[
    // These are the identity, once lowered. Either because we erase hashconsing, treat `&T` as `T`,
    // or treat all iterables as lists.
    ("alloc::boxed::_::new", |c, _| c.identity()),
    ("charon_lib::ast::items::layout::_::kind", |c, _| c.identity()),
    ("charon_lib::ast::items::layout_guarantees::_::kind", |c, _| c.identity()),
    ("charon_lib::ast::meta::names::_::elems", |c, _| c.identity()),
    ("charon_lib::ast::type_level::types::_::into_ty", |c, _| c.identity()),
    ("charon_lib::ast::type_level::types::_::kind", |c, _| c.identity()),
    ("core::clone::Clone::clone", |c, _| c.identity()),
    ("core::fmt::_::from_str", |c, _| c.identity()),
    ("core::ops::deref::Deref::deref", |c, _| c.identity()),
    ("core::option::_::as_deref", |c, _| c.identity()),
    ("core::slice::_::iter", |c, _| c.identity()),
    ("index_vec::idxslice::_::iter", |c, _| c.identity()),
    ("indexmap::map::_::iter", |c, _| c.identity()),
    ("itertools::Itertools::collect_vec", |c, _| c.identity()),
    ("nonmax::_::get", |c, _| c.identity()),
    ("{impl charon_lib::pretty::print::Pretty for &_}::pretty", |c, _| c.identity()),
    // We erase hash-consing so that's just a field
    ("charon_lib::ast::bodies::values::_::kind", |c, _| c.field("charon_lib::ast::bodies::values::ConstantExprContents", "kind")),
    ("charon_lib::ast::bodies::values::_::ty", |c, _| c.field("charon_lib::ast::bodies::values::ConstantExprContents", "ty")),
    // All iterables are just lists
    ("alloc::vec::_::is_empty", |c, _| c.list_is_empty()),
    ("charon_lib::ids::index_vec::_::index", |c, idx| c.list_nth_by_id(idx)),
    ("index_vec::idxslice::_::is_empty", |c, _| c.list_is_empty()),
    ("index_vec::_::get", |c, idx| c.list_nth_by_id_opt(idx)),
    ("index_vec::idxslice::_::iter_enumerated", |c, idx| c.list_enumerate_by_id(idx)),
    ("thin_vec::_::is_empty", |c, _| c.list_is_empty()),
    // Miscellanenous
    ("charon_lib::ast::bodies::_::is_zero", |c, idx| c.id_is_zero(idx)),
    ("charon_lib::ast::meta::names::_::is_zero", |c, idx| c.id_is_zero(idx)),
    ("core::cmp::PartialEq::eq", |c, _| c.bin_op(BinOp::Eq)),
    ("core::cmp::PartialEq::ne", |c, _| c.bin_op(BinOp::Ne)),
    ("core::option::_::is_none", |c, _| c.option_is_some(false)),
    ("core::option::_::is_some", |c, _| c.option_is_some(true)),
    ("core::option::_::iter", |c, _| c.option_iter()),
    ("indexmap::map::_::values", |c, _| c.pairs_values()),
    ("{impl charon_lib::pretty::print::Pretty for ()}::pretty", |c, _| c.lam(|[_, _, _]| Expr::unit())),
    ("{impl charon_lib::pretty::print::Pretty for charon_lib::ast::from_rustc::LangItem}::pretty", |c, _| c.variant_name("charon_lib::ast::from_rustc::LangItem")),
];

/// The functions the lowering manually handles, which Charon should keep opaque.
pub fn opaque_paths() -> impl Iterator<Item = &'static str> {
    (PRINTER_LIB_FUNS.iter().map(|(path, _)| *path))
        .chain(PRINTER_IR_FUNS.iter().map(|(path, _)| *path))
}

/// The implementations of `PRINTER_IR_FUNS`.
impl<'a> BodyCtx<'a> {
    /// `fun x -> x`.
    fn identity(&mut self) -> Expr {
        self.lam(|[x]| x)
    }

    /// `fun id -> IdToInt id = 0`
    fn id_is_zero(&mut self, idx: Option<TypeDeclId>) -> Expr {
        let index = self.target.lib(LibFun::IdToInt, idx, &mut self.names);
        self.lam(|[id]| {
            let index = Expr::call(index, vec![id]);
            Expr::bin_op(BinOp::Eq, index, Expr::Literal(ir::Literal::Int(0)))
        })
    }

    /// `fun xs id -> ListNthOpt xs (IdToInt id)`
    fn list_nth_by_id_opt(&mut self, idx: Option<TypeDeclId>) -> Expr {
        use LibFun::*;
        let nth = self.target.lib(ListNthOpt, None, &mut self.names);
        let to_int = self.target.lib(IdToInt, idx, &mut self.names);
        self.lam(|[xs, id]| Expr::call(nth, vec![xs, Expr::call(to_int, vec![id])]))
    }

    /// `fun xs id -> match ListNthByIdOpt xs id { Some(x) => x, None => panic!() }`
    /// (for `ListNthByIdOpt`: see above)
    fn list_nth_by_id(&mut self, idx: Option<TypeDeclId>) -> Expr {
        let (option, some, none) = self.option();
        let nth = self.list_nth_by_id_opt(idx);
        let x = self.fresh();
        self.lam(|[xs, id]| {
            Expr::match_(
                Expr::call(nth, vec![xs, id]),
                vec![
                    (
                        Pat::Variant(option, some, vec![Pat::Var(x.clone())]),
                        Expr::Var(x),
                    ),
                    (Pat::Variant(option, none, vec![]), Expr::Panic),
                ],
            )
        })
    }

    /// `fun xs -> ListMap (ListEnumerate xs) (fun (i, x) -> ((IdFromInt i), x))`
    fn list_enumerate_by_id(&mut self, idx: Option<TypeDeclId>) -> Expr {
        use LibFun::*;
        let map = self.target.lib(ListMap, None, &mut self.names);
        let enumerate = self.target.lib(ListEnumerate, None, &mut self.names);
        let of_int = self.target.lib(IdFromInt, idx, &mut self.names);
        let with_id = self.lam(|[p]| {
            let id = Expr::call(of_int, vec![Expr::tuple_field(p.clone(), 2, 0)]);
            Expr::tuple(vec![id, Expr::tuple_field(p, 2, 1)])
        });
        self.lam(|[xs]| {
            let pairs = Expr::call(enumerate, vec![xs]);
            Expr::call(map, vec![pairs, with_id])
        })
    }

    /// The type with this name.
    fn type_decl(&self, ty: &str) -> &'a TypeDecl {
        self.krate
            .type_decls
            .iter()
            .find(|decl| decl.item_meta.name.debug_repr(self.krate) == ty)
            .unwrap_or_else(|| panic!("`{ty}` isn't translated"))
    }

    /// `fun x -> x.field`
    fn field(&mut self, ty: &str, field: &str) -> Expr {
        let decl = self.type_decl(ty);
        let (field, _) = decl.get_field_by_name(None, field).unwrap();
        self.lam(|[x]| Expr::field(x, decl.def_id, field))
    }

    /// `fun x c out -> pretty_str (match x { Foo => "Foo", ... }) c out`
    /// We use this for `LangItem`: the printer uses `<LangItem as Debug>`, which we can't lower.
    fn variant_name(&mut self, ty: &str) -> Expr {
        let decl = self.type_decl(ty);
        let variants = decl.kind.as_enum().unwrap();
        let pretty_str = self.target.lib(LibFun::PrettyStr, None, &mut self.names);
        self.lam(|[x, c, out]| {
            let arms = variants
                .iter_enumerated()
                .map(|(id, variant)| {
                    let name = Expr::Literal(ir::Literal::Str(variant.name.clone()));
                    (Pat::Variant(decl.def_id, id, vec![]), name)
                })
                .collect();
            Expr::call(pretty_str, vec![Expr::match_(x, arms), c, out])
        })
    }

    /// `fun a b -> a op b`
    fn bin_op(&mut self, op: BinOp) -> Expr {
        self.lam(|[a, b]| Expr::bin_op(op, a, b))
    }

    /// `fun xs -> match xs { [] => true, _ => false }`
    fn list_is_empty(&mut self) -> Expr {
        use Pat::*;
        self.lam(|[xs]| {
            Expr::match_(
                xs,
                vec![(Nil, Expr::bool(true)), (Wildcard, Expr::bool(false))],
            )
        })
    }

    /// `fun xs -> ListMap xs (fun (_, x) -> x)`
    fn pairs_values(&mut self) -> Expr {
        let map = self.target.lib(LibFun::ListMap, None, &mut self.names);
        let value = self.lam(|[p]| Expr::tuple_field(p, 2, 1));
        self.lam(|[xs]| Expr::call(map, vec![xs, value]))
    }

    /// `fun o -> match o { Some(_) => true, _ => false }` (or inversely if `some = false`).
    fn option_is_some(&mut self, some: bool) -> Expr {
        let (id, some_id, none_id) = self.option();
        let pat = match some {
            true => Pat::Variant(id, some_id, vec![Pat::Wildcard]),
            false => Pat::Variant(id, none_id, vec![]),
        };
        self.lam(|[o]| {
            Expr::match_(
                o,
                vec![(pat, Expr::bool(true)), (Pat::Wildcard, Expr::bool(false))],
            )
        })
    }

    /// `fun o -> match o { Some(x) => [x], None => [] }`
    fn option_iter(&mut self) -> Expr {
        let (id, some, none) = self.option();
        let x = self.fresh();
        self.lam(|[o]| {
            Expr::match_(
                o,
                vec![
                    (
                        Pat::Variant(id, some, vec![Pat::Var(x.clone())]),
                        Expr::List(vec![Expr::Var(x)]),
                    ),
                    (Pat::Variant(id, none, vec![]), Expr::List(vec![])),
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
            .find(|decl| decl.item_meta.lang_item == Some(LangItem::Option))
            .expect("`Option` isn't translated");
        let variants = option.kind.as_enum().expect("`Option` isn't an enum");
        let variant = |name| {
            variants
                .iter_enumerated()
                .find(|(_, v)| v.name == name)
                .unwrap()
                .0
        };
        (option.def_id, variant("Some"), variant("None"))
    }
}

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
        names.push(method.item_meta.name.clone());
    }
    let (_, f) = table.iter().find(|(pat, _)| {
        let pat = Pattern::parse(pat).unwrap();
        names.iter().any(|name| pat.matches(krate, name))
    })?;
    Some(*f)
}

// Random helpers we need for the lowering.

/// Whether control flow diverges and never reaches the exit of the block.
fn diverges(block: &Block) -> bool {
    match block.statements.last().map(|st| &st.kind) {
        Some(StatementKind::Return) => true,
        Some(StatementKind::Call { dest, .. }) if dest.ty().kind().is_never() => true,
        Some(StatementKind::Switch { branches, .. }) => branches.iter().all(diverges),
        _ => false,
    }
}

/// The locals assigned on the paths that reach the end of the block.
fn assigned_locals(block: &Block, locals: &mut HashSet<LocalId>) {
    for st in &block.statements {
        match &st.kind {
            StatementKind::Assign(place, _) => locals.extend(place.as_local()),
            StatementKind::Call { dest, .. } => locals.extend(dest.as_local()),
            StatementKind::Switch { branches, .. } => {
                for branch in branches.iter().filter(|b| !diverges(b)) {
                    assigned_locals(branch, locals);
                }
            }
            _ => {}
        }
    }
}

/// Whether the statement contains a `return`.
fn returns(st: &Statement) -> bool {
    let mut found = false;
    st.dyn_visit_in_body(|st: &Statement| found |= matches!(st.kind, StatementKind::Return));
    found
}

/// Call `f` on each read of a local in the statement, for the statements we care about.
/// Note this does not include the implicit read of `_0` by `return`.
fn visit_reads(st: &Statement, f: &mut impl FnMut(LocalId)) {
    fn inner<T: BodyVisitable>(x: &T, f: &mut impl FnMut(LocalId)) {
        x.dyn_visit_in_body(|local: &LocalId| f(*local));
    }
    st.dyn_visit_in_body(|st: &Statement| match &st.kind {
        StatementKind::Assign(_, rvalue) => match rvalue.as_ref() {
            // We have to skip metadata, as we don't translate it.
            Rvalue::Ref { place, .. } => inner(place, f),
            rvalue => inner(rvalue, f),
        },
        StatementKind::Call { call, .. } => inner(call, f),
        StatementKind::Switch { data, .. } => inner(&data.scrutinee, f),
        _ => {}
    });
}

/// Count the reads of each local in the block.
fn count_reads(block: &Block, reads: &mut HashMap<LocalId, usize>) {
    for st in &block.statements {
        visit_reads(st, &mut |local| *reads.entry(local).or_default() += 1);
    }
}

/// Whether this is the `Pretty` trait.
pub fn is_pretty(krate: &TranslatedCrate, trait_id: TraitDeclId) -> bool {
    krate.item_name(trait_id).debug_repr(krate) == PRETTY_TRAIT
}

/// Whether this is a trait of the ids of vectors: `Idx`, or `IdxSliceIndex` for indexing.
fn is_idx(krate: &TranslatedCrate, trait_id: TraitDeclId) -> bool {
    let name = krate.item_name(trait_id).debug_repr(krate);
    name == "index_vec::Idx" || name == "index_vec::indexing::IdxSliceIndex"
}

/// Whether this is one of the traits of closures.
pub fn is_fn_trait(krate: &TranslatedCrate, trait_id: TraitDeclId) -> bool {
    krate.trait_decls.get(trait_id).is_some_and(|decl| {
        matches!(
            decl.item_meta.lang_item,
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce)
        )
    })
}

/// The type a method is defined on.
pub fn self_ty<'a>(krate: &'a TranslatedCrate, decl: &'a FunDecl) -> Option<&'a Ty> {
    match &decl.src {
        FunSource::InherentImpl { self_ty } => Some(self_ty),
        FunSource::TraitImpl { impl_ref, .. } => {
            krate.trait_impls[impl_ref.id].impl_trait.self_ty(krate)
        }
        _ => None,
    }
}
