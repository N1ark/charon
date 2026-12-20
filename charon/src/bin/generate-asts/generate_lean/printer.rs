//! Generate the Lean pretty-printer from the IR of the Rust one.
//!
//! The IR is an impure ML-like language: the printers write to their `out` argument. We translate
//! it to `do`-notation in the `PrintM` monad (defined in `Charon/PrintUtils.lean`), where `out` is
//! a dummy value and the output is the state of the monad. To keep the translation uniform, all
//! the functions of the IR, including the library functions and lambdas, are monadic: each call
//! becomes a nested action `(← f x)`, which Lean evaluates right before the statement it appears
//! in. Branches and lambda bodies are `do` blocks of their own, so their nested actions stay
//! inside them.
use super::{LeanCtx, Scope, field_name, lean_ident};
use crate::ir::{self, Expr, LibFun, Pat, Ty};
use crate::lower;
use anyhow::Result;
use charon_lib::ast::{BinOp, BuiltinAdt, FunDeclId, FunSource, TyKind, TypeDeclId, VariantId};
use itertools::Itertools;
use petgraph::graph::DiGraph;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

impl LeanCtx<'_> {
    /// The name of the functions on values of this type, e.g. `TyKind` in `TyKind_pretty`.
    fn self_ty_name(&self, ty: &charon_lib::ast::Ty) -> String {
        match ty.kind() {
            TyKind::Adt(tref) => match tref.as_builtin() {
                Some(BuiltinAdt::Tuple) => "tuple".to_string(),
                Some(BuiltinAdt::Str) => "str".to_string(),
                Some(BuiltinAdt::Box) => self.self_ty_name(&tref.generics.types[0]),
                None => {
                    let base = match self.decls.get(&tref.id) {
                        Some(decl) => decl.name.replace('.', "_"),
                        None => self
                            .krate
                            .item_name(tref.id)
                            .short_str()
                            .unwrap()
                            .to_string(),
                    };
                    let args = (tref.generics.types.iter())
                        .filter(|ty| !ty.kind().is_type_var())
                        .map(|ty| self.self_ty_name(ty));
                    [base].into_iter().chain(args).join("_")
                }
            },
            TyKind::Ref(..) => "ref".to_string(),
            TyKind::Scalar(ty) => ty.to_string(),
            TyKind::Slice(..) => "slice".to_string(),
            _ => panic!("unsupported type of `self`: {ty:?}"),
        }
    }

    /// The name of a function, qualified with the type or trait it is defined on, or its
    /// `charon::rename`.
    fn fun_name(&self, id: FunDeclId) -> String {
        let decl = &self.krate.fun_decls[id];
        if let Some(name) = &decl.item_meta.attr_info.rename {
            return name.clone();
        }
        let name = decl.item_meta.name.short_str().unwrap();
        let prefix = match &decl.src {
            FunSource::TraitDefault { trait_ref, .. } => self
                .krate
                .item_name(trait_ref.id)
                .short_str()
                .unwrap()
                .to_string(),
            _ => match lower::self_ty(self.krate, decl) {
                Some(self_ty) => self.self_ty_name(self_ty),
                None => return lean_ident(name),
            },
        };
        format!("{prefix}_{name}")
    }

    /// The namespace of the constructors and fields of a type.
    fn namespace(&self, id: TypeDeclId) -> String {
        match self.decls.get(&id) {
            Some(decl) if self.lifted.contains_key(&id) => format!("{}.Gen", decl.name),
            Some(decl) => decl.name.clone(),
            None => self.krate.item_name(id).short_str().unwrap().to_string(),
        }
    }

    /// The constructor of a variant.
    fn constructor(&self, id: TypeDeclId, variant: VariantId) -> String {
        let name = &self.krate.type_decls[id].kind.as_enum().unwrap()[variant].name;
        match (self.foreign_name(id).as_str(), name.as_str()) {
            ("core::option::Option", "None") => "Option.none".to_string(),
            ("core::option::Option", "Some") => "Option.some".to_string(),
            ("core::result::Result", "Ok") => "Except.ok".to_string(),
            ("core::result::Result", "Err") => "Except.error".to_string(),
            _ => format!("{}.{}", self.namespace(id), lean_ident(name)),
        }
    }

    /// Converts the value `e` of IR type `ty` from our monomorphic copies of generic types (see
    /// `INSTANCE_NAMES`) to the generic types, if `ty` involves them.
    fn instances_to_generic(&self, e: &str, ty: &Ty) -> Option<String> {
        match ty {
            Ty::Adt(id, args) if let Some(inst) = self.instances.get(&(*id, args.clone())) => {
                Some(format!("({}.toGen {e})", self.decls[inst].name))
            }
            Ty::List(ty) => {
                let x = self.instances_to_generic("x", ty)?;
                Some(format!("({e}.map fun x => {x})"))
            }
            Ty::Adt(id, args) if self.foreign_name(*id) == "core::option::Option" => {
                let x = self.instances_to_generic("x", &args[0])?;
                Some(format!("({e}.map fun x => {x})"))
            }
            _ => {
                super::walk_ty(ty, &mut |ty| {
                    if let Ty::Adt(id, args) = ty {
                        assert!(
                            !self.instances.contains_key(&(*id, args.clone())),
                            "unsupported field type: {ty:?}"
                        );
                    }
                });
                None
            }
        }
    }

    /// The conversions used by `instances_to_generic`.
    fn instance_conversions(&self) -> String {
        let mut out = String::new();
        for ((id, args), inst) in self.instances.iter().sorted_by_key(|(_, inst)| **inst) {
            let ir::DeclKind::Struct(fields) = self.decls[id].kind else {
                panic!("unsupported instance of `{}`", self.decls[id].name)
            };
            let inst = &self.decls[inst].name;
            let args = args
                .iter()
                .map(|ty| self.ty_to_lean(ty, Scope::Normal, &[]));
            let generic = self.decl_ref(*id, args.collect(), Scope::Normal);
            let fields =
                (0..fields.len()).map(|i| format!("x.{}", field_name(&fields[i].field, i)));
            let _ = writeln!(
                out,
                "def {inst}.toGen (x : {inst}) : {generic} := ⟨{}⟩\n",
                fields.format(", ")
            );
        }
        out
    }

    pub(super) fn generate_printer(&self, ir: &ir::Decls) -> Result<String> {
        let funs = lower::lower_printer(self.krate, ir, &LeanLib(self))?;
        let mut p = Printer {
            ctx: self,
            names: funs.iter().map(|f| (f.id, self.fun_name(f.id))).collect(),
            arities: LIB_FUNS
                .iter()
                .map(|(_, name, arity)| (format!("Print.{name}"), *arity))
                .collect(),
        };
        for fun in &funs {
            p.arities
                .insert(format!("Print.{}", p.names[&fun.id]), fun.params.len());
        }

        // Group the functions into strongly-connected components, in dependency order, so each
        // `mutual` block is as small as possible.
        let mut graph = DiGraph::<usize, ()>::new();
        let nodes = (0..funs.len()).map(|i| graph.add_node(i)).collect_vec();
        let index: HashMap<FunDeclId, usize> =
            funs.iter().enumerate().map(|(i, f)| (f.id, i)).collect();
        for (i, fun) in funs.iter().enumerate() {
            let mut callees = HashSet::new();
            fun.body.visit_funs(&mut |id| {
                callees.insert(id);
            });
            for callee in callees.into_iter().sorted() {
                graph.add_edge(nodes[i], nodes[index[&callee]], ());
            }
        }
        let mut out = self.instance_conversions();
        for scc in petgraph::algo::tarjan_scc(&graph) {
            let mut scc = scc.into_iter().map(|n| graph[n]).collect_vec();
            scc.sort();
            let recursive = scc.len() > 1 || graph.contains_edge(nodes[scc[0]], nodes[scc[0]]);
            if recursive {
                out += "mutual\n\n";
            }
            for i in scc {
                p.fun(&mut out, &funs[i], recursive);
            }
            if recursive {
                out += "end\n\n";
            }
        }
        Ok(out)
    }
}

impl Expr {
    /// Calls `f` on the functions this expression refers to.
    fn visit_funs(&self, f: &mut impl FnMut(FunDeclId)) {
        match self {
            Expr::Fun(id) => f(*id),
            Expr::Var(_) | Expr::Literal(_) | Expr::Panic => {}
            Expr::Call(g, es) => {
                g.visit_funs(f);
                es.iter().for_each(|e| e.visit_funs(f))
            }
            Expr::Adt(_, _, es) | Expr::Tuple(es) | Expr::List(es) | Expr::Seq(es) => {
                es.iter().for_each(|e| e.visit_funs(f))
            }
            Expr::Field(e, ..) | Expr::TupleField { tuple: e, .. } | Expr::Lambda(_, e) => {
                e.visit_funs(f)
            }
            Expr::Not(e) => e.visit_funs(f),
            Expr::Match(e, arms) => {
                e.visit_funs(f);
                arms.iter().for_each(|(_, e)| e.visit_funs(f))
            }
            Expr::If(a, b, c) => {
                a.visit_funs(f);
                b.visit_funs(f);
                c.visit_funs(f)
            }
            Expr::Let(_, a, b) | Expr::BinOp(_, a, b) => {
                a.visit_funs(f);
                b.visit_funs(f)
            }
        }
    }
}

/// The generation of the Lean pretty-printer.
struct Printer<'a, 'b> {
    ctx: &'b LeanCtx<'a>,
    /// The name of each function we generate.
    names: HashMap<FunDeclId, String>,
    /// The number of parameters of the functions and variables we know of, to tell partial
    /// applications from calls. Calls of other variables are assumed to be total.
    arities: HashMap<String, usize>,
}

fn indent(n: usize) -> String {
    " ".repeat(n)
}

impl Printer<'_, '_> {
    fn fun(&mut self, out: &mut String, fun: &ir::Fun, recursive: bool) {
        let n_vars = (fun.sig.inputs.iter().chain([&fun.sig.output]))
            .map(max_var)
            .chain(fun.sig.ty_params.iter().map(|v| v.index() + 1))
            .max()
            .unwrap_or(0);
        let ty_names = (0..n_vars).map(|i| format!("T{i}")).collect_vec();
        let ty = |ty: &Ty| self.ctx.ty_to_lean(ty, Scope::Normal, &ty_names);
        let _ = write!(
            out,
            "{}def {}",
            if recursive { "partial " } else { "" },
            self.names[&fun.id]
        );
        if !fun.sig.ty_params.is_empty() {
            let params = fun.sig.ty_params.iter().map(|v| &ty_names[v.index()]);
            let _ = write!(out, " {{{} : Type}}", params.format(" "));
        }
        for (pat, input) in fun.params.iter().zip(&fun.sig.inputs) {
            let name = match pat {
                Pat::Var(name) => name.as_str(),
                Pat::Wildcard | Pat::Literal(ir::Literal::Unit) => "_",
                _ => panic!("unsupported parameter: {pat:?}"),
            };
            if let (Pat::Var(name), Ty::Fun(inputs, _)) = (pat, input) {
                self.arities.insert(name.clone(), inputs.len());
            }
            let _ = write!(out, " ({name} : {})", ty(input));
        }
        let _ = writeln!(out, " : PrintM {} := do", super::paren(ty(&fun.sig.output)));
        self.stmts(out, &fun.body, 2);
        out.push('\n');
    }

    /// Writes `e` as the statements of a `do` block, indented by `n`.
    fn stmts(&mut self, out: &mut String, e: &Expr, n: usize) {
        match e {
            Expr::Let(pat, value, body) => {
                if let (Pat::Var(name), Expr::Lambda(params, _)) = (pat, &**value) {
                    self.arities.insert(name.clone(), params.len());
                }
                let value = self.value(value, n);
                let _ = writeln!(out, "{}let {} := {value}", indent(n), self.pat(pat));
                self.stmts(out, body, n)
            }
            Expr::Seq(es) => {
                let (last, es) = es.split_last().unwrap();
                for e in es {
                    self.stmts(out, e, n);
                }
                self.stmts(out, last, n)
            }
            Expr::If(cond, then, els) => {
                let cond = self.value(cond, n);
                let _ = writeln!(out, "{}if {cond} then", indent(n));
                self.stmts(out, then, n + 2);
                let _ = writeln!(out, "{}else", indent(n));
                self.stmts(out, els, n + 2);
            }
            Expr::Match(scrutinee, arms) => {
                let scrutinee = self.value(scrutinee, n);
                let _ = writeln!(out, "{}match {scrutinee} with", indent(n));
                for (pat, e) in arms {
                    let _ = writeln!(out, "{}| {} =>", indent(n), self.pat(pat));
                    self.stmts(out, e, n + 4);
                }
            }
            Expr::Call(..) => {
                // The last nested action is the call itself.
                let call = self.value(e, n);
                let call = match call.strip_prefix("(← ") {
                    Some(call) => call.strip_suffix(')').unwrap().to_string(),
                    None => format!("pure {call}"),
                };
                let _ = writeln!(out, "{}{call}", indent(n));
            }
            Expr::Panic => {
                let _ = writeln!(out, "{}throw \"unreachable\"", indent(n));
            }
            e => {
                let value = self.value(e, n);
                let _ = writeln!(out, "{}pure {value}", indent(n));
            }
        }
    }

    /// The term for `e`, in the statement of a `do` block indented by `n`. It contains a nested
    /// action for each call.
    fn value(&mut self, e: &Expr, n: usize) -> String {
        match e {
            Expr::Var(name) => name.clone(),
            Expr::Literal(lit) => literal(lit),
            Expr::Fun(id) => format!("Print.{}", self.names[id]),
            Expr::Call(f, args) => {
                let arity = match &**f {
                    Expr::Fun(id) => self.arities[&format!("Print.{}", self.names[id])],
                    // Library functions may come with explicit arguments, e.g. `f (I := Id)`.
                    Expr::Var(name) => (self.arities.get(name.split(' ').next().unwrap()))
                        .copied()
                        .unwrap_or(args.len()),
                    _ => args.len(),
                };
                let f = self.value(f, n);
                let args = args.iter().map(|e| self.value(e, n)).collect_vec();
                let (args, rest) = args.split_at(arity.min(args.len()));
                let call = format!("{f} {}", args.iter().map(|a| paren_term(a)).format(" "));
                if args.len() < arity {
                    format!("({call})")
                } else if rest.is_empty() {
                    format!("(← {call})")
                } else {
                    format!(
                        "(← (← {call}) {})",
                        rest.iter().map(|a| paren_term(a)).format(" ")
                    )
                }
            }
            // Newtypes are represented by their contents.
            Expr::Adt(id, None, fields)
                if let Some(decl) = self.ctx.decls.get(id)
                    && let ir::DeclKind::Alias(_) = decl.kind =>
            {
                self.value(&fields[0], n)
            }
            Expr::Adt(id, variant, fields) => {
                let constructor = match variant {
                    Some(variant) => self.ctx.constructor(*id, *variant),
                    None => format!("{}.mk", self.ctx.namespace(*id)),
                };
                let fields = fields
                    .iter()
                    .map(|e| paren_term(&self.value(e, n)))
                    .collect_vec();
                match fields.is_empty() {
                    true => constructor,
                    false => format!("({constructor} {})", fields.join(" ")),
                }
            }
            Expr::Tuple(es) => format!("({})", es.iter().map(|e| self.value(e, n)).format(", ")),
            Expr::List(es) => format!("#[{}]", es.iter().map(|e| self.value(e, n)).format(", ")),
            Expr::Field(e, id, field) => {
                let ir::DeclKind::Struct(fields) = &self.ctx.decls[id].kind else {
                    unreachable!()
                };
                let f = &fields[field.index()];
                let e = format!(
                    "({}.{} {})",
                    self.ctx.namespace(*id),
                    field_name(&f.field, field.index()),
                    paren_term(&self.value(e, n))
                );
                self.ctx.instances_to_generic(&e, &f.ty).unwrap_or(e)
            }
            Expr::TupleField {
                tuple,
                arity,
                field,
            } => {
                // Lean tuples are nested pairs: `(a, b, c)` is `(a, (b, c))`.
                let mut e = self.value(tuple, n);
                for _ in 0..*field {
                    e = format!("(Prod.snd {})", paren_term(&e));
                }
                if field + 1 < *arity {
                    e = format!("(Prod.fst {})", paren_term(&e));
                }
                e
            }
            Expr::BinOp(op, a, b) => {
                let (a, b) = (self.value(a, n), self.value(b, n));
                let op = match op {
                    BinOp::Eq => return format!("({a} == {b})"),
                    BinOp::Ne => return format!("({a} != {b})"),
                    BinOp::Lt => return format!("(decide ({a} < {b}))"),
                    BinOp::Le => return format!("(decide ({a} ≤ {b}))"),
                    BinOp::Gt => return format!("(decide ({a} > {b}))"),
                    BinOp::Ge => return format!("(decide ({a} ≥ {b}))"),
                    BinOp::Add(_) => "+",
                    BinOp::Sub(_) => "-",
                    BinOp::Mul(_) => "*",
                    BinOp::Div(_) => "/",
                    BinOp::Rem(_) => "%",
                    op => panic!("unsupported operator: {op:?}"),
                };
                format!("({a} {op} {b})")
            }
            Expr::Not(e) => format!("(!{})", paren_term(&self.value(e, n))),
            Expr::Panic => "(← throw \"unreachable\")".to_string(),
            Expr::Lambda(params, body) => {
                // The monad of the body of let-bound lambdas wouldn't be known otherwise.
                let params = params.iter().map(|p| self.pat(p)).format(" ");
                let mut out = format!("(fun {params} => show PrintM _ from do\n");
                self.stmts(&mut out, body, n + 4);
                close(out)
            }
            // The other expressions are statements, which we put in a nested `do` block.
            e => {
                let mut out = "(← do\n".to_string();
                self.stmts(&mut out, e, n + 4);
                close(out)
            }
        }
    }

    fn pat(&self, pat: &Pat) -> String {
        match pat {
            Pat::Wildcard => "_".to_string(),
            Pat::Var(name) => name.clone(),
            Pat::Literal(lit) => literal(lit),
            Pat::Variant(id, variant, fields) => {
                let constructor = self.ctx.constructor(*id, *variant);
                match fields.is_empty() {
                    true => constructor,
                    false => format!(
                        "({constructor} {})",
                        fields.iter().map(|p| self.pat(p)).format(" ")
                    ),
                }
            }
            Pat::Tuple(pats) => format!("({})", pats.iter().map(|p| self.pat(p)).format(", ")),
            Pat::Nil => "#[]".to_string(),
        }
    }
}

/// Closes the parenthesis of a multi-line term.
fn close(mut out: String) -> String {
    out.truncate(out.trim_end().len());
    out.push(')');
    out
}

/// Wraps a term in parentheses if it isn't atomic.
fn paren_term(e: &str) -> String {
    let atomic = e.starts_with(['(', '#', '"', '\''])
        || e.chars().all(|c| c.is_alphanumeric() || "_.'".contains(c));
    if atomic {
        e.to_string()
    } else {
        format!("({e})")
    }
}

/// The number of type variables `ty` refers to, i.e. one more than the largest one.
fn max_var(ty: &Ty) -> usize {
    let mut n = 0;
    super::walk_ty(ty, &mut |ty| {
        if let Ty::Var(i) = ty {
            n = n.max(i + 1)
        }
    });
    n
}

fn literal(lit: &ir::Literal) -> String {
    match lit {
        ir::Literal::Bool(b) => b.to_string(),
        ir::Literal::Int(n) if *n < 0 => format!("({n})"),
        ir::Literal::Int(n) => n.to_string(),
        ir::Literal::BigInt(n) => n.clone(),
        ir::Literal::Char(c) => format!("'{}'", escape(&c.to_string(), '\'')),
        ir::Literal::Str(s) => format!("\"{}\"", escape(s, '"')),
        ir::Literal::Unit => "()".to_string(),
    }
}

/// Escapes a Lean string or character literal delimited by `quote`.
fn escape(s: &str, quote: char) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            '\\' => out += "\\\\",
            '\n' => out += "\\n",
            '\t' => out += "\\t",
            '\r' => out += "\\r",
            c if c == quote => {
                out.push('\\');
                out.push(c)
            }
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

/// The implementations of the library functions in `Charon/PrintUtils.lean`, with their number of
/// parameters.
#[rustfmt::skip]
const LIB_FUNS: &[(LibFun, &str, usize)] = &[
    (LibFun::ListLen, "listLen", 1),
    (LibFun::ListRepeat, "listRepeat", 2),
    (LibFun::ListEnumerate, "listEnumerate", 1),
    (LibFun::ListFilter, "listFilter", 2),
    (LibFun::ListFind, "listFind", 2),
    (LibFun::ListFindMap, "listFindMap", 2),
    (LibFun::ListMap, "listMap", 2),
    (LibFun::ListAny, "listAny", 2),
    (LibFun::ListSkip, "listSkip", 2),
    (LibFun::ListTake, "listTake", 2),
    (LibFun::ListZip, "listZip", 2),
    (LibFun::ListNthOpt, "listNthOpt", 2),
    (LibFun::ItemIdMapGet, "itemIdMapGet", 2),
    (LibFun::IndexMapGet, "indexMapGet", 2),
    (LibFun::IndexMapIsEmpty, "indexMapIsEmpty", 1),
    (LibFun::IndexMapValues, "indexMapValues", 1),
    (LibFun::IndexMapBindings, "indexMapBindings", 1),
    (LibFun::ItemMapGet, "itemMapGet", 2),
    (LibFun::ItemMapValues, "itemMapValues", 1),
    (LibFun::ItemMapBindings, "itemMapBindings", 1),
    (LibFun::IdToInt, "idToInt", 1),
    (LibFun::IdFromInt, "idFromInt", 1),
    (LibFun::PrettyBool, "prettyBool", 3),
    (LibFun::PrettyChar, "prettyChar", 3),
    (LibFun::PrettyInt, "prettyInt", 3),
    (LibFun::PrettyBigInt, "prettyBigInt", 3),
    (LibFun::PrettyStr, "prettyStr", 3),
    (LibFun::FmtCtxBinderDepth, "fmtCtxBinderDepth", 1),
    (LibFun::FmtCtxBoundParam, "fmtCtxBoundParam", 3),
    (LibFun::FmtCtxCurrentFieldName, "fmtCtxCurrentFieldName", 4),
    (LibFun::FmtCtxCurrentVariantName, "fmtCtxCurrentVariantName", 3),
    (LibFun::FmtCtxGetCrate, "fmtCtxGetCrate", 1),
    (LibFun::FmtCtxHideStorageStatements, "fmtCtxHideStorageStatements", 1),
    (LibFun::FmtCtxIncludeLayouts, "fmtCtxIncludeLayouts", 1),
    (LibFun::FmtCtxIncludeSafety, "fmtCtxIncludeSafety", 1),
    (LibFun::FmtCtxIncreaseIndent, "fmtCtxIncreaseIndent", 1),
    (LibFun::FmtCtxJoinWith, "fmtCtxJoinWith", 5),
    (LibFun::FmtCtxList, "fmtCtxList", 5),
    (LibFun::FmtCtxLocalName, "fmtCtxLocalName", 2),
    (LibFun::FmtCtxNewline, "fmtCtxNewline", 2),
    (LibFun::FmtCtxNoGenerics, "fmtCtxNoGenerics", 1),
    (LibFun::FmtCtxPushAnonymizedParams, "fmtCtxPushAnonymizedParams", 2),
    (LibFun::FmtCtxPushBoundRegions, "fmtCtxPushBoundRegions", 2),
    (LibFun::FmtCtxPushParams, "fmtCtxPushParams", 2),
    (LibFun::FmtCtxQuoted, "fmtCtxQuoted", 3),
    (LibFun::FmtCtxSetCurrentType, "fmtCtxSetCurrentType", 2),
    (LibFun::FmtCtxSetGenerics, "fmtCtxSetGenerics", 2),
    (LibFun::FmtCtxSetLinePrefix, "fmtCtxSetLinePrefix", 2),
    (LibFun::FmtCtxSetLocals, "fmtCtxSetLocals", 2),
    (LibFun::EscapeChar, "escapeChar", 1),
    (LibFun::EscapeStr, "escapeStr", 1),
    (LibFun::HexByte, "hexByte", 1),
    (LibFun::SafetyComment, "safetyComment", 3),
    (LibFun::StrChars, "strChars", 1),
    (LibFun::StrLines, "strLines", 1),
    (LibFun::TyAsTupleFields, "tyAsTupleFields", 2),
    (LibFun::TyIsUnit, "tyIsUnit", 1),
    (LibFun::CrateGetItem, "crateGetItem", 2),
    (LibFun::CrateItemShortName, "crateItemShortName", 2),
    (LibFun::DeclarationGroupGetIds, "declarationGroupGetIds", 1),
    (LibFun::TraitDeclRefSplitSelf, "traitDeclRefSplitSelf", 1),
];

/// The Lean library, as the target of the lowering.
struct LeanLib<'a, 'b>(&'b LeanCtx<'a>);

impl lower::Target for LeanLib<'_, '_> {
    fn reserved(&self) -> Vec<&'static str> {
        [super::LEAN_KEYWORDS, &["pure", "throw", "decide"]].concat()
    }

    fn lib(&self, f: LibFun, idx: Option<TypeDeclId>, _names: &mut lower::Names) -> Expr {
        let (_, name, _) = LIB_FUNS.iter().find(|(g, ..)| *g == f).unwrap();
        match (f, idx) {
            // Lean can't infer the index type of these from their arguments.
            (LibFun::ItemMapBindings | LibFun::IdFromInt, Some(idx)) => {
                let idx = self.0.ty_to_lean(&Ty::Adt(idx, vec![]), Scope::Normal, &[]);
                Expr::Var(format!("Print.{name} (I := {idx})"))
            }
            _ => Expr::Var(format!("Print.{name}")),
        }
    }
}
