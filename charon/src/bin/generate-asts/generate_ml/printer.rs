//! Generate the OCaml pretty-printer from the IR of the Rust one.
use super::GenerateCtx;
use super::util::make_ocaml_ident;
use crate::ir;
use crate::lower;
use anyhow::Result;
use charon_lib::ast::*;
use charon_lib::name_matcher::Pattern;
use itertools::Itertools;
use std::collections::{HashMap, HashSet};

impl GenerateCtx<'_> {
    /// The name of the functions on values of this type, e.g. `ty` in `ty_pretty`.
    fn self_ty_name(&self, ty: &Ty) -> String {
        match ty.kind() {
            TyKind::Adt(tref) => match tref.as_builtin() {
                Some(BuiltinAdt::Tuple) => "tuple".to_string(),
                Some(BuiltinAdt::Str) => "str".to_string(),
                Some(BuiltinAdt::Box) => self.self_ty_name(&tref.generics.types[0]),
                None => {
                    let base = self.type_decl_name(tref.id);
                    let args = tref
                        .generics
                        .types
                        .iter()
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

    /// The name of the functions on values of this type, without its type arguments.
    fn type_decl_name(&self, id: TypeDeclId) -> String {
        match self.crate_data.type_decls.get(id) {
            Some(tdecl) => match self.type_to_ocaml_ident_raw(tdecl) {
                (name, Some((_, module))) => format!("{}_{name}", module.to_lowercase()),
                (name, None) => name,
            },
            None => make_ocaml_ident(self.crate_data.item_name(id).short_str().unwrap()),
        }
    }

    /// The type that a method is defined on.
    fn self_ty<'a>(&'a self, decl: &'a FunDecl) -> Option<&'a Ty> {
        match &decl.src {
            FunSource::InherentImpl { self_ty } => Some(self_ty),
            FunSource::TraitImpl { impl_ref, .. } => Some(
                &self.crate_data.trait_impls[impl_ref.id]
                    .impl_trait
                    .generics
                    .types[0],
            ),
            _ => None,
        }
    }

    /// The name of a function, qualified with the type or trait it is defined on, or its
    /// `charon::rename`.
    fn qualified_fun_name(&self, id: FunDeclId) -> String {
        let decl = &self.crate_data.fun_decls[id];
        if let Some(name) = &decl.item_meta.attr_info.rename {
            return name.clone();
        }
        let name = decl.item_meta.name.short_str().unwrap();
        let prefix = match &decl.src {
            FunSource::TraitDefault { trait_ref, .. } => {
                make_ocaml_ident(self.crate_data.item_name(trait_ref.id).short_str().unwrap())
            }
            _ => match self.self_ty(decl) {
                Some(self_ty) => self.self_ty_name(self_ty),
                None => return make_ocaml_ident(name),
            },
        };
        format!("{prefix}_{name}")
    }

    pub fn printer_to_ocaml(&self) -> Result<String> {
        let (funs, prims) = lower::lower_printer(self.crate_data, &self.ir)?;
        let printer = Printer::new(self, &funs, prims);
        let funs = funs.iter().map(|fun| printer.fun_to_ocaml(fun)).join("");
        // The primitives on ids that the printers use.
        let used: HashSet<&String> = printer.names.values().collect();
        let ids = self
            .ir
            .decls
            .values()
            .filter(|decl| matches!(decl.kind, ir::DeclKind::Id))
            .map(|decl| decl.tdecl.def_id)
            .sorted_by_key(|id| self.type_decl_name(*id));
        let prims = ids.flat_map(|id| {
            let name = self.type_decl_name(id);
            let ty = self.type_to_ocaml_name(&ir::Ty::Adt(id, vec![]));
            let module = self.id_module(id);
            [
                (
                    format!("{name}_index"),
                    format!("(id : {ty}) : int = {module}.to_int id"),
                ),
                (
                    format!("{name}_new"),
                    format!("(i : int) : {ty} = {module}.of_int i"),
                ),
                (
                    format!("{name}_is_zero"),
                    format!("(id : {ty}) : bool = {module}.to_int id = 0"),
                ),
            ]
        });
        let prims = prims
            .filter(|(name, _)| used.contains(name))
            .map(|(name, def)| format!("\nand {name} {def}\n"));
        // The printers and the primitives on ids are one recursive group.
        let group = funs + &prims.collect::<String>();
        Ok(format!("let rec{}", group.strip_prefix("\nand").unwrap()))
    }

    /// The OCaml module of an id type.
    fn id_module(&self, id: TypeDeclId) -> String {
        let module = self.crate_data.item_name(id).short_str().unwrap();
        match self.ambiguous_types.get(&id) {
            Some((generated, _)) => format!("{generated}.{module}"),
            None => module.to_string(),
        }
    }
}

/// The generation of the OCaml pretty-printer.
struct Printer<'a, 'b> {
    ctx: &'b GenerateCtx<'a>,
    /// The name of each function the generated code defines or uses.
    names: HashMap<FunDeclId, String>,
    /// The names of these functions.
    fun_names: HashSet<String>,
    /// The field names that several record types have.
    ambiguous_labels: HashSet<String>,
}

impl<'a, 'b> Printer<'a, 'b> {
    /// Name the translated functions and the `Pretty` impls after the type or trait they are
    /// defined on, and the other primitives after their method, unless that is ambiguous or a
    /// keyword.
    fn new(ctx: &'b GenerateCtx<'a>, funs: &[ir::Fun], prims: HashSet<FunDeclId>) -> Self {
        let krate = ctx.crate_data;
        let mut names: HashMap<FunDeclId, String> = funs
            .iter()
            .map(|fun| (fun.id, ctx.qualified_fun_name(fun.id)))
            .collect();
        let translated: HashSet<String> = names.values().cloned().collect();
        let mut prims_by_name: HashMap<&str, Vec<FunDeclId>> = HashMap::new();
        let list_funs: Vec<(Pattern, &str)> = lower::PRINTER_LIST_FUNS
            .iter()
            .map(|(pat, ocaml)| (Pattern::parse(pat).unwrap(), *ocaml))
            .collect();
        for id in prims {
            let decl = &krate.fun_decls[id];
            if let Some((_, ocaml)) = list_funs
                .iter()
                .find(|(pat, _)| pat.matches(krate, &decl.item_meta.name))
            {
                names.insert(id, ocaml.to_string());
            } else if decl.item_meta.attr_info.rename.is_some()
                || matches!(&decl.src, FunSource::TraitImpl { trait_ref, .. } if lower::is_pretty(krate, trait_ref.id))
            {
                names.insert(id, ctx.qualified_fun_name(id));
            } else {
                prims_by_name
                    .entry(decl.item_meta.name.short_str().unwrap())
                    .or_default()
                    .push(id);
            }
        }
        for (name, ids) in prims_by_name {
            // Methods of types with the same OCaml type constructor are the same OCaml function.
            // The methods of ids are always qualified by their id type.
            let mut on_id = false;
            let self_ty_names: HashMap<FunDeclId, Option<String>> = ids
                .iter()
                .map(|&id| {
                    let name =
                        ctx.self_ty(&krate.fun_decls[id])
                            .map(|self_ty| match ctx.ir.ty(self_ty) {
                                ir::Ty::Adt(id, _) => {
                                    on_id |=
                                        ctx.ir.decls.get(&id).is_some_and(|decl| {
                                            matches!(decl.kind, ir::DeclKind::Id)
                                        });
                                    ctx.type_decl_name(id)
                                }
                                ir::Ty::List(_) => "list".to_string(),
                                ir::Ty::IndexMap(..) => "index_map".to_string(),
                                ir::Ty::Pairs(..) => "pairs".to_string(),
                                ty => ctx.type_to_ocaml_name(&ty),
                            });
                    (id, name)
                })
                .collect();
            let ident = make_ocaml_ident(name);
            let qualify = on_id
                || self_ty_names.values().collect::<HashSet<_>>().len() > 1
                || ident != name
                || translated.contains(&ident);
            for (id, self_ty_name) in self_ty_names {
                let name = match self_ty_name {
                    _ if !qualify => ident.clone(),
                    Some(self_ty_name) => format!("{self_ty_name}_{name}"),
                    None => ctx.qualified_fun_name(id),
                };
                names.insert(id, name);
            }
        }
        let fun_names = names.values().cloned().collect();
        let labels = ctx
            .ir
            .decls
            .values()
            .filter_map(|decl| match &decl.kind {
                ir::DeclKind::Struct(fields) => Some(fields),
                _ => None,
            })
            .flatten()
            .filter(|f| !f.field.is_positional)
            .map(|f| f.field.renamed_name().to_string());
        let ambiguous_labels = labels.duplicates().collect();
        Printer {
            ctx,
            names,
            fun_names,
            ambiguous_labels,
        }
    }

    /// The type of the records of a struct, with unknown arguments.
    fn record_type(&self, id: TypeDeclId) -> String {
        let tdecl = self.ctx.ir.decls[&id].tdecl;
        let args = match tdecl.generics.types.len() {
            0 => String::new(),
            1 => "_ ".to_string(),
            n => format!("({}) ", vec!["_"; n].join(", ")),
        };
        args + &self.ctx.type_to_ocaml_ident(tdecl)
    }

    /// The name of a local variable, primed if it would shadow a function.
    fn local(&self, name: &str) -> String {
        let ident = make_ocaml_ident(name);
        if self.fun_names.contains(&ident) {
            format!("{ident}'")
        } else {
            ident
        }
    }

    /// A function applied to its dictionaries. The functions with an `Idx` bound are in the
    /// `IdxPrims` functor, applied to the module of the id type.
    fn fun_app(&self, id: FunDeclId, dicts: &[ir::Dict]) -> String {
        let mut f = self.names[&id].clone();
        let mut args = vec![];
        let mut idx = None;
        for dict in dicts {
            match dict {
                ir::Dict::Idx(ty) => {
                    assert!(idx.is_none_or(|idx| idx == ty), "two id types");
                    idx = Some(ty);
                }
                dict => args.push(self.dict_to_ocaml(dict)),
            }
        }
        if let Some(ty) = idx {
            let module = self.ctx.id_module(*ty);
            f = format!("(let module I = IdxPrims ({module}) in I.{f})");
        }
        self.app(f, args)
    }

    fn dict_to_ocaml(&self, dict: &ir::Dict) -> String {
        match dict {
            ir::Dict::Impl(id, dicts) => self.fun_app(*id, dicts),
            ir::Dict::Var(name) => self.local(name),
            ir::Dict::Idx(_) => unreachable!("an `Idx` bound is not passed as a value"),
        }
    }

    fn callee_to_ocaml(&self, callee: &ir::Callee) -> String {
        match callee {
            ir::Callee::Fun(id, dicts) => self.fun_app(*id, dicts),
            ir::Callee::Var(name) => self.local(name),
        }
    }

    /// The application of `f` to `args`.
    fn app(&self, f: String, args: impl IntoIterator<Item = String>) -> String {
        let args = args.into_iter().collect_vec();
        if args.is_empty() {
            f
        } else {
            format!("({f} {})", args.join(" "))
        }
    }

    /// The name of a constructor of an enum.
    fn variant_name(&self, id: TypeDeclId, variant: VariantId) -> String {
        let TypeDeclKind::Enum(variants) = &self.ctx.crate_data.type_decls[id].kind else {
            panic!("not an enum: {id}")
        };
        let variant = &variants[variant];
        if self.ctx.ir.decls.contains_key(&id) {
            variant.renamed_name().to_string()
        } else {
            variant.name.clone()
        }
    }

    fn literal_to_ocaml(&self, lit: &ir::Literal) -> String {
        match lit {
            ir::Literal::Bool(b) => b.to_string(),
            ir::Literal::Int(n) if *n < 0 => format!("({n})"),
            ir::Literal::Int(n) => n.to_string(),
            ir::Literal::BigInt(n) => format!("(Z.of_string \"{n}\")"),
            ir::Literal::Char(c) => format!("(Uchar.of_int {})", *c as u32),
            ir::Literal::Str(s) => {
                let escaped: String = s
                    .chars()
                    .map(|c| match c {
                        '"' => "\\\"".to_string(),
                        '\\' => "\\\\".to_string(),
                        '\n' => "\\n".to_string(),
                        c => c.to_string(),
                    })
                    .collect();
                format!("\"{escaped}\"")
            }
            ir::Literal::Unit => "()".to_string(),
        }
    }

    fn pat_to_ocaml(&self, pat: &ir::Pat) -> String {
        match pat {
            ir::Pat::Wildcard => "_".to_string(),
            ir::Pat::Var(name) => self.local(name),
            ir::Pat::Literal(lit) => self.literal_to_ocaml(lit),
            ir::Pat::Variant(id, variant, fields) => {
                let name = self.variant_name(*id, *variant);
                if fields.is_empty() {
                    name
                } else if fields.iter().all(|p| matches!(p, ir::Pat::Wildcard)) {
                    format!("{name} _")
                } else {
                    let fields = fields.iter().map(|p| self.pat_to_ocaml(p)).join(", ");
                    format!("{name} ({fields})")
                }
            }
            ir::Pat::Tuple(pats) => {
                format!("({})", pats.iter().map(|p| self.pat_to_ocaml(p)).join(", "))
            }
        }
    }

    fn expr_to_ocaml(&self, e: &ir::Expr) -> String {
        match e {
            ir::Expr::Var(name) => self.local(name),
            ir::Expr::Literal(lit) => self.literal_to_ocaml(lit),
            ir::Expr::Call(callee, args) => {
                let args = if args.is_empty() {
                    vec!["()".to_string()]
                } else {
                    args.iter().map(|e| self.expr_to_ocaml(e)).collect()
                };
                format!("({} {})", self.callee_to_ocaml(callee), args.join(" "))
            }
            ir::Expr::Fun(callee) => self.callee_to_ocaml(callee),
            ir::Expr::Adt(id, Some(variant), fields) => {
                let name = self.variant_name(*id, *variant);
                if fields.is_empty() {
                    name
                } else {
                    let fields = fields.iter().map(|e| self.expr_to_ocaml(e)).join(", ");
                    format!("({name} ({fields}))")
                }
            }
            ir::Expr::Adt(id, None, fields) => match &self.ctx.ir.decls[id].kind {
                ir::DeclKind::Struct(decl_fields)
                    if decl_fields.iter().all(|f| !f.field.is_positional) =>
                {
                    let fields = decl_fields
                        .iter()
                        .zip(fields)
                        .map(|(f, e)| {
                            format!("{} = {}", f.field.renamed_name(), self.expr_to_ocaml(e))
                        })
                        .join("; ");
                    format!("({{ {fields} }} : {})", self.record_type(*id))
                }
                // Structs with positional fields are tuples.
                ir::DeclKind::Struct(_) => {
                    format!(
                        "({})",
                        fields.iter().map(|e| self.expr_to_ocaml(e)).join(", ")
                    )
                }
                _ => panic!("unsupported struct value of type {id}"),
            },
            ir::Expr::Tuple(es) => {
                format!("({})", es.iter().map(|e| self.expr_to_ocaml(e)).join(", "))
            }
            ir::Expr::List(es) => {
                format!("[{}]", es.iter().map(|e| self.expr_to_ocaml(e)).join("; "))
            }
            ir::Expr::Field(e, id, field) => {
                let ir::DeclKind::Struct(fields) = &self.ctx.ir.decls[id].kind else {
                    unreachable!()
                };
                let f = &fields[field.index()].field;
                if f.is_positional {
                    // Structs with positional fields are tuples.
                    self.tuple_field(e, fields.len(), field.index())
                } else if self.ambiguous_labels.contains(f.renamed_name()) {
                    // Say which record type has this label.
                    format!(
                        "({} : {}).{}",
                        self.expr_to_ocaml(e),
                        self.record_type(*id),
                        f.renamed_name()
                    )
                } else {
                    format!("{}.{}", self.expr_to_ocaml(e), f.renamed_name())
                }
            }
            ir::Expr::TupleField(e, arity, i) => self.tuple_field(e, *arity, *i),
            ir::Expr::Match(e, arms) => {
                let arms = arms
                    .iter()
                    .map(|(p, e)| {
                        format!("| {} -> {}", self.pat_to_ocaml(p), self.expr_to_ocaml(e))
                    })
                    .join(" ");
                format!("(match {} with {arms})", self.expr_to_ocaml(e))
            }
            ir::Expr::If(c, a, b) if matches!(**b, ir::Expr::Literal(ir::Literal::Unit)) => {
                format!(
                    "(if {} then {})",
                    self.expr_to_ocaml(c),
                    self.expr_to_ocaml(a)
                )
            }
            ir::Expr::If(c, a, b) => format!(
                "(if {} then {} else {})",
                self.expr_to_ocaml(c),
                self.expr_to_ocaml(a),
                self.expr_to_ocaml(b)
            ),
            ir::Expr::Let(p, e, body) => format!(
                "(let {} = {} in {})",
                self.pat_to_ocaml(p),
                self.expr_to_ocaml(e),
                self.expr_to_ocaml(body)
            ),
            ir::Expr::Seq(es) => {
                format!("({})", es.iter().map(|e| self.expr_to_ocaml(e)).join("; "))
            }
            ir::Expr::Lambda(params, body) => {
                let params = params.iter().map(|p| self.local(p)).join(" ");
                format!("(fun {params} -> {})", self.expr_to_ocaml(body))
            }
            ir::Expr::BinOp(op, a, b) => {
                let op = match op {
                    BinOp::Eq => "=",
                    BinOp::Ne => "<>",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    BinOp::Add(_) => "+",
                    BinOp::Sub(_) => "-",
                    BinOp::Mul(_) => "*",
                    BinOp::Div(_) => "/",
                    BinOp::Rem(_) => "mod",
                    _ => panic!("unsupported operator: {op:?}"),
                };
                format!("({} {op} {})", self.expr_to_ocaml(a), self.expr_to_ocaml(b))
            }
            ir::Expr::Not(e) => format!("(not {})", self.expr_to_ocaml(e)),
            ir::Expr::Panic => "(failwith \"unreachable\")".to_string(),
        }
    }

    fn tuple_field(&self, e: &ir::Expr, arity: usize, i: usize) -> String {
        if arity == 2 {
            let proj = if i == 0 { "fst" } else { "snd" };
            format!("({proj} {})", self.expr_to_ocaml(e))
        } else {
            let vars = (0..arity).map(|j| format!("x{j}")).join(", ");
            format!("(match {} with ({vars}) -> x{i})", self.expr_to_ocaml(e))
        }
    }

    fn charon_ty_to_ocaml(&self, ty: &Ty) -> String {
        if ty.is_unit() {
            "unit".to_string()
        } else {
            self.ctx.type_to_ocaml_name(&self.ctx.ir.ty(ty))
        }
    }

    /// The OCaml type of a parameter of type `ty`.
    fn input_ty_to_ocaml(&self, ty: &Ty) -> String {
        if lower::is_writing_ctx(self.ctx.crate_data, ty) {
            "fmt_ctx -> Format.formatter".to_string()
        } else {
            self.charon_ty_to_ocaml(ty)
        }
    }

    /// The function types of the type parameters that are closures.
    fn closure_tys(&self, generics: &GenericParams) -> HashMap<TypeVarId, String> {
        let krate = self.ctx.crate_data;
        let mut tys = HashMap::new();
        for clause in &generics.trait_clauses {
            let pred = &clause.trait_.skip_binder;
            if lower::is_fn_trait(krate, pred.id)
                && let TyKind::TypeVar(DeBruijnVar::Free(var) | DeBruijnVar::Bound(_, var)) =
                    pred.generics.types[0].kind()
                && let Some(args) = pred.generics.types[1].as_adt()
            {
                // The output is constrained on `FnOnce`, which is this clause or a parent of it.
                let output = generics
                    .trait_type_constraints
                    .iter()
                    .find(|cstr| root_clause(&cstr.skip_binder.trait_ref) == Some(clause.clause_id))
                    .map_or("unit".to_string(), |cstr| {
                        self.charon_ty_to_ocaml(&cstr.skip_binder.ty)
                    });
                let args = args
                    .generics
                    .types
                    .iter()
                    .map(|ty| self.input_ty_to_ocaml(ty));
                let args = if args.len() == 0 {
                    vec!["unit".to_string()]
                } else {
                    args.collect()
                };
                tys.insert(*var, format!("({} -> {output})", args.join(" -> ")));
            }
        }
        tys
    }

    fn fun_to_ocaml(&self, fun: &ir::Fun) -> String {
        let decl = &self.ctx.crate_data.fun_decls[fun.id];
        let name = &self.names[&fun.id];
        let output = self.charon_ty_to_ocaml(&decl.signature.output);
        let dicts = decl
            .generics
            .trait_clauses
            .iter()
            .filter(|clause| lower::is_pretty(self.ctx.crate_data, clause.trait_.skip_binder.id))
            .map(|clause| {
                let self_ty = self.charon_ty_to_ocaml(&clause.trait_.skip_binder.generics.types[0]);
                format!("({self_ty} -> fmt_ctx -> Format.formatter -> unit)")
            });
        let closure_tys = self.closure_tys(&decl.generics);
        let inputs = decl.signature.inputs.iter().map(|ty| match ty.kind() {
            TyKind::TypeVar(DeBruijnVar::Free(var) | DeBruijnVar::Bound(_, var))
                if let Some(ty) = closure_tys.get(var) =>
            {
                ty.clone()
            }
            _ => self.input_ty_to_ocaml(ty),
        });
        let ty = dicts.chain(inputs).chain([output]).join(" -> ");
        let vars = decl
            .generics
            .types
            .iter()
            .filter(|param| !closure_tys.contains_key(&param.index))
            .map(|param| format!("'a{}", param.index.index()))
            .join(" ");
        let quantifier = if vars.is_empty() {
            String::new()
        } else {
            format!("{vars}. ")
        };
        let params = fun.params.iter().map(|p| self.local(p)).join(" ");
        let body = self.expr_to_ocaml(&fun.body);
        let mut out = format!("\nand {name} : {quantifier}{ty} = fun {params} -> {body}\n");
        // The usual formatter for the types that implement `Pretty`.
        if let FunSource::TraitImpl { impl_ref, .. } = &decl.src
            && decl.generics.types.is_empty()
            && let Some(self_name) = name.strip_suffix("_pretty")
        {
            let self_ty = &self.ctx.crate_data.trait_impls[impl_ref.id]
                .impl_trait
                .generics
                .types[0];
            let self_ty = self.charon_ty_to_ocaml(self_ty);
            out += &format!(
                "\nand pp_{self_name} (env : fmt_ctx) (fmt : Format.formatter) (x : {self_ty}) : unit = {name} x env fmt\n"
            );
        }
        out
    }
}

/// The clause that this trait ref is about, through the parents of clauses.
fn root_clause(tref: &TraitRef) -> Option<TraitClauseId> {
    match &tref.kind {
        TraitRefKind::ParentClause(parent, ..) => root_clause(parent),
        TraitRefKind::Clause(DeBruijnVar::Free(id) | DeBruijnVar::Bound(_, id), _) => Some(*id),
        _ => None,
    }
}
