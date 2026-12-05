//! Generate the OCaml pretty-printer from the IR of the Rust one.
use super::GenerateCtx;
use super::util::{OCAML_KEYWORDS, make_ocaml_ident};
use crate::ir;
use crate::lower;
use anyhow::Result;
use charon_lib::ast::*;
use charon_lib::pretty::formatter::Output;
use charon_lib::pretty::print::pretty;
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
        let (funs, prims) = lower::lower_printer(self.crate_data, &self.ir, &OCamlLib(self))?;
        let c = &Printer::new(self, &funs, &prims);
        // The primitives on ids that the printers use, which the generated code implements.
        let id_prims = prims
            .iter()
            .filter_map(|&id| {
                let decl = &self.crate_data.fun_decls[id];
                let ty = self.self_ty(decl)?.as_adt()?.id;
                let name = decl.item_meta.name.short_str()?;
                let rank = ["index", "new", "is_zero"]
                    .iter()
                    .position(|n| *n == name)?;
                matches!(self.ir.decls.get(&ty)?.kind, ir::DeclKind::Id).then_some((
                    self.type_decl_name(ty),
                    rank,
                    ty,
                    name,
                    id,
                ))
            })
            .sorted()
            // The inherent and `Idx` methods of an id type have the same name.
            .dedup_by(|(name1, rank1, ..), (name2, rank2, ..)| (name1, rank1) == (name2, rank2));
        // The printers and the primitives on ids are one recursive group.
        Ok(Output::render(|out| {
            pretty! {
                "let rec ",
                for (i, fun) in funs.iter().enumerate() { if i > 0 { nl, nl, "and " }, fun },
                for (_, _, ty, name, id) in id_prims {
                    let module = self.id_module(ty);
                    let ty = self.type_to_ocaml_name(&ir::Ty::Adt(ty, vec![]));
                    nl, nl, "and ", c.names[&id], " ",
                    match name {
                        "index" => pretty! { "(id : ", ty, ") : int = ", module, ".to_int id" },
                        "new" => pretty! { "(i : int) : ", ty, " = ", module, ".of_int i" },
                        _ => pretty! { "(id : ", ty, ") : bool = ", module, ".to_int id = 0" },
                    },
                },
                nl,
            }
        }))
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
    /// Name the functions after the type or trait they are defined on.
    fn new(ctx: &'b GenerateCtx<'a>, funs: &[ir::Fun], prims: &HashSet<FunDeclId>) -> Self {
        let names: HashMap<FunDeclId, String> = funs
            .iter()
            .map(|fun| fun.id)
            .chain(prims.iter().copied())
            .map(|id| (id, ctx.qualified_fun_name(id)))
            .collect();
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

    /// Writes the type of the records of a struct, with unknown arguments.
    fn record_type(&self, out: &mut Output, id: TypeDeclId) {
        let c = self;
        let tdecl = self.ctx.ir.decls[&id].tdecl;
        let n = tdecl.generics.types.len();
        pretty! {
            if n == 1 { "_ " } else if n > 1 { "(", for _ in 0..n join with ", " { "_" }, ") " },
            c.ctx.type_to_ocaml_ident(tdecl),
        }
    }

    /// Writes the name of a variable, primed if it would shadow a function.
    fn local(&self, out: &mut Output, name: &str) {
        let c = self;
        pretty! { name, if c.fun_names.contains(name) { "'" } }
    }

    /// The name of a constructor of an enum.
    fn variant_name(&self, id: TypeDeclId, variant: VariantId) -> &'a str {
        let TypeDeclKind::Enum(variants) = &self.ctx.crate_data.type_decls[id].kind else {
            panic!("not an enum: {id}")
        };
        variants[variant].renamed_name()
    }

    /// Writes the field `i` of the tuple `e` with `arity` fields.
    fn tuple_field(&self, out: &mut Output, e: &ir::Expr, arity: usize, i: usize) {
        let c = self;
        if arity == 2 {
            pretty! { "(", if i == 0 { "fst" } else { "snd" }, " ", e, ")" }
        } else {
            pretty! {
                "(match ", e, " with (", for j in 0..arity join with ", " { "x", j }, ") -> x", i, ")",
            }
        }
    }

    /// Writes `f(x)` for each element `x` of `xs`, separated by `sep`.
    fn join_with<X>(
        &self,
        out: &mut Output,
        xs: impl IntoIterator<Item = X>,
        sep: &str,
        f: impl Fn(&Self, &mut Output, X),
    ) {
        for (i, x) in xs.into_iter().enumerate() {
            if i > 0 {
                out.write_str(sep);
            }
            f(self, out, x);
        }
    }

    fn list<'x, T: ToOCaml + ?Sized + 'x>(
        &self,
        out: &mut Output,
        sep: &str,
        xs: impl IntoIterator<Item = &'x T>,
    ) {
        self.join_with(out, xs, sep, |c, out, x| x.pretty(c, out))
    }

    fn newline(&self, out: &mut Output) {
        out.write_str("\n")
    }

    fn charon_ty_to_ocaml(&self, ty: &Ty) -> String {
        if ty.is_unit() {
            "unit".to_string()
        } else {
            self.ctx.type_to_ocaml_name(&self.ctx.ir.ty(ty))
        }
    }

    /// The function types of the type parameters that are closures.
    fn closure_tys<'g>(&self, generics: &'g GenericParams) -> HashMap<TypeVarId, ClosureTy<'g>> {
        let krate = self.ctx.crate_data;
        let mut tys = HashMap::new();
        for clause in &generics.trait_clauses {
            let pred = &clause.trait_.skip_binder;
            if lower::is_fn_trait(krate, pred.id)
                && let TyKind::TypeVar(DeBruijnVar::Free(var)) = pred.generics.types[0].kind()
                && let Some(args) = pred.generics.types[1].as_adt()
            {
                // The output is constrained on `FnOnce`, which is this clause or a parent of it.
                let output = generics
                    .trait_type_constraints
                    .iter()
                    .find(|cstr| root_clause(&cstr.skip_binder.trait_ref) == Some(clause.clause_id))
                    .map(|cstr| &cstr.skip_binder.ty);
                let args = args.generics.types.as_raw_slice();
                tys.insert(*var, ClosureTy { args, output });
            }
        }
        tys
    }
}

/// The type of a closure: its arguments, and its output if it isn't unit.
struct ClosureTy<'g> {
    args: &'g [Ty],
    output: Option<&'g Ty>,
}

/// OCaml code, which `pretty!` writes in the context `c` of the printer.
trait ToOCaml {
    fn pretty(&self, c: &Printer, out: &mut Output);
}

impl ToOCaml for str {
    fn pretty(&self, _c: &Printer, out: &mut Output) {
        out.write_str(self)
    }
}

impl ToOCaml for String {
    fn pretty(&self, _c: &Printer, out: &mut Output) {
        out.write_str(self)
    }
}

/// The printers that write themselves.
impl ToOCaml for () {
    fn pretty(&self, _c: &Printer, _out: &mut Output) {}
}

macro_rules! to_ocaml_via_display {
    ($($ty:ty),*) => {
        $(impl ToOCaml for $ty {
            fn pretty(&self, _c: &Printer, out: &mut Output) {
                write!(out, "{self}")
            }
        })*
    };
}
to_ocaml_via_display!(bool, char, i128, u32, usize);

impl ToOCaml for ClosureTy<'_> {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        pretty! {
            "(",
            if self.args.is_empty() {
                "unit",
            } else {
                for ty in self.args join with " -> " { c.charon_ty_to_ocaml(ty) },
            },
            " -> ", if let Some(ty) = self.output { c.charon_ty_to_ocaml(ty) } else { "unit" }, ")",
        }
    }
}

impl ToOCaml for ir::Literal {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        match self {
            ir::Literal::Bool(b) => pretty! { b },
            ir::Literal::Int(n) if *n < 0 => pretty! { "(", n, ")" },
            ir::Literal::Int(n) => pretty! { n },
            ir::Literal::BigInt(n) => pretty! { "(Z.of_string \"", n, "\")" },
            ir::Literal::Char(ch) => pretty! { "(Uchar.of_int ", *ch as u32, ")" },
            ir::Literal::Str(s) => pretty! {
                "\"",
                for ch in s.chars() {
                    match ch {
                        '"' => pretty! { "\\\"" },
                        '\\' => pretty! { "\\\\" },
                        '\n' => pretty! { "\\n" },
                        ch => pretty! { ch },
                    },
                },
                "\"",
            },
            ir::Literal::Unit => pretty! { "()" },
        }
    }
}

impl ToOCaml for BinOp {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        match self {
            BinOp::Eq => pretty! { "=" },
            BinOp::Ne => pretty! { "<>" },
            BinOp::Lt => pretty! { "<" },
            BinOp::Le => pretty! { "<=" },
            BinOp::Gt => pretty! { ">" },
            BinOp::Ge => pretty! { ">=" },
            BinOp::Add(_) => pretty! { "+" },
            BinOp::Sub(_) => pretty! { "-" },
            BinOp::Mul(_) => pretty! { "*" },
            BinOp::Div(_) => pretty! { "/" },
            BinOp::Rem(_) => pretty! { "mod" },
            op => panic!("unsupported operator: {op:?}"),
        }
    }
}

impl ToOCaml for ir::Pat {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        match self {
            ir::Pat::Wildcard => pretty! { "_" },
            ir::Pat::Var(name) => c.local(out, name),
            ir::Pat::Literal(lit) => pretty! { lit },
            ir::Pat::Variant(id, variant, fields) => pretty! {
                c.variant_name(*id, *variant),
                if !fields.is_empty() {
                    if fields.iter().all(|p| matches!(p, ir::Pat::Wildcard)) {
                        " _",
                    } else {
                        " (", fields join with ", ", ")",
                    },
                },
            },
            ir::Pat::Nil => pretty! { "[]" },
            ir::Pat::Tuple(pats) => pretty! { "(", pats join with ", ", ")" },
        }
    }
}

impl ToOCaml for ir::Expr {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        match self {
            ir::Expr::Var(name) => c.local(out, name),
            ir::Expr::Literal(lit) => pretty! { lit },
            ir::Expr::Call(f, args) => pretty! {
                "(", f, " ", if args.is_empty() { "()" } else { args join with " " }, ")",
            },
            ir::Expr::Fun(id, clauses) => pretty! {
                if clauses.is_empty() {
                    c.names[id],
                } else {
                    "(", c.names[id], " ", clauses join with " ", ")",
                },
            },
            ir::Expr::Adt(id, Some(variant), fields) => pretty! {
                if fields.is_empty() {
                    c.variant_name(*id, *variant),
                } else {
                    "(", c.variant_name(*id, *variant), " (", fields join with ", ", "))",
                },
            },
            ir::Expr::Adt(id, None, fields) => match &c.ctx.ir.decls[id].kind {
                ir::DeclKind::Struct(decl_fields)
                    if decl_fields.iter().all(|f| !f.field.is_positional) =>
                {
                    pretty! {
                        "({ ",
                        for (f, e) in decl_fields.iter().zip(fields) join with "; " {
                            f.field.renamed_name(), " = ", e,
                        },
                        " } : ", c.record_type(out, *id), ")",
                    }
                }
                // Structs with positional fields are tuples.
                ir::DeclKind::Struct(_) => pretty! { "(", fields join with ", ", ")" },
                _ => panic!("unsupported struct value of type {id}"),
            },
            ir::Expr::Tuple(es) => pretty! { "(", es join with ", ", ")" },
            ir::Expr::List(es) => pretty! { "[", es join with "; ", "]" },
            ir::Expr::Field(e, id, field) => {
                let ir::DeclKind::Struct(fields) = &c.ctx.ir.decls[id].kind else {
                    unreachable!()
                };
                let f = &fields[field.index()].field;
                let label = f.renamed_name();
                if f.is_positional {
                    // Structs with positional fields are tuples.
                    c.tuple_field(out, e, fields.len(), field.index())
                } else if c.ambiguous_labels.contains(label) {
                    // Say which record type has this label.
                    pretty! { "(", e, " : ", c.record_type(out, *id), ").", label }
                } else {
                    pretty! { e, ".", label }
                }
            }
            ir::Expr::TupleField(e, arity, i) => c.tuple_field(out, e, *arity, *i),
            ir::Expr::Match(e, arms) => pretty! {
                "(match ", e, " with ",
                for (p, e) in arms join with " " { "| ", p, " -> ", e },
                ")",
            },
            ir::Expr::If(cond, a, b) => pretty! {
                "(if ", cond, " then ", a,
                if !matches!(**b, ir::Expr::Literal(ir::Literal::Unit)) { " else ", b },
                ")",
            },
            ir::Expr::Let(p, e, body) => pretty! { "(let ", p, " = ", e, " in ", body, ")" },
            ir::Expr::Seq(es) => pretty! { "(", es join with "; ", ")" },
            ir::Expr::Lambda(params, body) => pretty! {
                "(fun ",
                if params.is_empty() {
                    "()",
                } else {
                    for p in params join with " " { c.local(out, p) },
                },
                " -> ", body, ")",
            },
            ir::Expr::BinOp(op, a, b) => pretty! { "(", a, " ", op, " ", b, ")" },
            ir::Expr::Not(e) => pretty! { "(not ", e, ")" },
            ir::Expr::Panic => pretty! { "(failwith \"unreachable\")" },
        }
    }
}

impl ToOCaml for ir::Fun {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        let krate = c.ctx.crate_data;
        let decl = &krate.fun_decls[self.id];
        let name = &c.names[&self.id];
        let clauses = decl
            .generics
            .trait_clauses
            .iter()
            .filter(|clause| lower::is_pretty(krate, clause.trait_.skip_binder.id));
        let closure_tys = c.closure_tys(&decl.generics);
        let closure_ty = |ty: &Ty| match ty.kind() {
            TyKind::TypeVar(DeBruijnVar::Free(var)) => closure_tys.get(var),
            _ => None,
        };
        // The type parameters that aren't closures.
        let vars: Vec<_> = decl
            .generics
            .types
            .iter()
            .filter(|param| !closure_tys.contains_key(&param.index))
            .collect();
        pretty! {
            name, " : ",
            if !vars.is_empty() { for v in vars join with " " { "'a", v.index.index() }, ". " },
            for clause in clauses {
                "(", c.charon_ty_to_ocaml(&clause.trait_.skip_binder.generics.types[0]),
                " -> fmt_ctx -> Format.formatter -> unit) -> ",
            },
            for ty in &decl.signature.inputs {
                if let Some(ty) = closure_ty(ty) { ty } else { c.charon_ty_to_ocaml(ty) }, " -> ",
            },
            c.charon_ty_to_ocaml(&decl.signature.output),
            " = fun ", for p in &self.params join with " " { c.local(out, p) }, " -> ", self.body,
        }
        // The usual formatter for the types that implement `Pretty`.
        if let FunSource::TraitImpl { impl_ref, .. } = &decl.src
            && decl.generics.types.is_empty()
            && let Some(self_name) = name.strip_suffix("_pretty")
        {
            let self_ty = &krate.trait_impls[impl_ref.id].impl_trait.generics.types[0];
            pretty! {
                nl, nl, "and pp_", self_name,
                " (env : fmt_ctx) (fmt : Format.formatter) (x : ", c.charon_ty_to_ocaml(self_ty),
                ") : unit = ", name, " x env fmt",
            }
        }
    }
}

/// The clause that this trait ref is about, through the parents of clauses.
fn root_clause(tref: &TraitRef) -> Option<TraitClauseId> {
    match &tref.kind {
        TraitRefKind::ParentClause(parent, ..) => root_clause(parent),
        TraitRefKind::Clause(DeBruijnVar::Free(id), _) => Some(*id),
        _ => None,
    }
}

/// The OCaml library, as the target of the lowering.
struct OCamlLib<'a, 'b>(&'b GenerateCtx<'a>);

impl lower::Target for OCamlLib<'_, '_> {
    fn reserved(&self) -> Vec<&'static str> {
        // The variables can't shadow the values the generated code uses.
        [OCAML_KEYWORDS, &["not", "failwith", "fst", "snd"]].concat()
    }

    fn lib(&self, names: &mut lower::Names, f: ir::LibFun, idx: Option<TypeDeclId>) -> ir::Expr {
        use ir::LibFun::*;
        // `I.` stands for the module of the id type.
        let value = |name: &str| match name.strip_prefix("I.") {
            Some(name) => {
                let module = self.0.id_module(idx.expect("missing `Idx` clause"));
                ir::Expr::Var(format!("{module}.{name}"))
            }
            None => ir::Expr::Var(name.to_string()),
        };
        /// OCaml syntax for the IR: `fun x y -> e` with fresh names for `x` and `y`, applications
        /// `f x y`, tuples, `>=` and `<`, and library values `"List.map"`.
        macro_rules! ml {
            (@fun $n:ident; [$($x:tt)+]; -> $($body:tt)+) => {
                $n.lam([$(stringify!($x)),+], |$n, [$($x),+]| {
                    let _ = &$n; // Only nested lambdas use it.
                    ml!(@$n; $($body)+)
                })
            };
            (@fun $n:ident; [$($x:tt)*]; $y:tt $($rest:tt)+) => {
                ml!(@fun $n; [$($x)* $y]; $($rest)+)
            };
            (@$n:ident; fun $($rest:tt)+) => { ml!(@fun $n; []; $($rest)+) };
            (@$n:ident; ($($e:tt),+)) => { ir::Expr::tuple(vec![$(ml!(@$n; $e)),+]) };
            (@$n:ident; ($($e:tt)+)) => { ml!(@$n; $($e)+) };
            (@$n:ident; $a:tt >= $b:tt) => { ir::Expr::bin_op(BinOp::Ge, ml!(@$n; $a), ml!(@$n; $b)) };
            (@$n:ident; $a:tt < $b:tt) => { ir::Expr::bin_op(BinOp::Lt, ml!(@$n; $a), ml!(@$n; $b)) };
            (@$n:ident; $f:tt $($arg:tt)+) => {
                ir::Expr::call(ml!(@$n; $f), vec![$(ml!(@$n; $arg)),+])
            };
            (@$n:ident; $f:literal) => { value($f) };
            (@$n:ident; $x:ident) => { $x.clone() };
            ($($t:tt)+) => { ml!(@names; $($t)+) };
        }
        match f {
            ListLen => ml!("List.length"),
            ListRepeat => ml!(fun x n -> "List.init" n (fun _ -> x)),
            ListEnumerate => ml!("List.mapi" (fun i x -> (i, x))),
            ListFilter => ml!(fun xs f -> "List.filter" f xs),
            ListFind => ml!(fun xs f -> "List.find_opt" f xs),
            ListFindMap => ml!(fun xs f -> "List.find_map" f xs),
            ListMap => ml!(fun xs f -> "List.map" f xs),
            ListAny => ml!(fun xs f -> "List.exists" f xs),
            ListSkip => ml!(fun xs n -> "List.filteri" (fun i _ -> i >= n) xs),
            ListTake => ml!(fun xs n -> "List.filteri" (fun i _ -> i < n) xs),
            ListZip => {
                ml!(fun xs ys -> "List.of_seq" ("Seq.zip" ("List.to_seq" xs) ("List.to_seq" ys)))
            }
            // The only such map, the short names of the crate, is a hash table in OCaml.
            PairsGet => ml!(fun m k -> "Meta.AnyDeclIdHashMap.find_opt" k m),
            IndexMapGet => ml!(fun m k -> "I.Map.find_opt" k m),
            IndexMapIsEmpty => ml!("I.Map.is_empty"),
            IndexMapValues => ml!("I.Map.values"),
            IndexMapBindings => ml!("I.Map.bindings"),
            IndexVecNth => ml!("I.nth"),
            IndexVecGet => ml!("I.nth_opt"),
            IndexVecEnumerate => ml!("I.mapi" (fun i x -> (i, x))),
        }
    }
}
