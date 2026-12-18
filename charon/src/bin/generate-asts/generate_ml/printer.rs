//! Generate the OCaml pretty-printer from the IR of the Rust one.
use super::GenerateCtx;
use super::util::{OCAML_KEYWORDS, make_ocaml_ident};
use crate::ir::{self, Expr, LibFun, Pat};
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
            _ => match lower::self_ty(self.crate_data, decl) {
                Some(self_ty) => self.self_ty_name(self_ty),
                None => return make_ocaml_ident(name),
            },
        };
        format!("{prefix}_{name}")
    }

    pub fn printer_to_ocaml(&self) -> Result<String> {
        let funs = lower::lower_printer(self.crate_data, &self.ir, &OCamlLib(self))?;
        let c = &Printer::new(self, &funs);
        Ok(Output::render(|out| {
            pretty! {
                "let rec ",
                for (i, fun) in funs.iter().enumerate() { if i > 0 { nl, "and " }, fun },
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
    fn new(ctx: &'b GenerateCtx<'a>, funs: &[ir::Fun]) -> Self {
        let names: HashMap<FunDeclId, String> = funs
            .iter()
            .map(|fun| (fun.id, ctx.qualified_fun_name(fun.id)))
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
        let variants = self.ctx.crate_data.type_decls[id]
            .kind
            .as_enum()
            .expect("not an enum");
        variants[variant].renamed_name()
    }

    /// For `(a, b)`, use `fst`/`snd`, otherwise do `(match e with (x1, x2, x3...) -> xi)`
    fn tuple_field(&self, out: &mut Output, e: &Expr, arity: usize, i: usize) {
        let c = self;
        if arity == 2 {
            pretty! { if i == 0 { "(fst " } else { "(snd " }, e, ")" }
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

impl ToOCaml for Pat {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        match self {
            Pat::Wildcard => pretty! { "_" },
            Pat::Var(name) => c.local(out, name),
            Pat::Literal(lit) => pretty! { lit },
            Pat::Variant(id, variant, fields) => pretty! {
                c.variant_name(*id, *variant),
                if !fields.is_empty() {
                    if fields.iter().all(|p| matches!(p, Pat::Wildcard)) {
                        " _",
                    } else {
                        " (", fields join with ", ", ")",
                    },
                },
            },
            Pat::Nil => pretty! { "[]" },
            Pat::Tuple(pats) => pretty! { "(", pats join with ", ", ")" },
        }
    }
}

impl ToOCaml for Expr {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        match self {
            Expr::Var(name) => c.local(out, name),
            Expr::Literal(lit) => pretty! { lit },
            Expr::Call(f, args) => pretty! {
                "(", f, " ", args join with " ", ")",
            },
            Expr::Fun(id) => pretty! { c.names[id] },
            Expr::Adt(id, Some(variant), fields) => pretty! {
                if fields.is_empty() {
                    c.variant_name(*id, *variant),
                } else {
                    "(", c.variant_name(*id, *variant), " (", fields join with ", ", "))",
                },
            },
            Expr::Adt(id, None, fields) => match &c.ctx.ir.decls[id].kind {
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
            Expr::Tuple(es) => pretty! { "(", es join with ", ", ")" },
            Expr::List(es) => pretty! { "[", es join with "; ", "]" },
            Expr::Field(e, id, field) => {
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
            Expr::TupleField {
                tuple,
                arity,
                field,
            } => c.tuple_field(out, tuple, *arity, *field),
            Expr::Match(e, arms) => pretty! {
                "(match ", e, " with ",
                for (p, e) in arms join with " " { "| ", p, " -> ", e },
                ")",
            },
            Expr::If(cond, a, b) => pretty! {
                "(if ", cond, " then ", a,
                if !matches!(**b, Expr::Literal(ir::Literal::Unit)) { " else ", b },
                ")",
            },
            Expr::Let(p, e, body) => pretty! { "(let ", p, " = ", e, " in ", body, ")" },
            Expr::Seq(es) => pretty! { "(", es join with "; ", ")" },
            Expr::Lambda(params, body) => pretty! {
                "(fun ", params join with " ", " -> ", body, ")",
            },
            Expr::BinOp(op, a, b) => pretty! { "(", a, " ", op, " ", b, ")" },
            Expr::Not(e) => pretty! { "(not ", e, ")" },
            Expr::Panic => pretty! { "(failwith \"unreachable\")" },
        }
    }
}

impl ToOCaml for ir::Ty {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        pretty! { c.ctx.type_to_ocaml_name(self) }
    }
}

impl ToOCaml for ir::Fun {
    fn pretty(&self, c: &Printer, out: &mut Output) {
        let krate = c.ctx.crate_data;
        let decl = &krate.fun_decls[self.id];
        let name = &c.names[&self.id];
        // Because all printers are in a big let-rec and some are polymorphic, we need to specify
        // their signature in full: `foo : 'a1 'an. t1 -> t2 -> out = fun arg1 arg2 -> body`
        pretty! {
            name, " : ",
            if !self.sig.ty_params.is_empty() {
                for v in &self.sig.ty_params join with " " { ir::Ty::Var(v.index()) }, ". ",
            },
            for ty in &self.sig.inputs { ty, " -> " },
            &self.sig.output,
            " = fun ", &self.params join with " ", " -> ", self.body, nl,
        }
        // We then also write an OCaml-style printer `pretty_foo x env fmt` as `pp_foo env fmt x`
        if let FunSource::TraitImpl { .. } = &decl.src
            && decl.generics.types.is_empty()
            && let Some(self_name) = name.strip_suffix("_pretty")
            && let Some(self_ty) = lower::self_ty(krate, decl)
        {
            pretty! {
                "and pp_", self_name, " (env : fmt_ctx) (fmt : Format.formatter) ",
                    "(x : ", c.ctx.ir.ty(self_ty), ") : unit = ", name, " x env fmt",
            }
        }
    }
}

/// The OCaml library, as the target of the lowering.
struct OCamlLib<'a, 'b>(&'b GenerateCtx<'a>);

impl lower::Target for OCamlLib<'_, '_> {
    fn reserved(&self) -> Vec<&'static str> {
        // The variables can't shadow the values the generated code uses.
        [OCAML_KEYWORDS, &["not", "failwith", "fst", "snd"]].concat()
    }

    fn lib(&self, f: LibFun, idx: Option<TypeDeclId>, names: &mut lower::Names) -> Expr {
        use LibFun::*;
        // `I.` stands for the module of the id type.
        let value = |name: &str| match name.strip_prefix("I.") {
            Some(name) => {
                let module = self.0.id_module(idx.expect("missing id type"));
                Expr::Var(format!("{module}.{name}"))
            }
            None => Expr::Var(name.to_string()),
        };
        /// OCaml syntax for the IR, as a macro to make it cuter :)
        macro_rules! ml {
            (@fun [$($x:tt)+]; -> $($body:tt)+) => {{
                let params = [$(stringify!($x)),+].map(|_| names.fresh());
                let [$($x),+] = params.clone().map(Expr::Var);
                Expr::lambda(params.into(), ml!($($body)+))
            }};
            (@fun [$($x:tt)*]; $y:tt $($rest:tt)+) => { ml!(@fun [$($x)* $y]; $($rest)+) };
            (fun $($rest:tt)+) => { ml!(@fun []; $($rest)+) };
            (()) => { Expr::unit() };
            (false) => { Expr::bool(false) };
            (str $s:literal) => { Expr::Literal(ir::Literal::Str($s.to_string())) };
            (($($e:tt),+)) => { Expr::tuple(vec![$(ml!($e)),+]) };
            (($($e:tt)+)) => { ml!($($e)+) };
            ($a:tt = $b:tt) => { Expr::bin_op(BinOp::Eq, ml!($a), ml!($b)) };
            ($a:tt >= $b:tt) => { Expr::bin_op(BinOp::Ge, ml!($a), ml!($b)) };
            ($a:tt < $b:tt) => { Expr::bin_op(BinOp::Lt, ml!($a), ml!($b)) };
            ($f:tt $($arg:tt)+) => { Expr::call(ml!($f), vec![$(ml!($arg)),+]) };
            ($f:literal) => { value($f) };
            ($x:ident) => { $x.clone() };
        }
        match f {
            ListLen => ml!("List.length"),
            ListNthOpt => ml!("List.nth_opt"),
            ListRepeat => ml!(fun x n -> "List.init" n (fun _ -> x)),
            ListEnumerate => ml!("List.mapi" (fun i x -> (i, x))),
            ListFilter => ml!(fun xs f -> "List.filter" f xs),
            ListFind => ml!(fun xs f -> "List.find_opt" f xs),
            ListFindMap => ml!(fun xs f -> "List.find_map" f xs),
            ListMap => ml!(fun xs f -> "List.map" f xs),
            ListAny => ml!(fun xs f -> "List.exists" f xs),
            ListSkip => ml!(fun xs n -> "List.filteri" (fun i _ -> i >= n) xs),
            ListTake => ml!(fun xs n -> "List.filteri" (fun i _ -> i < n) xs),
            // We don't use `List.combine` as it panics on length mismatches!
            ListZip => {
                ml!(fun xs ys -> "List.of_seq" ("Seq.zip" ("List.to_seq" xs) ("List.to_seq" ys)))
            }
            ItemIdMapGet => ml!(fun m k -> "Meta.AnyDeclIdHashMap.find_opt" k m),
            IndexMapGet => ml!(fun m k -> "I.Map.find_opt" k m),
            IndexMapIsEmpty => ml!("I.Map.is_empty"),
            IndexMapValues => ml!("I.Map.values"),
            IndexMapBindings => ml!("I.Map.bindings"),
            ItemMapGet => ml!(fun m k -> "Option.bind" ("I.Map.find_opt" k m) "Result.to_option"),
            ItemMapValues => {
                ml!(fun m -> "I.Map.values" ("I.Map.filter_map" (fun _ v -> "Result.to_option" v) m))
            }
            ItemMapBindings => {
                ml!(fun m -> "I.Map.bindings" ("I.Map.filter_map" (fun _ v -> "Result.to_option" v) m))
            }
            IdToInt => ml!("I.to_int"),
            IdFromInt => ml!("I.of_int"),
            PrettyBool => ml!(fun b _ out -> "pp_string" out ("Bool.to_string" b)),
            PrettyChar => ml!(fun ch _ out -> "pp_string" out ("uchar_to_utf8" ch)),
            PrettyInt => ml!(fun n _ out -> "Format.pp_print_int" out n),
            PrettyBigInt => ml!(fun n _ out -> "BigInt.pp_big_int" out n),
            PrettyStr => ml!(fun s _ out -> "pp_string" out s),
            FmtCtxBinderDepth => ml!("fmt_ctx_binder_depth"),
            FmtCtxBoundParam => ml!("fmt_ctx_bound_param"),
            FmtCtxCurrentFieldName => ml!("fmt_ctx_current_field_name"),
            FmtCtxCurrentVariantName => ml!("fmt_ctx_current_variant_name"),
            FmtCtxGetCrate => ml!("fmt_ctx_get_crate"),
            FmtCtxIncreaseIndent => ml!("fmt_ctx_increase_indent"),
            FmtCtxJoinWith => ml!("fmt_ctx_join_with"),
            FmtCtxList => ml!("fmt_ctx_list"),
            FmtCtxLocalName => ml!("fmt_ctx_local_name"),
            FmtCtxNewline => ml!("fmt_ctx_newline"),
            FmtCtxNoGenerics => ml!("fmt_ctx_no_generics"),
            FmtCtxPushAnonymizedParams => ml!("fmt_ctx_push_anonymized_params"),
            FmtCtxPushBoundRegions => ml!("fmt_ctx_push_bound_regions"),
            FmtCtxPushParams => ml!("fmt_ctx_push_params"),
            FmtCtxQuoted => ml!("fmt_ctx_quoted"),
            FmtCtxSetGenerics => ml!("fmt_ctx_set_generics"),
            FmtCtxSetLinePrefix => ml!("fmt_ctx_set_line_prefix"),
            FmtCtxSetLocals => ml!("fmt_ctx_set_locals"),
            EscapeChar => ml!("escape_char_debug"),
            EscapeStr => ml!("escape_string"),
            HexByte => ml!(fun b -> "Printf.sprintf" (str "0x%02x") b),
            // The OCaml printer doesn't support these features so they're trivial
            SafetyComment => ml!(fun _ _ _ -> ()),
            FmtCtxHideStorageStatements => ml!(fun  _ -> false),
            FmtCtxIncludeLayouts => ml!(fun _ -> false),
            FmtCtxIncludeSafety => ml!(fun _ -> false),
            FmtCtxSetCurrentType => ml!(fun c _ -> c),
            // Miscellaneous
            StrChars => ml!("str_chars"),
            StrLines => ml!("str_lines"),
            TyAsTupleFields => ml!("ty_as_tuple_fields"),
            TyIsUnit => ml!(fun ty -> ty = "mk_unit_ty"),
            CrateGetItem => ml!("translated_crate_get_item"),
            CrateItemShortName => ml!("translated_crate_item_short_name"),
            DeclarationGroupGetIds => ml!("GAstUtils.declaration_group_to_list"),
            TraitDeclRefSplitSelf => ml!("trait_decl_ref_split_self"),
        }
    }
}
