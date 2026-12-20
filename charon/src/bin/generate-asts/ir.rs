//! A description of our AST types and of the pretty-printer for the code generators, independent
//! of the target language. It hides the Rust implementation details that don't affect the
//! serialized data: hash-consing, type info caches, boxes and references are transparent, and
//! newtypes are represented by their contents.
use charon_lib::ast::*;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

/// Types that the IR represents by their contents or as one of the `Ty` constructors.
const HIDDEN_TYPES: &[&str] = &[
    "charon_lib::utils::hash_cons::HashConsed",
    "charon_lib::ast::type_level::type_info::WithCachedTypeInfo",
    "charon_lib::ids::index_vec::IndexVec",
    "charon_lib::ids::index_map::IndexMap",
    "charon_lib::ast::items::item_map::ItemMap",
];

/// Types that are deduplicated in the serialized output, apart from hash-consed ones (which we
/// detect automatically).
const DEDUPLICATED_TYPES: &[&str] = &["charon_lib::ast::meta::spans::Span"];

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    /// The type parameter of the current declaration with this index.
    Var(usize),
    /// A type declaration, generated or provided by hand in the target language.
    Adt(TypeDeclId, Vec<Ty>),
    Scalar(ScalarTy),
    String,
    Tuple(Vec<Ty>),
    /// `Vec<T>`, `ThinVec<T>`, `IndexVec<I, T>`, or `[T]`.
    List(Box<Ty>),
    /// `IndexMap<I, T>`.
    IndexMap(Box<Ty>, Box<Ty>),
    /// `indexmap::IndexMap<K, V>`, a list of key-value pairs.
    Pairs(Box<Ty>, Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Fun(Vec<Ty>, Box<Ty>),
}

impl Ty {
    /// Replace the type variables with the given types.
    pub fn subst(self, args: &[Ty]) -> Ty {
        let subst = |ty: Box<Ty>| Box::new(ty.subst(args));
        match self {
            Ty::Var(i) => args[i].clone(),
            Ty::Adt(id, tys) => Ty::Adt(id, tys.into_iter().map(|ty| ty.subst(args)).collect()),
            Ty::Tuple(tys) => Ty::Tuple(tys.into_iter().map(|ty| ty.subst(args)).collect()),
            Ty::List(ty) => Ty::List(subst(ty)),
            Ty::IndexMap(index, ty) => Ty::IndexMap(subst(index), subst(ty)),
            Ty::Pairs(key, value) => Ty::Pairs(subst(key), subst(value)),
            Ty::Result(ok, err) => Ty::Result(subst(ok), subst(err)),
            Ty::Fun(tys, output) => Ty::Fun(
                tys.into_iter().map(|ty| ty.subst(args)).collect(),
                subst(output),
            ),
            Ty::Scalar(_) | Ty::String => self,
        }
    }
}

pub struct Field<'a> {
    pub field: Cow<'a, charon_lib::ast::Field>,
    pub ty: Ty,
}

pub struct Variant<'a> {
    pub variant: &'a charon_lib::ast::Variant,
    pub fields: Vec<Field<'a>>,
    /// Whether the only field of the Rust variant is a box of the tuple of `fields`.
    pub boxed_tuple: bool,
}

pub enum DeclKind<'a> {
    /// A strongly-typed index.
    Id,
    /// A type represented as another type, e.g. type aliases and newtypes.
    Alias(Ty),
    Struct(Vec<Field<'a>>),
    Enum(Vec<Variant<'a>>),
}

pub struct Decl<'a> {
    pub tdecl: &'a TypeDecl,
    pub kind: DeclKind<'a>,
    /// Whether this type is deduplicated in the serialized output.
    pub dedup: bool,
}

/// A pure function, translated from Rust.
pub struct Fun {
    pub id: FunDeclId,
    pub sig: FunSig,
    pub params: Vec<Pat>,
    pub body: Expr,
}

pub struct FunSig {
    pub ty_params: Vec<TypeVarId>,
    pub inputs: Vec<Ty>,
    pub output: Ty,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Literal {
    Bool(bool),
    Int(i128),
    BigInt(String),
    Char(char),
    Str(String),
    Unit,
}

/// A library function we can't express through the rest of the AST.
/// Each target must manually implement it.
///
/// We document them with their signature and meaning. `c: FmtCtx` and `out: Output` are the
/// formatting context and its output, and `I: Idx` is the index type the function is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LibFun {
    // If we're being pedantic we could replace all the List funs with a single `ListFold`,
    // but that would hurt performance in the target code I think.
    /// `(xs: List<T>) -> usize`.
    ListLen,
    /// `(x: T, n: usize) -> List<T>`: `n` copies of `x`.
    ListRepeat,
    /// `(xs: List<T>) -> List<(usize, T)>`: the elements with their indices.
    ListEnumerate,
    /// `(xs: List<T>, f: T -> bool) -> List<T>`: the elements that satisfy `f`.
    ListFilter,
    /// `(xs: List<T>, f: T -> bool) -> Option<T>`: the first element that satisfies `f`.
    ListFind,
    /// `(xs: List<T>, f: T -> Option<U>) -> Option<U>`: the first `Some` of `f`.
    ListFindMap,
    /// `(xs: List<T>, f: T -> U) -> List<U>`.
    ListMap,
    /// `(xs: List<T>, f: T -> bool) -> bool`: whether any element satisfies `f`.
    ListAny,
    /// `(xs: List<T>, n: usize) -> List<T>`: all but the first `n` elements.
    ListSkip,
    /// `(xs: List<T>, n: usize) -> List<T>`: the first `n` elements.
    ListTake,
    /// `(xs: List<T>, ys: List<U>) -> List<(T, U)>`: the pairs of elements, up to the shorter list.
    ListZip,
    /// `(xs: List<T>, i: usize) -> Option<T>`: the element at index `i`, if any.
    ListNthOpt,
    /// `(m: Pairs<ItemId, T>, id: ItemId) -> Option<T>`.
    ItemIdMapGet,
    /// `(m: IndexMap<I, T>, id: I) -> Option<T>`.
    IndexMapGet,
    /// `(m: IndexMap<I, T>) -> bool`.
    IndexMapIsEmpty,
    /// `(m: IndexMap<I, T>) -> List<T>`: the values, in the order of their ids.
    IndexMapValues,
    /// `(m: IndexMap<I, T>) -> List<(I, T)>`: the values with their ids, in order.
    IndexMapBindings,
    /// `(m: ItemMap<I, T>, id: I) -> Option<T>`: the item, if it was translated.
    ItemMapGet,
    /// `(m: ItemMap<I, T>) -> List<T>`: the translated items, in the order of their ids.
    ItemMapValues,
    /// `(m: ItemMap<I, T>) -> List<(I, T)>`: the translated items with their ids, in order.
    ItemMapBindings,
    /// `(id: I) -> usize`.
    IdToInt,
    /// `(i: usize) -> I`.
    IdFromInt,
    // The `Pretty` implementations of the primitive types.
    /// `(x: bool, c: FmtCtx, out: Output)`.
    PrettyBool,
    /// `(x: char, c: FmtCtx, out: Output)`.
    PrettyChar,
    /// `(x: u8|u16|u64|usize, c: FmtCtx, out: Output)`.
    PrettyInt,
    /// `(x: u128|i128, c: FmtCtx, out: Output)`.
    PrettyBigInt,
    /// `(x: String, c: FmtCtx, out: Output)`.
    PrettyStr,
    // The methods of `FmtCtx`.
    /// `(c: FmtCtx) -> usize`: [`FmtCtx::binder_depth`].
    FmtCtxBinderDepth,
    /// `(c: FmtCtx, var: DeBruijnVar<Id>, find: GenericParams -> Id -> Option<P>) ->
    /// Option<(P, Id, usize)>`: [`FmtCtx::bound_param`].
    FmtCtxBoundParam,
    /// `(c: FmtCtx, out: Output, variant: VariantId, field: FieldId)`:
    /// [`FmtCtx::current_field_name`].
    FmtCtxCurrentFieldName,
    /// `(c: FmtCtx, out: Output, variant: VariantId)`: [`FmtCtx::current_variant_name`].
    FmtCtxCurrentVariantName,
    /// `(c: FmtCtx) -> Option<TranslatedCrate>`: [`FmtCtx::get_crate`].
    FmtCtxGetCrate,
    /// `(c: FmtCtx) -> bool`: [`FmtCtx::hide_storage_statements`].
    FmtCtxHideStorageStatements,
    /// `(c: FmtCtx) -> bool`: [`FmtCtx::include_layouts`].
    FmtCtxIncludeLayouts,
    /// `(c: FmtCtx) -> bool`: [`FmtCtx::include_safety`].
    FmtCtxIncludeSafety,
    /// `(c: FmtCtx) -> FmtCtx`: [`FmtCtx::increase_indent`].
    FmtCtxIncreaseIndent,
    /// `(c: FmtCtx, out: Output, xs: List<T>, sep: String, f: FmtCtx -> Output -> T -> ())`:
    /// [`FmtCtx::join_with`].
    FmtCtxJoinWith,
    /// `(pretty: T -> FmtCtx -> Output -> (), c: FmtCtx, out: Output, sep: String, xs: List<T>)`:
    /// [`FmtCtx::list`]. `pretty` is the method of its `T: Pretty` clause.
    FmtCtxList,
    /// `(c: FmtCtx, id: LocalId) -> Option<String>`: [`FmtCtx::local_name`].
    FmtCtxLocalName,
    /// `(c: FmtCtx, out: Output)`: [`FmtCtx::newline`].
    FmtCtxNewline,
    /// `(c: FmtCtx) -> FmtCtx`: [`FmtCtx::no_generics`].
    FmtCtxNoGenerics,
    /// `(c: FmtCtx, params: GenericParams) -> FmtCtx`: [`FmtCtx::push_anonymized_params`].
    FmtCtxPushAnonymizedParams,
    /// `(c: FmtCtx, regions: List<RegionParam>) -> FmtCtx`: [`FmtCtx::push_bound_regions`].
    FmtCtxPushBoundRegions,
    /// `(c: FmtCtx, params: GenericParams) -> FmtCtx`: [`FmtCtx::push_params`].
    FmtCtxPushParams,
    /// `(c: FmtCtx, out: Output, print: FmtCtx -> Output -> ())`: [`FmtCtx::quoted`].
    FmtCtxQuoted,
    /// `(c: FmtCtx, id: TypeDeclId) -> FmtCtx`: [`FmtCtx::set_current_type`].
    FmtCtxSetCurrentType,
    /// `(c: FmtCtx, params: GenericParams) -> FmtCtx`: [`FmtCtx::set_generics`].
    FmtCtxSetGenerics,
    /// `(c: FmtCtx, prefix: String) -> FmtCtx`: [`FmtCtx::set_line_prefix`].
    FmtCtxSetLinePrefix,
    /// `(c: FmtCtx, locals: Locals) -> FmtCtx`: [`FmtCtx::set_locals`].
    FmtCtxSetLocals,
    // The other helpers of the printers.
    /// `(x: char) -> String`: the character as written in a Rust character literal.
    EscapeChar,
    /// `(s: String) -> String`: the string as written in a Rust string literal.
    EscapeStr,
    /// `(x: u8) -> String`: e.g. `0x2a`.
    HexByte,
    /// `(c: FmtCtx, out: Output, x: T)`: writes the safety of the item `x`, if `c` includes it.
    SafetyComment,
    /// `(s: String) -> List<char>`.
    StrChars,
    /// `(s: String) -> List<String>`: the lines of `s`, without their line endings.
    StrLines,
    /// `(ty: Ty, krate: TranslatedCrate) -> List<Ty>`: the types of the fields of a tuple type.
    TyAsTupleFields,
    /// `(ty: Ty) -> bool`.
    TyIsUnit,
    /// `(krate: TranslatedCrate, id: ItemId) -> Option<ItemRef>`.
    CrateGetItem,
    /// `(krate: TranslatedCrate, id: ItemId) -> Name`: the element's short name.
    CrateItemShortName,
    /// `(group: GDeclarationGroup<Id>) -> List<Id>`: the ids of the items of the group.
    DeclarationGroupGetIds,
    /// `(tref: TraitDeclRef) -> (Option<Ty>, TraitDeclRef)`: the self type of the reference, and
    /// the reference without it.
    TraitDeclRefSplitSelf,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Var(String),
    Literal(Literal),
    Call(Box<Expr>, Vec<Expr>),
    Fun(FunDeclId),
    Adt(TypeDeclId, Option<VariantId>, Vec<Expr>),
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    Field(Box<Expr>, TypeDeclId, FieldId),
    TupleField {
        tuple: Box<Expr>,
        arity: usize,
        field: usize,
    },
    Match(Box<Expr>, Vec<(Pat, Expr)>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(Pat, Box<Expr>, Box<Expr>),
    Lambda(Vec<Pat>, Box<Expr>),
    Seq(Vec<Expr>),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Panic,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Pat {
    Wildcard,
    Var(String),
    Literal(Literal),
    Variant(TypeDeclId, VariantId, Vec<Pat>),
    Tuple(Vec<Pat>),
    Nil,
}

impl Expr {
    pub fn unit() -> Self {
        Expr::Literal(Literal::Unit)
    }

    pub fn bool(b: bool) -> Self {
        Expr::Literal(Literal::Bool(b))
    }

    /// Call `f` with `args`, *assuming this is a total application*.
    /// Note that ML languages don't have 0-argument functions (`f()`), so we give them a unit
    /// argument. If `args` is empty, we thus insert this unit argument.
    pub fn call(f: Expr, mut args: Vec<Expr>) -> Self {
        if args.is_empty() {
            args.push(Expr::unit());
        }
        Expr::apply(f, args)
    }

    /// The application of `f` to `args`, which allows partiality (see [`Expr::call`]).
    pub fn apply(f: Expr, args: Vec<Expr>) -> Self {
        match f {
            f if args.is_empty() => f,
            // `(fun x y... -> body) a`
            Expr::Lambda(params, body) => {
                let n = params.len().min(args.len());
                let mut params = params.into_iter();
                let mut args = args.into_iter();
                let bound: Vec<_> = params.by_ref().take(n).zip(args.by_ref().take(n)).collect();
                let (params, args): (Vec<_>, Vec<_>) = (params.collect(), args.collect());
                let body = match (params.is_empty(), args.is_empty()) {
                    // `(fun x -> body) a`   -> `let x = a in body`
                    (true, true) => *body,
                    // `(fun x -> body) a b` -> `let x = a in body b`
                    (true, false) => Expr::apply(*body, args),
                    // `(fun x y -> body) a` -> `let x = a in fun y -> body`
                    (false, _) => Expr::Lambda(params, body),
                };
                bound
                    .into_iter()
                    .rev()
                    .fold(body, |body, (p, a)| Expr::let_(p, a, body))
            }
            // `(f a) b` -> `f a b`.
            Expr::Call(f, mut first) => {
                first.extend(args);
                Expr::apply(*f, first)
            }
            f => Expr::Call(Box::new(f), args),
        }
    }

    pub fn tuple(mut es: Vec<Expr>) -> Self {
        match es.len() {
            0 => Expr::unit(),
            1 => es.pop().unwrap(),
            _ => Expr::Tuple(es),
        }
    }

    pub fn field(e: Expr, id: TypeDeclId, field: FieldId) -> Self {
        Expr::Field(Box::new(e), id, field)
    }

    pub fn tuple_field(e: Expr, arity: usize, i: usize) -> Self {
        match e {
            Expr::Tuple(mut es) => es.swap_remove(i),
            e if arity == 1 => e,
            e => Expr::TupleField {
                tuple: Box::new(e),
                arity,
                field: i,
            },
        }
    }

    pub fn match_(scrutinee: Expr, arms: Vec<(Pat, Expr)>) -> Self {
        match arms.as_slice() {
            [(Pat::Literal(Literal::Bool(true)), then), (_, els)]
            | [(Pat::Literal(Literal::Bool(false)), els), (_, then)] => {
                Expr::if_(scrutinee, then.clone(), els.clone())
            }
            // Each arm rebuilds the value it matches.
            _ if arms
                .iter()
                .all(|(pat, e)| pat.as_expr().as_ref() == Some(e)) =>
            {
                scrutinee
            }
            _ => Expr::Match(Box::new(scrutinee), arms),
        }
    }

    pub fn if_(cond: Expr, then: Expr, els: Expr) -> Self {
        match (cond, then, els) {
            (Expr::Literal(Literal::Bool(true)), then, _) => then,
            (Expr::Literal(Literal::Bool(false)), _, els) => els,
            // `if cond then () else x` -> `if !cond then x else ()`, so that printers can render
            // this as `if !cond then x` with no `else`.
            (cond, Expr::Literal(Literal::Unit), els)
                if !matches!(els, Expr::Literal(Literal::Unit) | Expr::If(..)) =>
            {
                Expr::if_(Expr::not(cond), els, Expr::unit())
            }
            (cond, then, els) => Expr::If(Box::new(cond), Box::new(then), Box::new(els)),
        }
    }

    pub fn let_(pat: Pat, value: Expr, mut body: Expr) -> Self {
        match pat {
            Pat::Literal(Literal::Unit) => Expr::seq(vec![value, body]),
            // The body is what the pattern binds.
            pat if pat.as_expr().as_ref() == Some(&body) => value,
            // A variable that is used at most once, or bound to a pure value, is inlined.
            Pat::Var(name) if value.is_pure() || body.occurrences(&name) == 1 => {
                body.subst(&name, &value);
                body
            }
            pat => Expr::Let(pat, Box::new(value), Box::new(body)),
        }
    }

    pub fn seq(es: Vec<Expr>) -> Self {
        let mut items = vec![];
        for e in es {
            match e {
                Expr::Seq(es) => items.extend(es),
                Expr::Literal(Literal::Unit) => {}
                e => items.push(e),
            }
        }
        match items.len() {
            0 => Expr::unit(),
            1 => items.pop().unwrap(),
            _ => Expr::Seq(items),
        }
    }

    pub fn lambda(params: Vec<String>, body: Expr) -> Self {
        Expr::Lambda(Pat::params(params), Box::new(body))
    }

    pub fn bin_op(op: BinOp, a: Expr, b: Expr) -> Self {
        Expr::BinOp(op, Box::new(a), Box::new(b))
    }

    pub fn not(e: Expr) -> Self {
        Expr::Not(Box::new(e))
    }

    /// Whether evaluating this has no effect. This under-approximates.
    pub fn is_pure(&self) -> bool {
        matches!(self, Expr::Var(_) | Expr::Literal(_) | Expr::Fun(_))
    }

    /// The number of evaluations of the variable: those under a lambda count as many.
    fn occurrences(&mut self, name: &str) -> usize {
        match self {
            Expr::Var(v) => (v == name) as usize,
            Expr::Lambda(_, body) => 2 * body.occurrences(name),
            e => {
                let mut n = 0;
                e.for_each_child(|e| n += e.occurrences(name));
                n
            }
        }
    }

    /// Replace the variable by `value`. All the variables have distinct names, so this doesn't
    /// capture anything.
    fn subst(&mut self, name: &str, value: &Expr) {
        match self {
            Expr::Var(v) if v == name => *self = value.clone(),
            // Calling the value may reduce.
            Expr::Call(f, args) if matches!(&**f, Expr::Var(v) if v == name) => {
                for e in args.iter_mut() {
                    e.subst(name, value)
                }
                *self = Expr::apply(value.clone(), std::mem::take(args));
            }
            e => e.for_each_child(|e| e.subst(name, value)),
        }
    }

    /// Calls `f` on each direct subexpression.
    fn for_each_child(&mut self, mut f: impl FnMut(&mut Expr)) {
        use Expr::*;
        match self {
            Var(_) | Literal(_) | Fun(_) | Panic => {}
            Call(g, es) => {
                f(g);
                es.iter_mut().for_each(f)
            }
            Adt(_, _, es) | Tuple(es) | List(es) | Seq(es) => es.iter_mut().for_each(f),
            Field(e, ..) | TupleField { tuple: e, .. } | Lambda(_, e) | Not(e) => f(e),
            Match(e, arms) => {
                f(e);
                arms.iter_mut().for_each(|(_, e)| f(e))
            }
            If(a, b, c) => {
                f(a);
                f(b);
                f(c)
            }
            Let(_, a, b) | BinOp(_, a, b) => {
                f(a);
                f(b)
            }
        }
    }
}

impl Pat {
    /// The parameters of a function binding `names`.
    pub fn params(names: Vec<String>) -> Vec<Pat> {
        match names.is_empty() {
            // We give a fake `()` argument to functions with no arguments.
            true => vec![Pat::Literal(Literal::Unit)],
            false => names.into_iter().map(Pat::Var).collect(),
        }
    }

    /// The pattern of a tuple: unit if there are none, the pattern itself if there is one.
    pub fn tuple(mut pats: Vec<Pat>) -> Self {
        match pats.len() {
            0 => Pat::Literal(Literal::Unit),
            1 => pats.pop().unwrap(),
            _ => Pat::Tuple(pats),
        }
    }

    /// The value that the pattern matches, if it binds all of it.
    fn as_expr(&self) -> Option<Expr> {
        Some(match self {
            Pat::Wildcard => return None,
            Pat::Var(name) => Expr::Var(name.clone()),
            Pat::Literal(lit) => Expr::Literal(lit.clone()),
            Pat::Variant(id, variant, pats) => Expr::Adt(
                *id,
                Some(*variant),
                pats.iter().map(Pat::as_expr).collect::<Option<_>>()?,
            ),
            Pat::Tuple(pats) => Expr::Tuple(pats.iter().map(Pat::as_expr).collect::<Option<_>>()?),
            Pat::Nil => return None,
        })
    }
}

/// The IR declarations of the local types of the crate, except the hidden ones.
pub struct Decls<'a> {
    krate: &'a TranslatedCrate,
    pub decls: HashMap<TypeDeclId, Decl<'a>>,
}

impl<'a> Decls<'a> {
    pub fn new(krate: &'a TranslatedCrate, roots: Vec<TypeDeclId>) -> Self {
        let mut decls = Decls {
            krate,
            decls: HashMap::new(),
        };
        let mut todo = roots;
        let mut seen = HashSet::new();
        while let Some(id) = todo.pop() {
            let Some(tdecl) = krate.type_decls.get(id) else {
                continue;
            };
            if tdecl.item_meta.is_local && seen.insert(id) {
                // Hidden types don't get a declaration, but the types they contain may (e.g. the
                // `NotTranslated` in `ItemMap`).
                let name = tdecl.item_meta.name.debug_repr(krate);
                if !HIDDEN_TYPES.contains(&name.as_str()) {
                    let decl = decls.decl(tdecl, &name);
                    decls.decls.insert(id, decl);
                }
                tdecl.dyn_visit(|id: &TypeDeclId| todo.push(*id));
            }
        }
        decls
    }

    fn decl(&self, tdecl: &'a TypeDecl, name: &str) -> Decl<'a> {
        let mut dedup = DEDUPLICATED_TYPES.contains(&name);
        let kind = match &tdecl.kind {
            TypeDeclKind::Struct(fields) if fields.len() == 1 && fields[0].name == "_raw" => {
                DeclKind::Id
            }
            TypeDeclKind::Struct(fields)
                if fields.len() == 1
                    && (fields[0].is_positional
                        || tdecl
                            .item_meta
                            .attr_info
                            .attributes
                            .iter()
                            .any(|a| a.is_transparent())) =>
            {
                let field = &fields[0];
                dedup |= field.ty.as_adt().is_some_and(|tref| {
                    self.krate.item_name(tref.id).debug_repr(self.krate)
                        == "charon_lib::utils::hash_cons::HashConsed"
                });
                DeclKind::Alias(self.ty(&field.ty))
            }
            TypeDeclKind::Alias(ty) => DeclKind::Alias(self.ty(ty)),
            TypeDeclKind::Struct(fields) => DeclKind::Struct(self.fields(fields)),
            TypeDeclKind::Enum(variants) => {
                DeclKind::Enum(variants.iter().map(|v| self.variant(v)).collect())
            }
            TypeDeclKind::Union(..) | TypeDeclKind::Opaque | TypeDeclKind::Error(_) => {
                panic!("unsupported type declaration: {name}")
            }
        };
        Decl { tdecl, kind, dedup }
    }

    pub fn variant(&self, variant: &'a charon_lib::ast::Variant) -> Variant<'a> {
        // Transform `Foo(Box<(A, B, ..)>)` into `Foo(A, B, ..)`.
        // They serialize the same so this is safe!
        if let [field] = variant.fields.as_raw_slice()
            && field.is_positional
            && let Some(ty) = field.ty.as_box()
            && let Some(tuple) = ty.as_adt()
            && tuple.is_tuple()
        {
            let fields = tuple
                .generics
                .types
                .iter()
                .enumerate()
                .map(|(i, ty)| Field {
                    field: Cow::Owned(charon_lib::ast::Field {
                        name: format!("_{i}"),
                        ty: ty.clone(),
                        ..field.clone()
                    }),
                    ty: self.ty(ty),
                })
                .collect();
            Variant {
                variant,
                fields,
                boxed_tuple: true,
            }
        } else {
            Variant {
                variant,
                fields: self.fields(&variant.fields),
                boxed_tuple: false,
            }
        }
    }

    fn fields(&self, fields: &'a IndexVec<FieldId, charon_lib::ast::Field>) -> Vec<Field<'a>> {
        fields
            .iter()
            .map(|field| Field {
                field: Cow::Borrowed(field),
                ty: self.ty(&field.ty),
            })
            .collect()
    }

    pub fn ty(&self, ty: &charon_lib::ast::Ty) -> Ty {
        match ty.kind() {
            TyKind::Scalar(scalar) => Ty::Scalar(*scalar),
            TyKind::TypeVar(DeBruijnVar::Free(id) | DeBruijnVar::Bound(_, id)) => {
                Ty::Var(id.index())
            }
            TyKind::Ref(_, ty, _) => self.ty(ty),
            TyKind::Slice(ty, _) => Ty::List(Box::new(self.ty(ty))),
            TyKind::Adt(tref) => {
                let mut args: Vec<Ty> = tref.generics.types.iter().map(|ty| self.ty(ty)).collect();
                let mut arg = || Box::new(args.remove(0));
                match tref.as_builtin() {
                    Some(BuiltinAdt::Box) => *arg(),
                    Some(BuiltinAdt::Tuple) => Ty::Tuple(args),
                    Some(BuiltinAdt::Str) => Ty::String,
                    None => match self
                        .krate
                        .item_name(tref.id)
                        .debug_repr(self.krate)
                        .as_str()
                    {
                        "alloc::vec::Vec" | "thin_vec::ThinVec" => Ty::List(arg()),
                        "alloc::string::String" | "ustr::Ustr" => Ty::String,
                        "nonmax::NonMaxU16" => {
                            Ty::Scalar(ScalarTy::Integer(IntegerTy::Unsigned(UIntTy::U16)))
                        }
                        "charon_lib::utils::hash_cons::HashConsed"
                        | "charon_lib::ast::type_level::type_info::WithCachedTypeInfo" => *arg(),
                        "charon_lib::ids::index_vec::IndexVec" => {
                            Ty::List(Box::new(args.pop().unwrap()))
                        }
                        "index_vec::idxslice::IndexSlice" => args.pop().unwrap(),
                        "charon_lib::ids::index_map::IndexMap" => Ty::IndexMap(arg(), arg()),
                        "core::result::Result" => Ty::Result(arg(), arg()),
                        // A newtype: we represent it by its contents.
                        "charon_lib::ast::items::item_map::ItemMap" => {
                            let fields = self.krate.type_decls[tref.id].kind.as_struct().unwrap();
                            self.ty(&fields[0].ty).subst(&args)
                        }
                        "indexmap::map::IndexMap" => Ty::Pairs(arg(), arg()),
                        _ => Ty::Adt(tref.id, args),
                    },
                }
            }
            _ => unimplemented!("{ty:?}"),
        }
    }
}
