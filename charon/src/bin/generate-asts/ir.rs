//! A description of our AST types and of the pretty-printer for the code generators, independent
//! of the target language. It hides the Rust implementation details that don't affect the
//! serialized data: hash-consing, type info caches, boxes and references are transparent, and
//! newtypes are represented by their contents.
use charon_lib::ast::*;
use std::borrow::Cow;
use std::collections::HashMap;

/// Types that the IR represents by their contents or as one of the `Ty` constructors.
const HIDDEN_TYPES: &[&str] = &[
    "charon_lib::utils::hash_cons::HashConsed",
    "charon_lib::ast::type_level::type_info::WithCachedTypeInfo",
    "charon_lib::ids::index_vec::IndexVec",
    "charon_lib::ids::index_map::IndexMap",
];

/// Types that are deduplicated in the serialized output, apart from hash-consed ones (which we
/// detect automatically).
const DEDUPLICATED_TYPES: &[&str] = &["charon_lib::ast::meta::spans::Span"];

#[derive(Debug, Clone)]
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
}

pub struct Field<'a> {
    pub field: Cow<'a, charon_lib::ast::Field>,
    pub ty: Ty,
}

pub struct Variant<'a> {
    pub variant: &'a charon_lib::ast::Variant,
    pub fields: Vec<Field<'a>>,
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
    /// The polymorphic methods (taken from the trait clauses) + the arguments.
    pub params: Vec<String>,
    pub body: Expr,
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
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LibFun {
    ListLen,
    ListRepeat,
    ListEnumerate,
    ListFilter,
    ListFind,
    ListFindMap,
    ListMap,
    ListAny,
    ListSkip,
    ListTake,
    ListZip,
    /// The value of a key of a list of pairs.
    PairsGet,
    /// The value of an id of a map indexed by ids.
    IndexMapGet,
    IndexMapIsEmpty,
    IndexMapValues,
    /// The ids and values of a map indexed by ids.
    IndexMapBindings,
    /// The element of an id of a vector indexed by ids.
    IndexVecNth,
    /// The element of an id of a vector indexed by ids, as an option.
    IndexVecGet,
    /// The ids and elements of a vector indexed by ids.
    IndexVecEnumerate,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    /// A variable, or a value of the target language's library.
    Var(String),
    Literal(Literal),
    Call(Box<Expr>, Vec<Expr>),
    /// A function of the crate, applied to the `pretty` methods for its `Pretty` clauses.
    Fun(FunDeclId, Vec<Expr>),
    Adt(TypeDeclId, Option<VariantId>, Vec<Expr>),
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    Field(Box<Expr>, TypeDeclId, FieldId),
    /// A field of a tuple with the given number of fields.
    TupleField(Box<Expr>, usize, usize),
    Match(Box<Expr>, Vec<(Pat, Expr)>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(Pat, Box<Expr>, Box<Expr>),
    Lambda(Vec<String>, Box<Expr>),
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
    /// The empty list.
    Nil,
}

impl Expr {
    pub fn unit() -> Self {
        Expr::Literal(Literal::Unit)
    }

    pub fn call(f: Expr, args: Vec<Expr>) -> Self {
        match f {
            // `(fun ps -> body) args` binds the parameters to the arguments.
            Expr::Lambda(params, body) if params.is_empty() == args.is_empty() => {
                let n = params.len().min(args.len());
                let mut params = params.into_iter();
                let mut args = args.into_iter();
                let bound: Vec<_> = params.by_ref().take(n).zip(args.by_ref().take(n)).collect();
                let (params, args): (Vec<_>, Vec<_>) = (params.collect(), args.collect());
                let body = match (params.is_empty(), args.is_empty()) {
                    (true, true) => *body,
                    (true, false) => Expr::call(*body, args),
                    (false, _) => Expr::lambda(params, *body),
                };
                bound
                    .into_iter()
                    .rev()
                    .fold(body, |body, (p, a)| Expr::let_(Pat::Var(p), a, body))
            }
            // `(f a) b` is `f a b`, unless `f a` is the call of a thunk.
            Expr::Call(f, mut first) if !first.is_empty() && !args.is_empty() => {
                first.extend(args);
                Expr::call(*f, first)
            }
            f => Expr::Call(Box::new(f), args),
        }
    }

    /// The tuple of the expressions: unit if there are none, the expression itself if there is one.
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

    /// The field `i` of a tuple with `arity` fields.
    pub fn tuple_field(e: Expr, arity: usize, i: usize) -> Self {
        match e {
            Expr::Tuple(mut es) => es.swap_remove(i),
            e if arity == 1 => e,
            e => Expr::TupleField(Box::new(e), arity, i),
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

    /// An `if`, with its unit branch last unless the other is an `if`.
    pub fn if_(cond: Expr, then: Expr, els: Expr) -> Self {
        match (then, els) {
            (Expr::Literal(Literal::Unit), els)
                if !matches!(els, Expr::Literal(Literal::Unit) | Expr::If(..)) =>
            {
                Expr::If(
                    Box::new(Expr::not(cond)),
                    Box::new(els),
                    Box::new(Expr::unit()),
                )
            }
            (then, els) => Expr::If(Box::new(cond), Box::new(then), Box::new(els)),
        }
    }

    pub fn let_(pat: Pat, value: Expr, mut body: Expr) -> Self {
        match pat {
            Pat::Literal(Literal::Unit) => Expr::seq(vec![value, body]),
            // The body is what the pattern binds.
            pat if pat.as_expr().as_ref() == Some(&body) => value,
            // A variable that is used at most once, or bound to a trivial value, is inlined.
            Pat::Var(name) if value.is_trivial() || body.occurrences(&name) == 1 => {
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
        Expr::Lambda(params, Box::new(body))
    }

    pub fn bin_op(op: BinOp, a: Expr, b: Expr) -> Self {
        Expr::BinOp(op, Box::new(a), Box::new(b))
    }

    pub fn not(e: Expr) -> Self {
        Expr::Not(Box::new(e))
    }

    /// Whether this is a value that can be copied and evaluated anywhere for free.
    pub fn is_trivial(&self) -> bool {
        matches!(self, Expr::Var(_) | Expr::Literal(_))
            || matches!(self, Expr::Fun(_, args) if args.is_empty())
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
                *self = Expr::call(value.clone(), std::mem::take(args));
            }
            e => e.for_each_child(|e| e.subst(name, value)),
        }
    }

    /// Calls `f` on each direct subexpression.
    fn for_each_child(&mut self, mut f: impl FnMut(&mut Expr)) {
        match self {
            Expr::Var(_) | Expr::Literal(_) | Expr::Panic => {}
            Expr::Call(g, es) => {
                f(g);
                es.iter_mut().for_each(f)
            }
            Expr::Fun(_, es)
            | Expr::Adt(_, _, es)
            | Expr::Tuple(es)
            | Expr::List(es)
            | Expr::Seq(es) => es.iter_mut().for_each(f),
            Expr::Field(e, ..) | Expr::TupleField(e, ..) | Expr::Lambda(_, e) | Expr::Not(e) => {
                f(e)
            }
            Expr::Match(e, arms) => {
                f(e);
                arms.iter_mut().for_each(|(_, e)| f(e))
            }
            Expr::If(a, b, c) => {
                f(a);
                f(b);
                f(c)
            }
            Expr::Let(_, a, b) | Expr::BinOp(_, a, b) => {
                f(a);
                f(b)
            }
        }
    }
}

impl Pat {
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
        while let Some(id) = todo.pop() {
            let Some(tdecl) = krate.type_decls.get(id) else {
                continue;
            };
            let name = tdecl.item_meta.name.debug_repr(krate);
            if tdecl.item_meta.is_local
                && !HIDDEN_TYPES.contains(&name.as_str())
                && !decls.decls.contains_key(&id)
            {
                let decl = decls.decl(tdecl, &name);
                decls.decls.insert(id, decl);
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
            TypeDeclKind::Enum(variants) => DeclKind::Enum(
                variants
                    .iter()
                    .map(|variant| Variant {
                        variant,
                        fields: match variant.fields.as_raw_slice() {
                            // Transform `Foo(Box<(A, B, ..)>)` into `Foo(A, B, ..)`.
                            // They serialize the same so this is safe!
                            [field]
                                if field.is_positional
                                    && let Some(tys) = boxed_tuple(&field.ty) =>
                            {
                                tys.iter()
                                    .enumerate()
                                    .map(|(i, ty)| Field {
                                        field: Cow::Owned(charon_lib::ast::Field {
                                            name: format!("_{i}"),
                                            ty: ty.clone(),
                                            ..field.clone()
                                        }),
                                        ty: self.ty(ty),
                                    })
                                    .collect()
                            }
                            _ => self.fields(&variant.fields),
                        },
                    })
                    .collect(),
            ),
            TypeDeclKind::Union(..) | TypeDeclKind::Opaque | TypeDeclKind::Error(_) => {
                panic!("unsupported type declaration: {name}")
            }
        };
        Decl { tdecl, kind, dedup }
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

    /// Whether the representation of `ty` mentions the type parameter `var`.
    pub fn represents_type_var(&self, ty: &charon_lib::ast::Ty, var: TypeVarId) -> bool {
        let represents = |ty| self.represents_type_var(ty, var);
        match ty.kind() {
            TyKind::TypeVar(DeBruijnVar::Free(v)) => *v == var,
            TyKind::Adt(tref) => {
                let name = self.krate.item_name(tref.id).debug_repr(self.krate);
                let is_vec = matches!(
                    name.as_str(),
                    "charon_lib::ids::index_vec::IndexVec" | "index_vec::idxslice::IndexSlice"
                );
                tref.generics
                    .types
                    .iter()
                    .skip(is_vec as usize)
                    .any(represents)
            }
            TyKind::Ref(_, ty, _)
            | TyKind::RawPtr(ty, _)
            | TyKind::Slice(ty, _)
            | TyKind::Array(ty, ..) => represents(ty),
            TyKind::FnPtr(sig) => {
                let sig = &sig.skip_binder;
                sig.inputs.iter().chain([&sig.output]).any(represents)
            }
            _ => false,
        }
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
                        // `IndexSlice<I, [T]>`.
                        "index_vec::idxslice::IndexSlice" => args.pop().unwrap(),
                        "charon_lib::ids::index_map::IndexMap" => Ty::IndexMap(arg(), arg()),
                        "indexmap::map::IndexMap" => Ty::Pairs(arg(), arg()),
                        _ => Ty::Adt(tref.id, args),
                    },
                }
            }
            _ => unimplemented!("{ty:?}"),
        }
    }
}

/// The components of `Box<(A, B, ..)>`.
pub fn boxed_tuple(ty: &charon_lib::ast::Ty) -> Option<&[charon_lib::ast::Ty]> {
    if let Some(boxed) = ty.as_adt()
        && let Some(BuiltinAdt::Box) = boxed.as_builtin()
        && let Some(tuple) = boxed.generics.types[0].as_adt()
        && let Some(BuiltinAdt::Tuple) = tuple.as_builtin()
    {
        Some(tuple.generics.types.as_raw_slice())
    } else {
        None
    }
}
