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
    /// `Vec<T>`, `ThinVec<T>`, `IndexVec<I, T>`, or a slice.
    List(Box<Ty>),
    /// `IndexMap<I, T>`.
    IndexMap(Box<Ty>, Box<Ty>),
    /// `indexmap::IndexMap<K, V>`, a list of key-value pairs.
    Pairs(Box<Ty>, Box<Ty>),
}

pub struct Field<'a> {
    /// The Rust field; the components of a boxed tuple are fields of their own.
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

/// A pure function, translated from a Rust function.
pub struct Fun {
    pub id: FunDeclId,
    /// The dictionaries of the `Pretty` bounds of the function, then its parameters.
    pub params: Vec<String>,
    pub body: Expr,
}

#[derive(Debug, Clone)]
pub enum Literal {
    Bool(bool),
    Int(i128),
    /// A 128-bit integer.
    BigInt(String),
    Char(char),
    Str(String),
    Unit,
}

/// The implementation of a bound: `Pretty::pretty` for some type, or an id type for `Idx`.
#[derive(Debug, Clone)]
pub enum Dict {
    /// The method of an impl, with the dictionaries for the bounds of the impl.
    Impl(FunDeclId, Vec<Dict>),
    /// A dictionary parameter.
    Var(String),
    /// An id type.
    Idx(TypeDeclId),
}

#[derive(Debug, Clone)]
pub enum Callee {
    /// A function, with the dictionaries for its `Pretty` and `Idx` bounds.
    Fun(FunDeclId, Vec<Dict>),
    /// A local function: a dictionary or a join point.
    Var(String),
}

#[derive(Debug, Clone)]
pub enum Expr {
    Var(String),
    Literal(Literal),
    Call(Callee, Vec<Expr>),
    /// A function, as a value.
    Fun(Callee),
    /// A value of an enum or struct.
    Adt(TypeDeclId, Option<VariantId>, Vec<Expr>),
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    /// A field of a struct.
    Field(Box<Expr>, TypeDeclId, FieldId),
    /// A field of a tuple with the given number of fields.
    TupleField(Box<Expr>, usize, usize),
    Match(Box<Expr>, Vec<(Pat, Expr)>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(Pat, Box<Expr>, Box<Expr>),
    Lambda(Vec<String>, Box<Expr>),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Panic,
}

#[derive(Debug, Clone)]
pub enum Pat {
    Wildcard,
    Var(String),
    Literal(Literal),
    /// A variant of an enum, with patterns for its fields.
    Variant(TypeDeclId, VariantId, Vec<Pat>),
    Tuple(Vec<Pat>),
}

/// The IR declarations of the types reachable from the given types, except the foreign and hidden
/// ones.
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
                            // `Foo(Box<(A, B, ..)>)` serializes as `Foo(A, B, ..)`.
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

    /// Whether the representation of `ty` mentions the type parameter `var`. The index types of
    /// vectors aren't represented.
    pub fn represents_type_var(&self, ty: &charon_lib::ast::Ty, var: TypeVarId) -> bool {
        let represents = |ty| self.represents_type_var(ty, var);
        match ty.kind() {
            TyKind::TypeVar(DeBruijnVar::Free(v) | DeBruijnVar::Bound(_, v)) => *v == var,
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
