import Charon.Generated.Ast
import Charon.Generated.BEq

/-!
Hand-written definitions that the generated pretty-printer (`Charon.Generated.Print`) relies on:
the printing monad, the formatting context, and the library functions of the printer (see
`LibFun` in `charon/src/bin/generate-asts/ir.rs`). The generated code calls everything in the
`PrintM` monad, so the library functions are monadic even when they are pure.
-/

namespace Charon

/-- A reference to a translated item; mirrors `charon_lib::ast::krate::ItemRef`. -/
inductive ItemRef where
  | «Type» (_0 : TypeDecl)
  | Fun (_0 : FunDecl)
  | Global (_0 : GlobalDecl)
  | TraitDecl (_0 : TraitDecl)
  | TraitImpl (_0 : TraitImpl)

namespace Print

/-- The printers write their output in the state of the monad. -/
abbrev PrintM := EStateM String String

/-- The output of the Rust printers, which is the state of `PrintM` here. -/
abbrev Output := Unit

/-- The formatting context; mirrors `charon_lib::pretty::formatter::FmtCtx`. -/
structure FmtCtx where
  krate : Option TranslatedCrate := none
  /-- The generic parameters in scope, innermost binder first. -/
  generics : List GenericParams := []
  localNames : Option (Array String) := none
  indentLevel : Nat := 0
  linePrefix : String := ""

def write (s : String) : PrintM Unit := modify (· ++ s)

/-- Approximates Rust's `char::escape_debug`, which escapes the characters that aren't printable. -/
def escapeDebug (c : Char) : String :=
  match c with
  | '\x00' => "\\0" | '\t' => "\\t" | '\r' => "\\r" | '\n' => "\\n" | '\\' => "\\\\"
  | '\'' => "\\'" | '"' => "\\\""
  | c =>
    let n := c.toNat
    -- The same ranges as `escaped_char_ranges` in `charon-ml/src/PrintUtils.ml`.
    let escaped := [(0x00, 0x1f), (0x7f, 0xa0), (0xad, 0xad), (0x300, 0x36f), (0x1680, 0x1680),
      (0x2000, 0x200f), (0x2028, 0x202f), (0x205f, 0x206f), (0x20d0, 0x20ff), (0x3000, 0x3000),
      (0xe000, 0xf8ff), (0xfdd0, 0xfdef), (0xfe00, 0xfe0f), (0xfe20, 0xfe2f), (0xfeff, 0xfeff),
      (0xfff0, 0xfffb), (0xfffe, 0xffff), (0x1fffe, 0x1ffff), (0x2fffe, 0x2ffff),
      (0x3fffe, 0x3ffff), (0x40000, 0x10ffff)]
    if escaped.any fun (lo, hi) => lo ≤ n && n ≤ hi then
      "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
    else c.toString

/-- Mirrors `charon_lib::pretty::formatter::compute_local_names`. -/
def computeLocalNames (locals : Locals) : Array String := Id.run do
  let withId (l : Local) := s!"{l.name.getD ""}_{l.index.index}"
  let mut counts : List (String × Nat) := []
  let incr (counts : List (String × Nat)) (name : String) :=
    match counts.lookup name with
    | some n => (name, n + 1) :: counts.filter (·.1 != name)
    | none => (name, 1) :: counts
  for l in locals.locals do
    counts := incr counts (withId l)
    if let some name := l.name then
      counts := incr counts name
  return locals.locals.map fun l =>
    match l.name with
    | some name => if name != "" && counts.lookup name == some 1 then name else withId l
    | none => withId l

variable {α β I : Type}

def listLen (xs : Array α) : PrintM Nat := pure xs.size
def listRepeat (x : α) (n : Nat) : PrintM (Array α) := pure (Array.replicate n x)
def listEnumerate (xs : Array α) : PrintM (Array (Nat × α)) := pure (xs.mapIdx fun i x => (i, x))
def listFilter (xs : Array α) (f : α → PrintM Bool) : PrintM (Array α) := xs.filterM f
def listFind (xs : Array α) (f : α → PrintM Bool) : PrintM (Option α) := xs.findM? f
def listFindMap (xs : Array α) (f : α → PrintM (Option β)) : PrintM (Option β) := xs.findSomeM? f
def listMap (xs : Array α) (f : α → PrintM β) : PrintM (Array β) := xs.mapM f
def listAny (xs : Array α) (f : α → PrintM Bool) : PrintM Bool := xs.anyM f
def listSkip (xs : Array α) (n : Nat) : PrintM (Array α) := pure (xs.extract n xs.size)
def listTake (xs : Array α) (n : Nat) : PrintM (Array α) := pure (xs.extract 0 n)
def listZip (xs : Array α) (ys : Array β) : PrintM (Array (α × β)) := pure (xs.zip ys)
def listNthOpt (xs : Array α) (i : Nat) : PrintM (Option α) := pure xs[i]?

def itemIdMapGet (m : Array (ItemId × α)) (id : ItemId) : PrintM (Option α) :=
  pure ((m.find? (·.1 == id)).map (·.2))

def indexMapGet [Idx I] (m : IndexMap I α) (id : I) : PrintM (Option α) := pure (m.get? id)
def indexMapIsEmpty (m : IndexMap I α) : PrintM Bool := pure m.values.isEmpty
def indexMapValues (m : IndexMap I α) : PrintM (Array α) := pure m.values
def indexMapBindings [Idx I] (m : IndexMap I α) : PrintM (Array (I × α)) := pure m.enumerate

/-- `ItemMap`s are represented by their contents. -/
def itemMapGetPure [Idx I] (m : Array (Except NotTranslated α)) (id : I) : Option α :=
  m[Idx.index id]? >>= Except.toOption
def itemMapGet [Idx I] (m : Array (Except NotTranslated α)) (id : I) : PrintM (Option α) :=
  pure (itemMapGetPure m id)
def itemMapValues (m : Array (Except NotTranslated α)) : PrintM (Array α) :=
  pure (m.filterMap Except.toOption)
def itemMapBindings [Idx I] (m : Array (Except NotTranslated α)) : PrintM (Array (I × α)) :=
  pure ((m.mapIdx fun i x => (i, x)).filterMap fun (i, x) => x.toOption.map (Idx.ofIndex i, ·))

def idToInt [Idx I] (id : I) : PrintM Nat := pure (Idx.index id)
def idFromInt [Idx I] (n : Nat) : PrintM I := pure (Idx.ofIndex n)

def prettyBool (b : Bool) (_ : FmtCtx) (_ : Output) : PrintM Unit := write (toString b)
def prettyChar (c : Char) (_ : FmtCtx) (_ : Output) : PrintM Unit := write c.toString
def prettyInt [ToString α] (n : α) (_ : FmtCtx) (_ : Output) : PrintM Unit := write (toString n)
def prettyBigInt [ToString α] (n : α) (_ : FmtCtx) (_ : Output) : PrintM Unit :=
  write (toString n)
def prettyStr (s : String) (_ : FmtCtx) (_ : Output) : PrintM Unit := write s

def fmtCtxBinderDepth (c : FmtCtx) : PrintM Nat := pure c.generics.length

def fmtCtxBoundParam {Id P : Type} (c : FmtCtx) (var : DeBruijnVar Id)
    (find : GenericParams → Id → PrintM (Option P)) : PrintM (Option (P × Id × Nat)) := do
  if c.generics.isEmpty then return none
  let depth := c.generics.length - 1
  let (dbid, varid) := match var with
    | .Bound dbid id => (dbid, id)
    | .Free id => (depth, id)
  let some generics := c.generics[dbid]? | return none
  let some param ← find generics varid | return none
  return some (param, varid, depth - dbid)

def fmtCtxCurrentFieldName (_ : FmtCtx) (_ : Output) (_ : VariantId) (id : FieldId) :
    PrintM Unit := write (toString id.index)
def fmtCtxCurrentVariantName (_ : FmtCtx) (_ : Output) (id : VariantId) : PrintM Unit :=
  write (toString id.index)
def fmtCtxGetCrate (c : FmtCtx) : PrintM (Option TranslatedCrate) := pure c.krate
-- We don't support these options.
def fmtCtxHideStorageStatements (_ : FmtCtx) : PrintM Bool := pure false
def fmtCtxIncludeLayouts (_ : FmtCtx) : PrintM Bool := pure false
def fmtCtxIncludeSafety (_ : FmtCtx) : PrintM Bool := pure false
def fmtCtxSetCurrentType (c : FmtCtx) (_ : TypeDeclId) : PrintM FmtCtx := pure c
def safetyComment (_ : FmtCtx) (_ : Output) (_ : α) : PrintM Unit := pure ()

def fmtCtxIncreaseIndent (c : FmtCtx) : PrintM FmtCtx :=
  pure { c with indentLevel := c.indentLevel + 1 }

def fmtCtxJoinWith (c : FmtCtx) (out : Output) (xs : Array α) (sep : String)
    (f : FmtCtx → Output → α → PrintM Unit) : PrintM Unit := do
  for h : i in [0:xs.size] do
    if i > 0 then write sep
    f c out xs[i]

def fmtCtxList (pretty : α → FmtCtx → Output → PrintM Unit) (c : FmtCtx) (out : Output)
    (sep : String) (xs : Array α) : PrintM Unit :=
  fmtCtxJoinWith c out xs sep fun c out x => pretty x c out

def fmtCtxLocalName (c : FmtCtx) (id : LocalId) : PrintM (Option String) :=
  pure (c.localNames >>= (·[id.index]?))

def fmtCtxNewline (c : FmtCtx) (_ : Output) : PrintM Unit :=
  write ("\n" ++ c.linePrefix ++ String.join (List.replicate c.indentLevel "    "))

def fmtCtxNoGenerics (c : FmtCtx) : PrintM FmtCtx := pure { c with generics := [] }
def fmtCtxSetGenerics (c : FmtCtx) (generics : GenericParams) : PrintM FmtCtx :=
  pure { c with generics := [generics] }
def fmtCtxPushParams (c : FmtCtx) (generics : GenericParams) : PrintM FmtCtx :=
  pure { c with generics := generics :: c.generics }
def fmtCtxPushBoundRegions (c : FmtCtx) (regions : Array RegionParam) : PrintM FmtCtx :=
  pure { c with generics := { (default : GenericParams) with regions } :: c.generics }

def fmtCtxPushAnonymizedParams (c : FmtCtx) (params : GenericParams) : PrintM FmtCtx :=
  let params := { (default : GenericParams) with
    regions := params.regions.map ({ · with name := some "_" })
    types := params.types.map ({ · with name := "_" })
    const_generics := params.const_generics.map ({ · with name := "_" })
    trait_clauses := params.trait_clauses }
  pure { c with generics := params :: c.generics }

def fmtCtxSetLinePrefix (c : FmtCtx) (linePrefix : String) : PrintM FmtCtx :=
  pure { c with linePrefix }
def fmtCtxSetLocals (c : FmtCtx) (locals : Locals) : PrintM FmtCtx :=
  pure { c with localNames := some (computeLocalNames locals) }

/-- Writes what `print` writes, as a Rust string literal. -/
def fmtCtxQuoted (c : FmtCtx) (out : Output) (print : FmtCtx → Output → PrintM Unit) :
    PrintM Unit := do
  let saved ← get
  set ""
  print c out
  let text ← get
  set saved
  -- Like `escapeDebug`, except that strings don't escape single quotes.
  write ("\"" ++ String.join (text.toList.map fun c => if c == '\'' then "'" else escapeDebug c)
    ++ "\"")

def escapeChar (c : Char) : PrintM String := pure (escapeDebug c)
def escapeStr (s : String) : PrintM String := pure ((s.replace "\\" "\\\\").replace "\n" "\\n")

def hexByte (b : Nat) : PrintM String :=
  let digits := Nat.toDigits 16 b
  pure ("0x" ++ String.ofList (if digits.length < 2 then '0' :: digits else digits))

def strChars (s : String) : PrintM (Array Char) := pure s.toList.toArray

/-- Mirrors Rust's `str::lines`. -/
def strLines (s : String) : PrintM (Array String) :=
  let lines := s.splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  pure (lines.map fun l => if l.endsWith "\r" then l.dropEnd 1 |>.toString else l).toArray

/-- The name of an item, whether it was translated or not. -/
def itemName [Idx I] (m : Array (Except NotTranslated α)) (itemMeta : α → ItemMeta) (id : I) :
    Name :=
  match m[Idx.index id]? with
  | some (.ok item) => (itemMeta item).name
  | some (.error notTranslated) => notTranslated.name
  | none => #[]

/-- The types of the fields of a tuple type. Unlike the Rust version, this doesn't substitute the
generics of partially-monomorphized tuples. -/
def tyAsTupleFields (ty : Ty) (krate : TranslatedCrate) : PrintM (Array Ty) :=
  pure (match ty with
    | .Adt tref =>
      let isInstantiated := (itemName krate.type_decls (·.item_meta) tref.id).any fun
        | .Instantiated .. => true
        | _ => false
      match isInstantiated, itemMapGetPure krate.type_decls tref.id with
      | true, some { kind := .Struct fields, .. } => fields.map (·.ty)
      | _, _ => tref.generics.types
    | _ => #[])

def tyIsUnit (ty : Ty) : PrintM Bool :=
  pure (match ty with
    -- Like `Ty::mk_unit`.
    | .Adt tref => tref.id.index == 0 && tref.builtin == some .Tuple && tref.generics == default
    | _ => false)

def crateGetItem (krate : TranslatedCrate) (id : ItemId) : PrintM (Option ItemRef) :=
  pure (match id with
    | .«Type» id => (itemMapGetPure krate.type_decls id).map .«Type»
    | .Fun id => (itemMapGetPure krate.fun_decls id).map .Fun
    | .Global id => (itemMapGetPure krate.global_decls id).map .Global
    | .TraitDecl id => (itemMapGetPure krate.trait_decls id).map .TraitDecl
    | .TraitImpl id => (itemMapGetPure krate.trait_impls id).map .TraitImpl)

def crateItemShortName (krate : TranslatedCrate) (id : ItemId) : PrintM Name :=
  match (krate.short_names.find? (·.1 == id)) with
  | some (_, n) => pure n
  | none => pure (match id with
    | .«Type» id => itemName krate.type_decls (·.item_meta) id
    | .Fun id => itemName krate.fun_decls (·.item_meta) id
    | .Global id => itemName krate.global_decls (·.item_meta) id
    | .TraitDecl id => itemName krate.trait_decls (·.item_meta) id
    | .TraitImpl id => itemName krate.trait_impls (·.item_meta) id)

def declarationGroupGetIds (g : DeclarationGroup) : PrintM (Array ItemId) :=
  let ids {Id : Type} (g : GDeclarationGroup Id) (f : Id → ItemId) : Array ItemId :=
    match g with
    | .NonRec id => #[f id]
    | .Rec ids => ids.map f
  pure (match g with
    | .«Type» g => ids g .«Type»
    | .Fun g => ids g .Fun
    | .Global g => ids g .Global
    | .TraitDecl g => ids g .TraitDecl
    | .TraitImpl g => ids g .TraitImpl
    | .Mixed g => ids g id)

def traitDeclRefSplitSelf (tref : TraitDeclRef) : PrintM (Option Ty × TraitDeclRef) :=
  let types := tref.generics.types
  pure (match types[0]? with
    | some selfTy =>
      (some selfTy, { tref with generics := { tref.generics with types := types.extract 1 } })
    | none => (none, tref))

end Print

end Charon
