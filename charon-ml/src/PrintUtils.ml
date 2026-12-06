open Values
open Meta
open Types
open Expressions
open GAst
open TypesUtils

let option_to_string (to_string : 'a -> string) (x : 'a option) : string =
  match x with
  | Some x -> "Some (" ^ to_string x ^ ")"
  | None -> "None"

let block_id_to_string (id : UllbcAst.BlockId.id) : string =
  "bb" ^ UllbcAst.BlockId.to_string id

(** The formatting environment can be incomplete: if some information is missing
    (for instance we can't find the type variable for a given index) we print
    the id in raw format. *)
type fmt_env = {
  crate : crate option;
  generics : generic_params list;
      (** We have a stack of generic parameters, because we can dive into
          binders (for instance because of the arrow type). *)
  locals : (local_id * string option) list;
      (** The local variable display names don't need to be ordered (same as the
          generics). *)
  indent_level : int;  (** The indentation of the printed lines. *)
  line_prefix : string;
      (** Written at the start of every new line, before the indentation. *)
}

let of_crate (crate : crate) : fmt_env =
  {
    crate = Some crate;
    generics = [];
    locals = [];
    indent_level = 0;
    line_prefix = "";
  }

let fmt_env_push_generics_and_preds (env : fmt_env) (generics : generic_params)
    : fmt_env =
  { env with generics = generics :: env.generics }

let fmt_env_replace_generics_and_preds (env : fmt_env)
    (generics : generic_params) : fmt_env =
  { env with generics = [ generics ] }

let fmt_env_push_regions (env : fmt_env) (regions : region_param list) : fmt_env
    =
  {
    env with
    generics = { TypesUtils.empty_generic_params with regions } :: env.generics;
  }

let pp_string = Format.pp_print_string

let pp_to_string (pp : Format.formatter -> unit) : string =
  let buf = Buffer.create 4096 in
  let fmt = Format.formatter_of_buffer buf in
  pp fmt;
  Format.pp_print_flush fmt ();
  Buffer.contents buf

let pp_sep_list (sep : string) (pp : Format.formatter -> 'a -> unit)
    (fmt : Format.formatter) (xs : 'a list) : unit =
  let rec loop = function
    | [] -> ()
    | [ x ] -> pp fmt x
    | x :: xs ->
        pp fmt x;
        pp_string fmt sep;
        loop xs
  in
  loop xs

let pp_integer_type (fmt : Format.formatter) = function
  | Signed Isize -> pp_string fmt "isize"
  | Signed I8 -> pp_string fmt "i8"
  | Signed I16 -> pp_string fmt "i16"
  | Signed I32 -> pp_string fmt "i32"
  | Signed I64 -> pp_string fmt "i64"
  | Signed I128 -> pp_string fmt "i128"
  | Unsigned Usize -> pp_string fmt "usize"
  | Unsigned U8 -> pp_string fmt "u8"
  | Unsigned U16 -> pp_string fmt "u16"
  | Unsigned U32 -> pp_string fmt "u32"
  | Unsigned U64 -> pp_string fmt "u64"
  | Unsigned U128 -> pp_string fmt "u128"

let pp_float_type (fmt : Format.formatter) = function
  | F16 -> pp_string fmt "f16"
  | F32 -> pp_string fmt "f32"
  | F64 -> pp_string fmt "f64"
  | F128 -> pp_string fmt "f128"

let pp_scalar_type (fmt : Format.formatter) (ty : scalar_type) : unit =
  match ty with
  | TInteger ity -> pp_integer_type fmt ity
  | TFloat fty -> pp_float_type fmt fty
  | TBool -> pp_string fmt "bool"
  | TChar -> pp_string fmt "char"

let pp_big_int (fmt : Format.formatter) (bi : big_int) : unit =
  pp_string fmt (Z.to_string bi)

let pp_integer_value (fmt : Format.formatter) (v : integer_value) : unit =
  Format.fprintf fmt "%a%a" pp_big_int (Scalars.get_val v) pp_integer_type
    (Scalars.get_ty v)

let pp_float_value (fmt : Format.formatter) (fv : float_value) : unit =
  Format.fprintf fmt "%s%a" fv.float_value pp_float_type fv.float_ty

let escape_string (s : string) : string =
  let buf = Buffer.create (String.length s) in
  String.iter
    (function
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\n' -> Buffer.add_string buf "\\n"
      | c -> Buffer.add_char buf c)
    s;
  Buffer.contents buf

let uchar_to_utf8 (c : Uchar.t) : string =
  let i = Uchar.to_int c in
  let byte n = Char.chr (n land 0xff) in
  let cont n = byte (0x80 lor (n land 0x3f)) in
  if i <= 0x7f then String.make 1 (byte i)
  else if i <= 0x7ff then
    String.init 2 (function
      | 0 -> byte (0xc0 lor ((i lsr 6) land 0x1f))
      | _ -> cont i)
  else if i <= 0xffff then
    String.init 3 (function
      | 0 -> byte (0xe0 lor ((i lsr 12) land 0x0f))
      | 1 -> cont (i lsr 6)
      | _ -> cont i)
  else
    String.init 4 (function
      | 0 -> byte (0xf0 lor ((i lsr 18) land 0x07))
      | 1 -> cont (i lsr 12)
      | 2 -> cont (i lsr 6)
      | _ -> cont i)

(* Chars that Rust's `char::escape_debug` escapes. Rust decides based on
   unicode tables (control, private use, whitespace, grapheme extender,
   default-ignorable, format, unassigned); we approximate them with the most
   common ranges. *)
let escaped_char_ranges =
  [
    (0x00, 0x1f) (* control *);
    (0x7f, 0xa0) (* control, no-break space *);
    (0xad, 0xad) (* soft hyphen *);
    (0x300, 0x36f) (* combining diacritical marks *);
    (0x1680, 0x1680) (* ogham space mark *);
    (0x2000, 0x200f) (* spaces, zero-width chars, direction marks *);
    (0x2028, 0x202f) (* line/paragraph separators, bidi controls, space *);
    (0x205f, 0x206f) (* space, invisible operators, bidi controls *);
    (0x20d0, 0x20ff) (* combining marks for symbols *);
    (0x3000, 0x3000) (* ideographic space *);
    (0xe000, 0xf8ff) (* private use *);
    (0xfdd0, 0xfdef) (* noncharacters *);
    (0xfe00, 0xfe0f) (* variation selectors *);
    (0xfe20, 0xfe2f) (* combining half marks *);
    (0xfeff, 0xfeff) (* byte order mark *);
    (0xfff0, 0xfffb) (* unassigned, interlinear annotation controls *);
    (0xfffe, 0xffff) (* noncharacters *);
    (0x1fffe, 0x1ffff) (* noncharacters *);
    (0x2fffe, 0x2ffff) (* noncharacters *);
    (0x3fffe, 0x3ffff) (* noncharacters *);
    (0x40000, 0x10ffff) (* unassigned, tags, variation selectors, private use *);
  ]

(* Mirror Rust's `char::escape_debug` *)
let escape_char_debug (c : Uchar.t) : string =
  let i = Uchar.to_int c in
  match i with
  | 0x00 -> "\\0"
  | 0x09 -> "\\t"
  | 0x0a -> "\\n"
  | 0x0d -> "\\r"
  | 0x5c -> "\\\\"
  | 0x27 -> "\\'"
  | 0x22 -> "\\\""
  | _ when i >= 0x20 && i <= 0x7e -> uchar_to_utf8 c
  | _ when List.exists (fun (lo, hi) -> lo <= i && i <= hi) escaped_char_ranges
    -> Printf.sprintf "\\u{%x}" i
  | _ -> uchar_to_utf8 c

let pp_g_region_group (pp_rid : Format.formatter -> 'rid -> unit)
    (pp_id : Format.formatter -> 'id -> unit) (fmt : Format.formatter)
    (gr : ('rid, 'id) g_region_group) : unit =
  let { id; regions; parents } = gr in
  Format.fprintf fmt "{ id: %a; regions: [%a]; parents: [%a] }" pp_id id
    (pp_sep_list ", " pp_rid) regions (pp_sep_list ", " pp_id) parents

let pp_region_var_group (fmt : Format.formatter) (gr : region_var_group) : unit
    =
  pp_g_region_group
    (fun fmt rid -> pp_string fmt (RegionId.to_string rid))
    (fun fmt id -> pp_string fmt (RegionGroupId.to_string id))
    fmt gr

let pp_region_var_groups (fmt : Format.formatter) (gl : region_var_groups) :
    unit =
  pp_sep_list "\n" pp_region_var_group fmt gl

(** The name of the pointer method that corresponds to an offset projection. *)
let offset_method (in_bounds : bool) : string =
  if in_bounds then "offset" else "wrapping_offset"

let pp_ref_kind (fmt : Format.formatter) (rk : ref_kind) : unit =
  match rk with
  | RMut -> pp_string fmt "Mut"
  | RShared -> pp_string fmt "Shared"

let de_bruijn_var_to_pretty_string show_varid var : string =
  match var with
  | Bound (dbid, varid) -> show_de_bruijn_id dbid ^ "_" ^ show_varid varid
  | Free varid -> "Free(" ^ show_varid varid ^ ")"

let region_db_var_to_pretty_string (var : region_db_var) : string =
  "'" ^ de_bruijn_var_to_pretty_string RegionId.to_string var

let type_db_var_to_pretty_string (var : type_db_var) : string =
  "@Type" ^ de_bruijn_var_to_pretty_string TypeVarId.to_string var

let type_var_id_to_pretty_string (id : type_var_id) : string =
  "@Type" ^ TypeVarId.to_string id

let type_param_to_string (tv : type_param) : string = tv.name

let const_generic_var_id_to_pretty_string (id : const_generic_var_id) : string =
  "@ConstGeneric" ^ ConstGenericVarId.to_string id

let const_generic_db_var_to_pretty_string (var : const_generic_db_var) : string
    =
  "@ConstGeneric"
  ^ de_bruijn_var_to_pretty_string ConstGenericVarId.to_string var

let const_generic_param_to_string (ty_to_string : ty -> string)
    (v : const_generic_param) : string =
  "const " ^ v.name ^ " : " ^ ty_to_string v.ty

let trait_clause_id_to_pretty_string (id : trait_clause_id) : string =
  "TraitClause" ^ TraitClauseId.to_string id

let trait_clause_id_format_as_implied (id : trait_clause_id) : string =
  "ImpliedClause" ^ TraitClauseId.to_string id

let trait_db_var_to_pretty_string (var : trait_db_var) : string =
  "TraitClause" ^ de_bruijn_var_to_pretty_string TraitClauseId.to_string var

let type_decl_id_to_pretty_string (id : type_decl_id) : string =
  "TypeDecl@" ^ TypeDeclId.to_string id

let fun_decl_id_to_pretty_string (id : FunDeclId.id) : string =
  "FunDecl@" ^ FunDeclId.to_string id

let global_decl_id_to_pretty_string (id : GlobalDeclId.id) : string =
  "GlobalDecl@" ^ GlobalDeclId.to_string id

let trait_decl_id_to_pretty_string (id : trait_decl_id) : string =
  "TraitDecl@" ^ TraitDeclId.to_string id

let trait_impl_id_to_pretty_string (id : trait_impl_id) : string =
  "TraitImpl@" ^ TraitImplId.to_string id

let variant_id_to_pretty_string (id : variant_id) : string =
  "Variant@" ^ VariantId.to_string id

let field_id_to_pretty_string (id : field_id) : string =
  "Field@" ^ FieldId.to_string id

let tab_incr = "    "

type 'id de_bruijn_var_location = { dbid : int; varid : 'id }

let binding_level_suffix (level : int) : string =
  if level <= 0 then "" else "_" ^ string_of_int level

let current_binding_level_suffix (env : fmt_env) : string =
  binding_level_suffix (List.length env.generics - 1)

let de_bruijn_var_location (env : fmt_env) (var : 'id de_bruijn_var) :
    'id de_bruijn_var_location option =
  if List.length env.generics = 0 then None
  else
    let dbid, varid =
      match var with
      | Bound (dbid, varid) -> (dbid, varid)
      | Free varid -> (List.length env.generics - 1, varid)
    in
    Some { dbid; varid }

let de_bruijn_var_binding_level_suffix (env : fmt_env) (var : 'id de_bruijn_var)
    : string =
  match de_bruijn_var_location env var with
  | None -> ""
  | Some { dbid; _ } ->
      binding_level_suffix (List.length env.generics - 1 - dbid)

let generic_params_at_dbid (env : fmt_env) (dbid : int) : generic_params option
    =
  match List.nth_opt env.generics dbid with
  | Some generics -> Some generics
  | None ->
      let index = List.length env.generics - dbid in
      if dbid > 0 && index >= 0 then List.nth_opt env.generics index else None

let find_short_name (env : fmt_env) (id : item_id) : name option =
  match AnyDeclIdHashMap.find_opt id (Option.get env.crate).short_names with
  | Some name -> Some name
  | None -> AnyDeclIdHashMap.find_opt id (Option.get env.crate).item_names

let has_short_name (env : fmt_env) (id : item_id) : name option =
  AnyDeclIdHashMap.find_opt id (Option.get env.crate).short_names

let item_id_to_pretty_string (id : item_id) : string =
  match id with
  | IdType id -> type_decl_id_to_pretty_string id
  | IdFun id -> fun_decl_id_to_pretty_string id
  | IdGlobal id -> global_decl_id_to_pretty_string id
  | IdTraitDecl id -> trait_decl_id_to_pretty_string id
  | IdTraitImpl id -> trait_impl_id_to_pretty_string id

let lookup_var_in_env (env : fmt_env)
    (find_in : generic_params -> 'id -> 'b option) (var : 'id de_bruijn_var) :
    'b option =
  match de_bruijn_var_location env var with
  | None -> None
  | Some { dbid; varid } -> (
      match generic_params_at_dbid env dbid with
      | None -> None
      | Some generics -> (
          match find_in generics varid with
          | None -> None
          | Some r -> Some r))

let region_param_to_string_at_depth (binder_depth : int) (rv : region_param) :
    string =
  let mutability =
    match rv.mutability with
    | LtMutable -> "mut "
    | LtShared | LtUnknown -> ""
  in
  match rv.name with
  | Some name -> mutability ^ name
  | None ->
      let depth = binding_level_suffix (binder_depth - 1) in
      mutability ^ "'_" ^ RegionId.to_string rv.index ^ depth

let region_param_to_string (env : fmt_env) (rv : region_param) : string =
  region_param_to_string_at_depth (List.length env.generics) rv

let lookup_region_param (env : fmt_env) (var : region_db_var) :
    region_param option =
  (* Note that the regions are not necessarily ordered following their indices *)
  let find (generics : generic_params) varid =
    List.find_opt (fun (v : region_param) -> v.index = varid) generics.regions
  in
  lookup_var_in_env env find var

let anonymous_region_param_to_string (env : fmt_env) (var : region_db_var)
    (r : region_param) : string =
  "'_" ^ RegionId.to_string r.index ^ de_bruijn_var_binding_level_suffix env var

let trait_clause_id_to_string_with_suffix (level_suffix : string)
    (id : trait_clause_id) : string =
  trait_clause_id_to_pretty_string id ^ level_suffix

let trait_clause_id_to_string_for_env (env : fmt_env) (id : trait_clause_id) :
    string =
  trait_clause_id_to_string_with_suffix (current_binding_level_suffix env) id

let trait_clause_var_to_string (env : fmt_env) (var : trait_db_var) : string =
  trait_clause_id_to_string_with_suffix
    (de_bruijn_var_binding_level_suffix env var)
    (match var with
    | Bound (_, varid) | Free varid -> varid)

let region_db_var_to_string (env : fmt_env) (var : region_db_var) : string =
  match lookup_region_param env var with
  | None -> region_db_var_to_pretty_string var
  | Some r -> begin
      match r.name with
      | Some name -> name
      | None -> anonymous_region_param_to_string env var r
    end

let type_db_var_to_string (env : fmt_env) (var : type_db_var) : string =
  let find (generics : generic_params) varid =
    List.find_opt (fun (v : type_param) -> v.index = varid) generics.types
  in
  match lookup_var_in_env env find var with
  | None -> type_db_var_to_pretty_string var
  | Some r -> type_param_to_string r

let const_generic_db_var_to_string (env : fmt_env) (var : const_generic_db_var)
    : string =
  let find (generics : generic_params) varid =
    List.find_opt
      (fun (v : const_generic_param) -> v.index = varid)
      generics.const_generics
  in
  match lookup_var_in_env env find var with
  | None -> const_generic_db_var_to_pretty_string var
  | Some r -> r.name

let trait_db_var_to_string (env : fmt_env) (var : trait_db_var) : string =
  match de_bruijn_var_location env var with
  | None -> trait_db_var_to_pretty_string var
  | Some _ -> trait_clause_var_to_string env var

let rec region_to_string_with ty_to_string (env : fmt_env) (r : region) : string
    =
  match r with
  | RLlo ty -> "'llo<" ^ ty_to_string env ty ^ ">"
  | RIntersection (a, b) ->
      "("
      ^ region_to_string_with ty_to_string env a
      ^ " ∩ "
      ^ region_to_string_with ty_to_string env b
      ^ ")"
  | RStatic -> "'static"
  | RErased -> "'_"
  | RBody id -> "'" ^ RegionId.to_string id
  | RVar var -> region_db_var_to_string env var

let outlives_to_string_with ty_to_string env (longer, shorter) =
  let longer =
    match longer with
    | RLlo ty -> ty_to_string env ty
    | region -> region_to_string_with ty_to_string env region
  in
  longer ^ ": " ^ region_to_string_with ty_to_string env shorter

let rec region_binder_params_to_string :
    'a. (fmt_env -> ty -> string) -> fmt_env -> 'a region_binder -> string =
 fun ty_to_string env rb ->
  let regions = List.map (region_param_to_string env) rb.binder_regions in
  let predicates =
    List.map
      (region_binder_to_string ty_to_string
         (outlives_to_string_with ty_to_string)
         env)
      rb.outlives
  in
  String.concat ", " regions
  ^
  if predicates = [] then ""
  else
    (if regions = [] then "" else " ")
    ^ "where "
    ^ String.concat ", " predicates

and region_binder_to_string :
    'a.
    (fmt_env -> ty -> string) ->
    (fmt_env -> 'a -> string) ->
    fmt_env ->
    'a region_binder ->
    string =
 fun ty_to_string value_to_string env rb ->
  let env = fmt_env_push_regions env rb.binder_regions in
  let params = region_binder_params_to_string ty_to_string env rb in
  (if params = "" then "" else "for<" ^ params ^ "> ")
  ^ value_to_string env rb.binder_value

let pp_region_binder ty_to_string
    (pp_value : fmt_env -> Format.formatter -> 'c -> unit) (env : fmt_env)
    (fmt : Format.formatter) (rb : 'c region_binder) : unit =
  let env = fmt_env_push_regions env rb.binder_regions in
  let params = region_binder_params_to_string ty_to_string env rb in
  if params <> "" then Format.fprintf fmt "for<%s> " params;
  pp_value env fmt rb.binder_value

let abi_name (abi : rustc_extern_abi) : string =
  let name, unwind =
    match abi with
    | RustcExternAbiC unwind -> ("C", unwind)
    | RustcExternAbiSystem unwind -> ("system", unwind)
    | RustcExternAbiRust -> ("Rust", false)
    | RustcExternAbiRustCall -> ("rust-call", false)
    | RustcExternAbiRustCold -> ("rust-cold", false)
    | RustcExternAbiRustInvalid -> ("rust-invalid", false)
    | RustcExternAbiRustPreserveNone -> ("rust-preserve-none", false)
    | RustcExternAbiRustTail -> ("tail", false)
    | RustcExternAbiLlvmIntrinsic -> ("llvm-intrinsic", false)
    | RustcExternAbiCustom -> ("custom", false)
    | RustcExternAbiEfiApi -> ("efiapi", false)
    | RustcExternAbiSwift -> ("Swift", false)
    | RustcExternAbiAapcs unwind -> ("aapcs", unwind)
    | RustcExternAbiCmseNonSecureCall -> ("cmse-nonsecure-call", false)
    | RustcExternAbiCmseNonSecureEntry -> ("cmse-nonsecure-entry", false)
    | RustcExternAbiGpuKernel -> ("gpu-kernel", false)
    | RustcExternAbiPtxKernel -> ("ptx-kernel", false)
    | RustcExternAbiAvrInterrupt -> ("avr-interrupt", false)
    | RustcExternAbiAvrNonBlockingInterrupt ->
        ("avr-non-blocking-interrupt", false)
    | RustcExternAbiMsp430Interrupt -> ("msp430-interrupt", false)
    | RustcExternAbiRiscvInterruptM -> ("riscv-interrupt-m", false)
    | RustcExternAbiRiscvInterruptS -> ("riscv-interrupt-s", false)
    | RustcExternAbiX86Interrupt -> ("x86-interrupt", false)
    | RustcExternAbiCdecl unwind -> ("cdecl", unwind)
    | RustcExternAbiStdcall unwind -> ("stdcall", unwind)
    | RustcExternAbiFastcall unwind -> ("fastcall", unwind)
    | RustcExternAbiThiscall unwind -> ("thiscall", unwind)
    | RustcExternAbiVectorcall unwind -> ("vectorcall", unwind)
    | RustcExternAbiSysV64 unwind -> ("sysv64", unwind)
    | RustcExternAbiWin64 unwind -> ("win64", unwind)
  in
  if unwind then name ^ "-unwind" else name

let abi_prefix (abi : rustc_extern_abi) : string =
  match abi with
  | RustcExternAbiRust -> ""
  | _ -> "extern \"" ^ abi_name abi ^ "\" "

let adt_field_to_string (env : fmt_env) (def_id : TypeDeclId.id)
    (opt_variant_id : VariantId.id option) (field_id : FieldId.id) :
    string option =
  match TypeDeclId.Map.find_opt def_id (Option.get env.crate).type_decls with
  | None -> None
  | Some { kind = Opaque; _ } -> None
  | Some def ->
      let fields = type_decl_get_fields def opt_variant_id in
      let field = FieldId.nth fields field_id in
      Some field.field_name

let empty_fmt_env : fmt_env =
  {
    crate = None;
    generics = [];
    locals = [];
    indent_level = 0;
    line_prefix = "";
  }

let local_to_string_with_id (v : local) : string =
  match v.name with
  | None -> "_" ^ LocalId.to_string v.index
  | Some name -> name ^ "_" ^ LocalId.to_string v.index

let compute_local_names (locals : locals) : (local_id * string option) list =
  let name_counts = Hashtbl.create (List.length locals.locals * 2) in
  let add_count name =
    let count =
      match Hashtbl.find_opt name_counts name with
      | None -> 0
      | Some count -> count
    in
    Hashtbl.replace name_counts name (count + 1)
  in
  List.iter
    (fun (local : local) ->
      add_count (local_to_string_with_id local);
      match local.name with
      | None -> ()
      | Some name -> add_count name)
    locals.locals;
  List.map
    (fun (local : local) ->
      let name =
        match local.name with
        | Some name when name <> "" && Hashtbl.find name_counts name = 1 -> name
        | _ -> local_to_string_with_id local
      in
      (local.index, Some name))
    locals.locals

let fmt_env_set_locals (env : fmt_env) (locals : locals) : fmt_env =
  { env with locals = compute_local_names locals }

let asm_template (pieces : asm_template_piece list) : string =
  let template = Buffer.create 64 in
  List.iter
    (function
      | AsmTemplateText text ->
          String.iter
            (fun c ->
              if c = '{' || c = '}' then Buffer.add_char template c;
              Buffer.add_char template c)
            text
      | AsmTemplatePlaceholder (operand_id, modifier, _) ->
          Buffer.add_char template '{';
          Buffer.add_string template
            (string_of_int (AsmOperandId.to_int operand_id));
          Option.iter
            (fun modifier ->
              Buffer.add_char template ':';
              Buffer.add_string template (uchar_to_utf8 modifier))
            modifier;
          Buffer.add_char template '}')
    pieces;
  Printf.sprintf "%S" (Buffer.contents template)

(** The context of the pretty-printer. *)
type fmt_ctx = fmt_env

(** Where the printers write. *)
type output = Format.formatter

type translated_crate = crate

(* The primitives of the pretty-printer. *)
let fmt_ctx_list (pretty : 'a -> fmt_ctx -> Format.formatter -> unit)
    (c : fmt_ctx) (fmt : Format.formatter) (sep : string) (xs : 'a list) : unit
    =
  pp_sep_list sep (fun fmt x -> pretty x c fmt) fmt xs

let fmt_ctx_join_with (c : fmt_ctx) (fmt : Format.formatter) (xs : 'a list)
    (sep : string) (f : fmt_ctx -> Format.formatter -> 'a -> unit) : unit =
  pp_sep_list sep (fun fmt x -> f c fmt x) fmt xs

(** The lines of a string, without the final newline. *)
let str_lines (s : string) : string list =
  match List.rev (String.split_on_char '\n' s) with
  | "" :: lines -> List.rev lines
  | lines -> List.rev lines

let fmt_ctx_quoted (c : fmt_ctx) (fmt : Format.formatter)
    (print : fmt_ctx -> Format.formatter -> unit) : unit =
  Format.fprintf fmt "%S" (pp_to_string (print c))

let str_pretty (s : string) (_ : fmt_ctx) fmt : unit = pp_string fmt s
let string_pretty (s : string) (_ : fmt_ctx) fmt : unit = pp_string fmt s
let ustr_pretty : string -> fmt_ctx -> Format.formatter -> unit = str_pretty

let char_pretty (c : Uchar.t) (_ : fmt_ctx) fmt : unit =
  pp_string fmt (uchar_to_utf8 c)

(** The characters of a UTF-8 string. *)
let str_chars (s : string) : Uchar.t list =
  let rec go i =
    if i >= String.length s then []
    else
      let d = String.get_utf_8_uchar s i in
      Uchar.utf_decode_uchar d :: go (i + Uchar.utf_decode_length d)
  in
  go 0

let ref_pretty (pretty : 'a -> fmt_ctx -> Format.formatter -> unit) (x : 'a)
    (c : fmt_ctx) fmt : unit =
  pretty x c fmt

let bool_pretty (b : bool) (_ : fmt_ctx) fmt : unit =
  pp_string fmt (Bool.to_string b)

let u8_pretty (n : int) (_ : fmt_ctx) fmt : unit = Format.pp_print_int fmt n
let u16_pretty (n : int) (_ : fmt_ctx) fmt : unit = Format.pp_print_int fmt n
let u64_pretty (n : int) (_ : fmt_ctx) fmt : unit = Format.pp_print_int fmt n
let usize_pretty (n : int) (_ : fmt_ctx) fmt : unit = Format.pp_print_int fmt n
let i128_pretty (n : big_int) (_ : fmt_ctx) fmt : unit = pp_big_int fmt n
let u128_pretty (n : big_int) (_ : fmt_ctx) fmt : unit = pp_big_int fmt n
let fmt_ctx_get_crate (c : fmt_ctx) : crate option = c.crate

let fmt_ctx_local_name (c : fmt_ctx) (id : local_id) : string option =
  Option.join (List.assoc_opt id c.locals)

let fmt_ctx_bound_param (c : fmt_ctx) (var : 'id de_bruijn_var)
    (find : generic_params -> 'id -> 'p option) : ('p * 'id * int) option =
  let depth = List.length c.generics - 1 in
  let dbid, varid =
    match var with
    | Bound (dbid, varid) -> (dbid, varid)
    | Free varid -> (depth, varid)
  in
  if dbid < 0 || dbid > depth then None
  else
    Option.map
      (fun param -> (param, varid, depth - dbid))
      (find (List.nth c.generics dbid) varid)

let fmt_ctx_no_generics (c : fmt_ctx) : fmt_ctx = { c with generics = [] }

let fmt_ctx_set_generics (c : fmt_ctx) (generics : generic_params) : fmt_ctx =
  fmt_env_replace_generics_and_preds c generics

let fmt_ctx_push_params (c : fmt_ctx) (generics : generic_params) : fmt_ctx =
  fmt_env_push_generics_and_preds c generics

let fmt_ctx_push_anonymized_params (c : fmt_ctx) (params : generic_params) :
    fmt_ctx =
  fmt_env_push_generics_and_preds c
    {
      TypesUtils.empty_generic_params with
      regions =
        List.map
          (fun (r : region_param) -> { r with name = Some "_" })
          params.regions;
      types =
        List.map (fun (t : type_param) -> { t with name = "_" }) params.types;
      const_generics =
        List.map
          (fun (c : const_generic_param) -> { c with name = "_" })
          params.const_generics;
      trait_clauses = params.trait_clauses;
    }

let fmt_ctx_push_bound_regions (c : fmt_ctx) (regions : region_param list) :
    fmt_ctx =
  fmt_env_push_regions c regions

let fmt_ctx_binder_depth (c : fmt_ctx) : int = List.length c.generics
let hex_byte (b : int) : string = Printf.sprintf "0x%02x" b
let escape_char : Uchar.t -> string = escape_char_debug
let escape_str : string -> string = escape_string
let ty_kind (ty : ty) : ty_kind = ty
let ty_kind_into_ty (kind : ty_kind) : ty = kind
let size_expr_kind (e : size_expr) : size_expr_kind = e

let inhabited_predicate_kind (p : inhabited_predicate) :
    inhabited_predicate_kind =
  p

let constant_expr_kind (c : constant_expr) : constant_expr_kind = c.kind
let constant_expr_ty (c : constant_expr) : ty = c.ty

let ty_as_tuple_fields (ty : ty) (krate : crate) : ty list =
  match ty with
  | TAdt tref -> (Substitute.type_decl_ref_generics krate.type_decls tref).types
  | _ -> assert false

let integer_value_to_bits (v : integer_value) : big_int = Scalars.get_val v

let declaration_group_get_ids : declaration_group -> item_id list =
  GAstUtils.declaration_group_to_list

let fmt_ctx_newline (c : fmt_ctx) fmt : unit =
  pp_string fmt "\n";
  pp_string fmt c.line_prefix;
  pp_string fmt
    (String.concat "" (List.init c.indent_level (fun _ -> tab_incr)))

let fmt_ctx_increase_indent (c : fmt_ctx) : fmt_ctx =
  { c with indent_level = c.indent_level + 1 }

let fmt_ctx_set_line_prefix (c : fmt_ctx) (line_prefix : string) : fmt_ctx =
  { c with line_prefix }

(* The OCaml printer doesn't hide statements, nor print safety comments. *)
let fmt_ctx_hide_storage_statements (_ : fmt_ctx) : bool = false
let fmt_ctx_include_safety (_ : fmt_ctx) : bool = false
let safety_comment (_ : fmt_ctx) _ (_ : 'a) : unit = ()

let fmt_ctx_set_locals (c : fmt_ctx) (locals : locals) : fmt_ctx =
  fmt_env_set_locals c locals

(* The crate keeps its short names in a hash table. *)
let index_map_get (names : name AnyDeclIdHashMap.t) (id : item_id) : name option
    =
  AnyDeclIdHashMap.find_opt id names

(* The OCaml printer doesn't print layouts, so it doesn't keep track of the current type. *)
let fmt_ctx_include_layouts (_ : fmt_ctx) : bool = false
let fmt_ctx_set_current_type (c : fmt_ctx) (_ : type_decl_id) : fmt_ctx = c

let fmt_ctx_current_variant_name (_ : fmt_ctx) fmt (id : variant_id) : unit =
  pp_string fmt (VariantId.to_string id)

let fmt_ctx_current_field_name (_ : fmt_ctx) fmt (_ : variant_id)
    (id : field_id) : unit =
  pp_string fmt (FieldId.to_string id)

let rustc_lang_item_pretty (id : rustc_lang_item) (_ : fmt_ctx) fmt : unit =
  let id = show_rustc_lang_item id in
  (* The derived printer includes the generated OCaml module and variant prefix. *)
  let prefix = "Generated_Types.RustcLangItem" in
  assert (String.starts_with ~prefix id);
  pp_string fmt
    (String.sub id (String.length prefix)
       (String.length id - String.length prefix))

let trait_decl_ref_split_self (tref : trait_decl_ref) :
    ty option * trait_decl_ref =
  match tref.generics.types with
  | self_ty :: types ->
      (Some self_ty, { tref with generics = { tref.generics with types } })
  | [] -> (None, tref)

(** The primitives on the collections indexed by the ids of [I]. *)
module IdxPrims (I : sig
  type id

  val nth : 'a list -> id -> 'a
  val nth_opt : 'a list -> id -> 'a option
  val mapi : (id -> 'a -> 'b) -> 'a list -> 'b list

  module Map : sig
    type 'a t

    val bindings : 'a t -> (id * 'a) list
    val find_opt : id -> 'a t -> 'a option
    val is_empty : 'a t -> bool
  end
end) =
struct
  let index_slice_slice_iter_enumerated (xs : 'a list) : (I.id * 'a) list =
    I.mapi (fun i x -> (i, x)) xs

  let indexed_map_iter_enumerated (xs : 'a I.Map.t) : (I.id * 'a) list =
    I.Map.bindings xs

  let indexed_map_iter_indexed (xs : 'a I.Map.t) : (I.id * 'a) list =
    I.Map.bindings xs

  let indexed_map_is_empty (xs : 'a I.Map.t) : bool = I.Map.is_empty xs
  let index_vec_index (xs : 'a list) (i : I.id) : 'a = I.nth xs i

  let indexed_map_iter (xs : 'a I.Map.t) : 'a list =
    List.map snd (I.Map.bindings xs)

  let index_vec_get (xs : 'a list) (i : I.id) : 'a option = I.nth_opt xs i

  let indexed_map_get (xs : 'a I.Map.t) (i : I.id) : 'a option =
    I.Map.find_opt i xs
end
