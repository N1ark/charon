(** WARNING: this file is partially auto-generated. Do not edit `PrintFmt.ml` by
    hand. Edit `generate_ml/templates/PrintFmt.ml` instead, or improve the code
    generation tool so avoid the need for hand-writing things.

    `generate_ml/templates/PrintFmt.ml` contains the manual definitions and some
    `(* __REPLACEn__ *)` comments. These comments are replaced by auto-generated
    definitions by running `make generate-asts` in the crate root. The
    code-generation code is in `charon/src/bin/generate-asts`. *)

open Values
open Types
open Expressions
open GAst
include PrintUtils

let rec assoc_const_id_pretty :
    assoc_const_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (assoc_const_id_index self) c fmt

and pp_assoc_const_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_const_id) : unit =
  assoc_const_id_pretty x env fmt

and assoc_type_id_pretty : assoc_type_id -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt -> usize_pretty (assoc_type_id_index self) c fmt

and pp_assoc_type_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_type_id) : unit =
  assoc_type_id_pretty x env fmt

and disambiguator_pretty : disambiguator -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt -> usize_pretty (disambiguator_index self) c fmt

and pp_disambiguator (env : fmt_ctx) (fmt : Format.formatter)
    (x : disambiguator) : unit =
  disambiguator_pretty x env fmt

and field_id_pretty : field_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (field_id_index self) c fmt

and pp_field_id (env : fmt_ctx) (fmt : Format.formatter) (x : field_id) : unit =
  field_id_pretty x env fmt

and region_id_pretty : region_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (region_id_index self) c fmt

and pp_region_id (env : fmt_ctx) (fmt : Format.formatter) (x : region_id) : unit
    =
  region_id_pretty x env fmt

and trait_clause_id_pretty :
    trait_clause_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (trait_clause_id_index self) c fmt

and pp_trait_clause_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_clause_id) : unit =
  trait_clause_id_pretty x env fmt

and trait_method_id_pretty :
    trait_method_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (trait_method_id_index self) c fmt

and pp_trait_method_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_method_id) : unit =
  trait_method_id_pretty x env fmt

and variant_id_pretty : variant_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (variant_id_index self) c fmt

and pp_variant_id (env : fmt_ctx) (fmt : Format.formatter) (x : variant_id) :
    unit =
  variant_id_pretty x env fmt

and rustc_extern_abi_pretty :
    rustc_extern_abi -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> str_pretty (rustc_extern_abi_rust_name self) c fmt

and pp_rustc_extern_abi (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_extern_abi) : unit =
  rustc_extern_abi_pretty x env fmt

and item_id_pretty : item_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = get_crate c in
  match x with
  | None -> (
      match self with
      | IdType x_1 ->
          str_pretty "@Adt" c fmt;
          usize_pretty (type_decl_id_index x_1) c fmt
      | IdTraitDecl x_2 ->
          str_pretty "@TraitDecl" c fmt;
          usize_pretty (trait_decl_id_index x_2) c fmt
      | IdTraitImpl x_3 ->
          str_pretty "@TraitImpl" c fmt;
          usize_pretty (trait_impl_id_index x_3) c fmt
      | IdFun x_4 ->
          str_pretty "@Fun" c fmt;
          usize_pretty (fun_decl_id_index x_4) c fmt
      | IdGlobal x_5 ->
          str_pretty "@Global" c fmt;
          usize_pretty (global_decl_id_index x_5) c fmt)
  | Some translated -> name_pretty (item_short_name translated self) c fmt

and pp_item_id (env : fmt_ctx) (fmt : Format.formatter) (x : item_id) : unit =
  item_id_pretty x env fmt

and overflow_mode_pretty : overflow_mode -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  match self with
  | OPanic -> str_pretty "panic" c fmt
  | OUB -> str_pretty "ub" c fmt
  | OWrap -> str_pretty "wrap" c fmt

and pp_overflow_mode (env : fmt_ctx) (fmt : Format.formatter)
    (x : overflow_mode) : unit =
  overflow_mode_pretty x env fmt

and binop_pretty : binop -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | BitXor -> str_pretty "^" c fmt
  | BitAnd -> str_pretty "&" c fmt
  | BitOr -> str_pretty "|" c fmt
  | Eq -> str_pretty "==" c fmt
  | Lt -> str_pretty "<" c fmt
  | Le -> str_pretty "<=" c fmt
  | Ne -> str_pretty "!=" c fmt
  | Ge -> str_pretty ">=" c fmt
  | Gt -> str_pretty ">" c fmt
  | Add mode ->
      overflow_mode_pretty mode c fmt;
      str_pretty ".+" c fmt
  | Sub mode_1 ->
      overflow_mode_pretty mode_1 c fmt;
      str_pretty ".-" c fmt
  | Mul mode_2 ->
      overflow_mode_pretty mode_2 c fmt;
      str_pretty ".*" c fmt
  | Div mode_3 ->
      overflow_mode_pretty mode_3 c fmt;
      str_pretty "./" c fmt
  | Rem mode_4 ->
      overflow_mode_pretty mode_4 c fmt;
      str_pretty ".%" c fmt
  | Shl mode_5 ->
      overflow_mode_pretty mode_5 c fmt;
      str_pretty ".<<" c fmt
  | Shr mode_6 ->
      overflow_mode_pretty mode_6 c fmt;
      str_pretty ".>>" c fmt
  | Cmp -> str_pretty "cmp" c fmt

and pp_binop (env : fmt_ctx) (fmt : Format.formatter) (x : binop) : unit =
  binop_pretty x env fmt

and unsizing_metadata_pretty :
    unsizing_metadata -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let k = fun tref_2 -> trait_ref_pretty tref_2 c fmt in
  match self with
  | MetaLength len -> constant_expr_pretty len c fmt
  | MetaVTable (_, vtable) -> constant_expr_pretty vtable c fmt
  | MetaVTableUpcast fields ->
      str_pretty " at [" c fmt;
      (list field_id_pretty) c fmt ", " fields;
      str_pretty "]" c fmt
  | MetaUnsizeClause tref -> k tref
  | MetaCoerceUnsizedClause tref_1 -> k tref_1

and pp_unsizing_metadata (env : fmt_ctx) (fmt : Format.formatter)
    (x : unsizing_metadata) : unit =
  unsizing_metadata_pretty x env fmt

and cast_kind_pretty : cast_kind -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | CastScalar x ->
      str_pretty "cast<" c fmt;
      scalar_type_pretty x c fmt;
      str_pretty ">" c fmt
  | CastRawPtr tgt ->
      str_pretty "cast<" c fmt;
      ty_pretty tgt c fmt;
      str_pretty ">" c fmt
  | CastPtrExposeProvenance tgt_1 ->
      str_pretty "cast_expose<" c fmt;
      integer_type_pretty tgt_1 c fmt;
      str_pretty ">" c fmt
  | CastPtrWithExposedProvenance tgt_2 ->
      str_pretty "cast_with_exposed<" c fmt;
      ty_pretty tgt_2 c fmt;
      str_pretty ">" c fmt
  | CastFnDefToFnPtr -> str_pretty "fn_def_to_fn_ptr" c fmt
  | CastFnPtrToUnsafe -> str_pretty "fn_ptr_to_unsafe" c fmt
  | CastSubtype tgt_3 ->
      str_pretty "subtype<" c fmt;
      ty_pretty tgt_3 c fmt;
      str_pretty ">" c fmt
  | CastUnsize (tgt_4, meta, _) ->
      str_pretty "unsize_cast<" c fmt;
      ty_pretty tgt_4 c fmt;
      str_pretty ", " c fmt;
      unsizing_metadata_pretty meta c fmt;
      str_pretty ">" c fmt
  | CastTransmute tgt_5 ->
      str_pretty "transmute<" c fmt;
      ty_pretty tgt_5 c fmt;
      str_pretty ">" c fmt
  | CastBoxDerefTransmute tgt_6 ->
      str_pretty "box_deref_transmute<" c fmt;
      ty_pretty tgt_6 c fmt;
      str_pretty ">" c fmt
  | CastConcretize (tgt_7, _) ->
      str_pretty "concretize<" c fmt;
      ty_pretty tgt_7 c fmt;
      str_pretty ">" c fmt

and pp_cast_kind (env : fmt_ctx) (fmt : Format.formatter) (x : cast_kind) : unit
    =
  cast_kind_pretty x env fmt

and dyn_predicate_pretty : dyn_predicate -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  let params = self.binder.binder_params in
  let c_1 = push_params c fmt params in
  let types = params.types in
  let trait_clauses = params.trait_clauses in
  let outlives = params.outlives in
  let _ =
    if List.length types > 1 then (
      str_pretty "exists<" c_1 fmt;
      (list type_param_pretty) c_1 fmt ", "
        ((fun xs n -> List.filteri (fun i _ -> i >= n) xs) (Fun.id types) 1);
      str_pretty "> " c_1 fmt)
    else ()
  in
  join_with c_1 fmt trait_clauses " + " (fun c_2 fmt clause ->
      let cstrs =
        Fun.id
          ((fun xs f -> List.filter f xs) (Fun.id params.trait_type_constraints)
             (fun cstr ->
               trait_ref_dyn_clause_id cstr.binder_value.trait_ref
               = clause.clause_id))
      in
      let pred =
        match split_self clause.trait.binder_value with
        | x0, x1 -> x1
      in
      let has_generics =
        if generic_args_has_explicits pred.generics then true
        else
          let has_generics_1 = not (List.is_empty cstrs) in
          has_generics_1
      in
      let c_3 = push_bound_regions c_2 fmt clause.trait.binder_regions in
      region_binder_pretty_for clause.trait c_3 fmt;
      trait_decl_id_pretty pred.id c_3 fmt;
      let x_4 =
        if has_generics then (
          str_pretty "<" c_3 fmt;
          generic_args_pretty_explicits pred.generics c_3 fmt)
        else ()
      in
      let _ =
        if generic_args_has_explicits pred.generics then
          if List.is_empty cstrs then () else str_pretty ", " c_2 fmt
        else ()
      in
      join_with c_2 fmt cstrs ", " (fun c_4 fmt cstr_1 ->
          let c_5 = push_bound_regions c_4 fmt cstr_1.binder_regions in
          let cstr_2 = cstr_1.binder_value in
          trait_ref_dyn_clause_path cstr_2.trait_ref c_5 fmt;
          fmt_ctx_assoc_type_name c_5 fmt
            (trait_ref_trait_id cstr_2.trait_ref)
            cstr_2.type_id;
          str_pretty " = " c_5 fmt;
          ty_pretty cstr_2.ty c_5 fmt);
      let x_6 = if has_generics then str_pretty ">" c_2 fmt else () in
      x_6);
  let _ =
    if List.is_empty trait_clauses then ()
    else if
      (fun xs f -> List.exists f xs) (Fun.id outlives) (fun x_1 ->
          not
            (region_is_erased
               (match x_1.binder_value with
               | x0, x1 -> x1)))
    then str_pretty " + " c_1 fmt
    else ()
  in
  join_with c_1 fmt
    ((fun xs f -> List.filter f xs) (Fun.id outlives) (fun x_8 ->
         not
           (region_is_erased
              (match x_8.binder_value with
              | x0, x1 -> x1))))
    " + "
    (fun c_6 fmt x_10 ->
      region_binder_pretty_as_for_with x_10 c_6 fmt (fun c_7 fmt outlives_1 ->
          region_pretty
            (match outlives_1 with
            | x0, x1 -> x1)
            c_7 fmt))

and pp_dyn_predicate (env : fmt_ctx) (fmt : Format.formatter)
    (x : dyn_predicate) : unit =
  dyn_predicate_pretty x env fmt

and float_type_pretty : float_type -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x =
    match self with
    | F16 -> "f16"
    | F32 -> "f32"
    | F64 -> "f64"
    | F128 -> "f128"
  in
  str_pretty x c fmt

and pp_float_type (env : fmt_ctx) (fmt : Format.formatter) (x : float_type) :
    unit =
  float_type_pretty x env fmt

and float_value_pretty : float_value -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  string_pretty self.float_value c fmt;
  float_type_pretty self.float_ty c fmt

and pp_float_value (env : fmt_ctx) (fmt : Format.formatter) (x : float_value) :
    unit =
  float_value_pretty x env fmt

and fn_ptr_pretty : fn_ptr -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = self.kind in
  let x_1 =
    match x with
    | Fun def_id -> fun_decl_id_pretty def_id c fmt
    | TraitMethod (trait_ref, method_id) ->
        trait_ref_pretty trait_ref c fmt;
        str_pretty "::" c fmt;
        fmt_ctx_method_name c fmt (trait_ref_trait_id trait_ref) method_id
  in
  generic_args_pretty self.generics c fmt

and pp_fn_ptr (env : fmt_ctx) (fmt : Format.formatter) (x : fn_ptr) : unit =
  fn_ptr_pretty x env fmt

and fun_decl_id_pretty : fun_decl_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> item_id_pretty (IdFun self) c fmt

and pp_fun_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl_id) :
    unit =
  fun_decl_id_pretty x env fmt

and fun_decl_ref_pretty : fun_decl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  fun_decl_id_pretty self.id c fmt;
  generic_args_pretty self.generics c fmt

and pp_fun_decl_ref (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl_ref)
    : unit =
  fun_decl_ref_pretty x env fmt

and region_binder_fun_sig_pretty :
    fun_sig region_binder -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let c_1 = push_bound_regions c fmt self.binder_regions in
  let x = self.binder_value in
  let abi = x.abi in
  let inputs = x.inputs in
  let output = x.output in
  let has_params =
    if List.is_empty self.binder_regions then not (List.is_empty self.outlives)
    else true
  in
  let _ = if x.is_unsafe then str_pretty "unsafe " c_1 fmt else () in
  let _ =
    if rustc_extern_abi_is_rust abi then ()
    else (
      str_pretty "extern \"" c_1 fmt;
      rustc_extern_abi_pretty abi c_1 fmt;
      str_pretty "\" " c_1 fmt)
  in
  str_pretty "fn" c_1 fmt;
  let _ =
    if has_params then (
      str_pretty "<" c_1 fmt;
      region_binder_pretty_params self c_1 fmt;
      str_pretty ">" c_1 fmt)
    else ()
  in
  str_pretty "(" c_1 fmt;
  (list ty_pretty) c_1 fmt ", " inputs;
  let _ =
    if x.is_variadic then
      let _ = if List.is_empty inputs then () else str_pretty ", " c_1 fmt in
      str_pretty "..." c_1 fmt
    else ()
  in
  str_pretty ")" c_1 fmt;
  let x_1 =
    if is_unit output then ()
    else (
      str_pretty " -> " c_1 fmt;
      ty_pretty output c_1 fmt)
  in
  x_1

and pp_region_binder_fun_sig (env : fmt_ctx) (fmt : Format.formatter)
    (x : fun_sig region_binder) : unit =
  region_binder_fun_sig_pretty x env fmt

and generic_args_pretty : generic_args -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let _ =
    if generic_args_has_explicits self then (
      str_pretty "<" c fmt;
      generic_args_pretty_explicits self c fmt;
      str_pretty ">" c fmt)
    else ()
  in
  if generic_args_has_implicits self then (
    str_pretty "[" c fmt;
    (list poly_trait_ref_pretty) c fmt ", " self.trait_refs;
    str_pretty "]" c fmt)
  else ()

and pp_generic_args (env : fmt_ctx) (fmt : Format.formatter) (x : generic_args)
    : unit =
  generic_args_pretty x env fmt

and region_args_pretty : region_args -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  if List.is_empty self.regions then ()
  else (
    str_pretty "<" c fmt;
    (list region_pretty) c fmt ", " self.regions;
    str_pretty ">" c fmt)

and pp_region_args (env : fmt_ctx) (fmt : Format.formatter) (x : region_args) :
    unit =
  region_args_pretty x env fmt

and global_decl_id_pretty :
    global_decl_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> item_id_pretty (IdGlobal self) c fmt

and pp_global_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_id) : unit =
  global_decl_id_pretty x env fmt

and global_decl_ref_pretty :
    global_decl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  global_decl_id_pretty self.id c fmt;
  generic_args_pretty self.generics c fmt

and pp_global_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_ref) : unit =
  global_decl_ref_pretty x env fmt

and impl_elem_pretty : impl_elem -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  str_pretty "{" c fmt;
  let x =
    match self with
    | ImplElemTy bound_ty ->
        ty_pretty bound_ty.binder_value
          (set_generics c fmt bound_ty.binder_params)
          fmt
    | ImplElemTrait (_, impl_trait, is_negative) ->
        let c_1 = set_generics c fmt impl_trait.binder_params in
        let x_1 = split_self impl_trait.binder_value in
        let self_ty =
          match x_1 with
          | x0, x1 -> x0
        in
        let impl_trait_1 =
          match x_1 with
          | x0, x1 -> x1
        in
        let negative = if is_negative then "!" else "" in
        let x_2 =
          match self_ty with
          | None ->
              str_pretty "impl " c_1 fmt;
              str_pretty negative c_1 fmt;
              trait_decl_ref_pretty impl_trait_1 c_1 fmt
          | Some self_ty_1 ->
              str_pretty "impl " c_1 fmt;
              str_pretty negative c_1 fmt;
              trait_decl_ref_pretty impl_trait_1 c_1 fmt;
              str_pretty " for " c_1 fmt;
              ty_pretty self_ty_1 c_1 fmt
        in
        x_2
  in
  str_pretty "}" c fmt

and pp_impl_elem (env : fmt_ctx) (fmt : Format.formatter) (x : impl_elem) : unit
    =
  impl_elem_pretty x env fmt

and int_ty_pretty : int_ty -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x =
    match self with
    | Isize -> "isize"
    | I8 -> "i8"
    | I16 -> "i16"
    | I32 -> "i32"
    | I64 -> "i64"
    | I128 -> "i128"
  in
  str_pretty x c fmt

and pp_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : int_ty) : unit =
  int_ty_pretty x env fmt

and u_int_ty_pretty : u_int_ty -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x =
    match self with
    | Usize -> "usize"
    | U8 -> "u8"
    | U16 -> "u16"
    | U32 -> "u32"
    | U64 -> "u64"
    | U128 -> "u128"
  in
  str_pretty x c fmt

and pp_u_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : u_int_ty) : unit =
  u_int_ty_pretty x env fmt

and integer_type_pretty : integer_type -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | Signed x -> int_ty_pretty x c fmt
  | Unsigned uint_ty -> u_int_ty_pretty uint_ty c fmt

and pp_integer_type (env : fmt_ctx) (fmt : Format.formatter) (x : integer_type)
    : unit =
  integer_type_pretty x env fmt

and scalar_type_pretty : scalar_type -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | TInteger x -> integer_type_pretty x c fmt
  | TFloat ty' -> float_type_pretty ty' c fmt
  | TBool -> str_pretty "bool" c fmt
  | TChar -> str_pretty "char" c fmt

and pp_scalar_type (env : fmt_ctx) (fmt : Format.formatter) (x : scalar_type) :
    unit =
  scalar_type_pretty x env fmt

and name_pretty : name -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> (list path_elem_pretty) (no_generics c fmt) fmt "::" self

and pp_name (env : fmt_ctx) (fmt : Format.formatter) (x : name) : unit =
  name_pretty x env fmt

and nullop_pretty : nullop -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x =
    match self with
    | UbChecks -> "ub_checks"
    | OverflowChecks -> "overflow_checks"
    | ContractChecks -> "contract_checks"
  in
  str_pretty x c fmt

and pp_nullop (env : fmt_ctx) (fmt : Format.formatter) (x : nullop) : unit =
  nullop_pretty x env fmt

and operand_pretty : operand -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | Copy (x, _) ->
      str_pretty "copy " c fmt;
      place_pretty x c fmt
  | Read p ->
      str_pretty "read " c fmt;
      place_pretty p c fmt
  | Move p_1 ->
      str_pretty "move " c fmt;
      place_pretty p_1 c fmt
  | Constant cst ->
      str_pretty "const " c fmt;
      constant_expr_pretty cst c fmt

and pp_operand (env : fmt_ctx) (fmt : Format.formatter) (x : operand) : unit =
  operand_pretty x env fmt

and outlives_pred_pretty : outlives_pred -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  let x =
    match self with
    | x0, x1 -> x0
  in
  let x_1 =
    match x with
    | RLub ty' -> ty_pretty ty' c fmt
    | _ -> region_pretty x c fmt
  in
  str_pretty ": " c fmt;
  region_pretty
    (match self with
    | x0, x1 -> x1)
    c fmt

and pp_outlives_pred (env : fmt_ctx) (fmt : Format.formatter)
    (x : outlives_pred) : unit =
  outlives_pred_pretty x env fmt

and path_elem_pretty : path_elem -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | PeIdent (x, x_1) ->
      str_pretty x c fmt;
      let x_4 =
        if disambiguator_is_zero x_1 then ()
        else (
          str_pretty "#" c fmt;
          disambiguator_pretty x_1 c fmt)
      in
      x_4
  | PeImpl impl_elem ->
      let x_5 =
        match impl_elem with
        | ImplElemTrait (impl_id, _, _) -> (
            let x_6 = trait_impl_short_name c impl_id in
            match x_6 with
            | Some short_name -> name_pretty short_name c fmt
            | _ -> impl_elem_pretty impl_elem c fmt)
        | _ -> impl_elem_pretty impl_elem c fmt
      in
      x_5
  | PeInstantiated binder ->
      let c_1 = push_anonymized_params c fmt binder.binder_params in
      str_pretty "<" c_1 fmt;
      generic_args_pretty_explicits binder.binder_value c_1 fmt;
      str_pretty ">" c_1 fmt
  | PeTarget target -> string_pretty target c fmt
  | PeBuiltin (x_2, x_3) -> (
      match x_2 with
      | PeTuple x_8 ->
          str_pretty "(" c fmt;
          (list str_pretty) c fmt ", "
            ((fun x n -> List.init n (fun _ -> x)) "_" x_8);
          let _ = if x_8 = 1 then str_pretty "," c fmt else () in
          str_pretty ")" c fmt
      | _ ->
          let _ =
            if builtin_path_elem_is_rust_name x_2 then ()
            else str_pretty "{" c fmt
          in
          str_pretty (builtin_path_elem_ident x_2) c fmt;
          let _ =
            if disambiguator_is_zero x_3 then ()
            else (
              str_pretty "#" c fmt;
              disambiguator_pretty x_3 c fmt)
          in
          let x_9 =
            if builtin_path_elem_is_rust_name x_2 then ()
            else str_pretty "}" c fmt
          in
          x_9)

and pp_path_elem (env : fmt_ctx) (fmt : Format.formatter) (x : path_elem) : unit
    =
  path_elem_pretty x env fmt

and place_pretty : place -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = self.kind in
  match x with
  | PlaceLocal x_1 -> local_id_pretty x_1 c fmt
  | PlaceProjection (proj, proj_1) ->
      let x_2 = (proj, proj_1) in
      let subplace =
        match x_2 with
        | x0, x1 -> x0
      in
      let projection =
        match x_2 with
        | x0, x1 -> x1
      in
      let x_3 =
        match projection with
        | Deref ->
            str_pretty "(*" c fmt;
            place_pretty subplace c fmt;
            str_pretty ")" c fmt
        | Field (variant_id, field_id) ->
            (field_projection place_pretty)
              c fmt subplace (place_ty subplace) variant_id field_id
        | PtrMetadata ->
            place_pretty subplace c fmt;
            str_pretty ".metadata" c fmt
        | ProjIndex (offset, from_end) ->
            if from_end then (
              place_pretty subplace c fmt;
              str_pretty "[-" c fmt;
              operand_pretty offset c fmt;
              str_pretty "]" c fmt)
            else (
              place_pretty subplace c fmt;
              str_pretty "[" c fmt;
              operand_pretty offset c fmt;
              str_pretty "]" c fmt)
        | Subslice (from, to_, from_end_1) ->
            if from_end_1 then (
              place_pretty subplace c fmt;
              str_pretty "[" c fmt;
              operand_pretty from c fmt;
              str_pretty "..-" c fmt;
              operand_pretty to_ c fmt;
              str_pretty "]" c fmt)
            else (
              place_pretty subplace c fmt;
              str_pretty "[" c fmt;
              operand_pretty from c fmt;
              str_pretty ".." c fmt;
              operand_pretty to_ c fmt;
              str_pretty "]" c fmt)
        | Offset (bytes, in_bounds, _, _) ->
            let method_ = if in_bounds then "offset" else "wrapping_offset" in
            place_pretty subplace c fmt;
            str_pretty "." c fmt;
            str_pretty method_ c fmt;
            str_pretty "!(" c fmt;
            operand_pretty bytes c fmt;
            str_pretty ")" c fmt
      in
      x_3
  | PlaceGlobal global_ref -> global_decl_ref_pretty global_ref c fmt

and pp_place (env : fmt_ctx) (fmt : Format.formatter) (x : place) : unit =
  place_pretty x env fmt

and global_place_pretty : global_place -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = self.global_place_kind in
  match x with
  | GlobalPlaceGlobal x_1 -> global_provenance_pretty x_1 c fmt
  | GlobalPlaceValue value -> constant_expr_pretty value c fmt
  | GlobalPlaceProjection (subplace, projection) ->
      let x_2 =
        match projection with
        | CProjField (variant_id, field_id) ->
            (field_projection global_place_pretty)
              c fmt subplace subplace.global_place_ty variant_id field_id
        | CProjIndex i ->
            global_place_pretty subplace c fmt;
            str_pretty "[" c fmt;
            integer_value_pretty i c fmt;
            str_pretty "]" c fmt
        | CProjSubslice (from, to_) ->
            global_place_pretty subplace c fmt;
            str_pretty "[" c fmt;
            integer_value_pretty from c fmt;
            str_pretty ".." c fmt;
            integer_value_pretty to_ c fmt;
            str_pretty "]" c fmt
        | CProjOffset (count, ty', in_bounds, _) ->
            let method_ = if in_bounds then "offset" else "wrapping_offset" in
            let x_3 =
              match ty' with
              | None ->
                  global_place_pretty subplace c fmt;
                  str_pretty "." c fmt;
                  str_pretty method_ c fmt;
                  str_pretty "!(" c fmt;
                  integer_value_pretty count c fmt;
                  str_pretty ")" c fmt
              | Some ty_1 ->
                  global_place_pretty subplace c fmt;
                  str_pretty "." c fmt;
                  str_pretty method_ c fmt;
                  str_pretty "!(" c fmt;
                  integer_value_pretty count c fmt;
                  str_pretty " * size_of::<" c fmt;
                  ty_pretty ty_1 c fmt;
                  str_pretty ">())" c fmt
            in
            x_3
      in
      x_2

and pp_global_place (env : fmt_ctx) (fmt : Format.formatter) (x : global_place)
    : unit =
  global_place_pretty x env fmt

and poly_trait_ref_pretty :
    poly_trait_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> (region_binder_pretty_as_for trait_ref_pretty) self c fmt

and pp_poly_trait_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : poly_trait_ref) : unit =
  poly_trait_ref_pretty x env fmt

and byte_pretty : byte -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | Uninit -> str_pretty "--" c fmt
  | Value x -> string_pretty (hex_byte x) c fmt
  | Provenance frag ->
      let offset = to_bits frag.offset in
      str_pretty "&" c fmt;
      global_provenance_pretty frag.provenance c fmt;
      let _ =
        if offset <> Z.of_string "0" then (
          str_pretty "+" c fmt;
          u128_pretty offset c fmt)
        else ()
      in
      str_pretty "[" c fmt;
      u8_pretty frag.index c fmt;
      str_pretty "]" c fmt

and pp_byte (env : fmt_ctx) (fmt : Format.formatter) (x : byte) : unit =
  byte_pretty x env fmt

and global_provenance_pretty :
    global_provenance -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | ProvGlobal x -> global_decl_ref_pretty x c fmt
  | ProvFunction (func, _) -> fn_ptr_pretty func c fmt
  | ProvTypeId ty' ->
      str_pretty "TypeId(" c fmt;
      ty_pretty ty' c fmt;
      str_pretty ")" c fmt

and pp_global_provenance (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_provenance) : unit =
  global_provenance_pretty x env fmt

and constant_expr_pretty : constant_expr -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  let x = constant_expr_kind self in
  match x with
  | CBool x_1 -> bool_pretty x_1 c fmt
  | CInteger v -> integer_value_pretty v c fmt
  | CChar v_1 ->
      str_pretty "'" c fmt;
      string_pretty (escape_char v_1) c fmt;
      str_pretty "'" c fmt
  | CFloat v_2 -> float_value_pretty v_2 c fmt
  | CAdt (variant_id, values) ->
      let ty_ref = option_unwrap (ty_as_adt (ty self)) in
      let x_2 =
        if type_decl_ref_is_tuple ty_ref then (
          str_pretty "(" c fmt;
          (list constant_expr_pretty) c fmt ", " values;
          let _ = if List.length values = 1 then str_pretty "," c fmt else () in
          str_pretty ")" c fmt)
        else
          let x_3 =
            match variant_id with
            | None -> type_decl_id_pretty ty_ref.id c fmt
            | Some variant_id_2 ->
                fmt_ctx_enum_variant c fmt ty_ref.id variant_id_2
          in
          str_pretty " { " c fmt;
          join_with c fmt
            ((let module I = IdxPrims (FieldId) in
             I.iter_enumerated)
               values)
            ", "
            (fun c_1 fmt x_5 ->
              fmt_ctx_field_name c_1 fmt ty_ref.id variant_id
                (match x_5 with
                | x0, x1 -> x0);
              str_pretty ": " c_1 fmt;
              constant_expr_pretty
                (match x_5 with
                | x0, x1 -> x1)
                c_1 fmt);
          str_pretty " }" c fmt
      in
      x_2
  | CArray values_1 ->
      str_pretty "[" c fmt;
      (list constant_expr_pretty) c fmt ", " values_1;
      str_pretty "]" c fmt
  | CRef (cv, meta) ->
      let x_6 =
        match meta with
        | None ->
            str_pretty "&" c fmt;
            global_place_pretty cv c fmt
        | Some meta_2 ->
            str_pretty "&" c fmt;
            global_place_pretty cv c fmt;
            str_pretty " with_metadata(" c fmt;
            unsizing_metadata_pretty meta_2 c fmt;
            str_pretty ")" c fmt
      in
      x_6
  | CPtr (rk, cv_1, meta_1) ->
      let rk_1 =
        match rk with
        | RMut -> "&raw mut"
        | RShared -> "&raw const"
      in
      let x_7 =
        match meta_1 with
        | None ->
            str_pretty rk_1 c fmt;
            str_pretty " " c fmt;
            global_place_pretty cv_1 c fmt
        | Some meta_3 ->
            str_pretty rk_1 c fmt;
            str_pretty " " c fmt;
            global_place_pretty cv_1 c fmt;
            str_pretty " with_metadata(" c fmt;
            unsizing_metadata_pretty meta_3 c fmt;
            str_pretty ")" c fmt
      in
      x_7
  | CStr v_3 ->
      str_pretty "\"" c fmt;
      string_pretty (escape_str v_3) c fmt;
      str_pretty "\"" c fmt
  | CByteStr v_4 ->
      str_pretty "[" c fmt;
      (list u8_pretty) c fmt ", " v_4;
      str_pretty "]" c fmt
  | CFnDef fp -> fn_ptr_pretty fp c fmt
  | CFnPtr fp_1 ->
      str_pretty "fnptr(" c fmt;
      fn_ptr_pretty fp_1 c fmt;
      str_pretty ")" c fmt
  | CCast (value, kind) ->
      cast_kind_pretty kind c fmt;
      str_pretty "(" c fmt;
      constant_expr_pretty value c fmt;
      str_pretty ")" c fmt
  | CPtrNoProvenance v_5 ->
      str_pretty "no-provenance " c fmt;
      u128_pretty v_5 c fmt
  | CExternSymbol name ->
      str_pretty "&raw const <extern:" c fmt;
      string_pretty name c fmt;
      str_pretty ">" c fmt
  | CTypeId ty' ->
      str_pretty "TypeId(" c fmt;
      ty_pretty ty' c fmt;
      str_pretty ")" c fmt
  | CRawMemory bytes ->
      str_pretty "RawMemory(" c fmt;
      (list byte_pretty) c fmt ", " bytes;
      str_pretty ")" c fmt
  | CVar id -> const_generic_db_var_pretty id c fmt
  | CGlobal global_ref -> global_decl_ref_pretty global_ref c fmt
  | CCall (fp_2, args) ->
      fn_ptr_pretty fp_2 c fmt;
      str_pretty "(" c fmt;
      (list constant_expr_pretty) c fmt ", " args;
      str_pretty ")" c fmt
  | CTraitConst (trait_ref, const_id) ->
      trait_ref_pretty trait_ref c fmt;
      str_pretty "::" c fmt;
      fmt_ctx_assoc_const_name c fmt (trait_ref_trait_id trait_ref) const_id
  | CVTableRef trait_ref_1 ->
      str_pretty "&vtable_of(" c fmt;
      poly_trait_ref_pretty trait_ref_1 c fmt;
      str_pretty ")" c fmt
  | CDiscriminant (type_ref, variant_id_1) ->
      str_pretty "discriminant_of(" c fmt;
      fmt_ctx_enum_variant c fmt type_ref.id variant_id_1;
      str_pretty ")" c fmt
  | CRepeat (value_1, count, _) ->
      str_pretty "[" c fmt;
      constant_expr_pretty value_1 c fmt;
      str_pretty "; " c fmt;
      constant_expr_pretty count c fmt;
      str_pretty "]" c fmt
  | CSizeOf ty_1 ->
      str_pretty "size_of::<" c fmt;
      ty_pretty ty_1 c fmt;
      str_pretty ">()" c fmt
  | CAlignOf ty_2 ->
      str_pretty "align_of::<" c fmt;
      ty_pretty ty_2 c fmt;
      str_pretty ">()" c fmt
  | COffsetOf (ty_3, variant, field) ->
      str_pretty "offset_of(" c fmt;
      type_decl_ref_pretty ty_3 c fmt;
      str_pretty "." c fmt;
      let _ =
        match variant with
        | Some variant_1 ->
            fmt_ctx_enum_variant_name c fmt ty_3.id variant_1;
            str_pretty "." c fmt
        | _ -> ()
      in
      fmt_ctx_field_name c fmt ty_3.id variant field;
      str_pretty ")" c fmt
  | COpaque cause ->
      str_pretty "Opaque(" c fmt;
      string_pretty cause c fmt;
      str_pretty ")" c fmt

and pp_constant_expr (env : fmt_ctx) (fmt : Format.formatter)
    (x : constant_expr) : unit =
  constant_expr_pretty x env fmt

and region_pretty : region -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | RVar x -> region_db_var_pretty x c fmt
  | RLub ty' ->
      str_pretty "'lub<" c fmt;
      ty_pretty ty' c fmt;
      str_pretty ">" c fmt
  | RStatic -> str_pretty "'static" c fmt
  | RBody id ->
      str_pretty "'" c fmt;
      region_id_pretty id c fmt
  | RErased -> str_pretty "'_" c fmt

and pp_region (env : fmt_ctx) (fmt : Format.formatter) (x : region) : unit =
  region_pretty x env fmt

and region_param_pretty : region_param -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let depth = binder_depth c in
  let _ =
    if lifetime_mutability_is_mutable self.mutability then
      str_pretty "mut " c fmt
    else ()
  in
  let x = self.name in
  let x_1 =
    match x with
    | None ->
        str_pretty "'_" c fmt;
        region_id_pretty self.index c fmt;
        let x_2 =
          if depth >= 2 then (
            str_pretty "_" c fmt;
            usize_pretty (depth - 1) c fmt)
          else ()
        in
        x_2
    | Some name -> string_pretty name c fmt
  in
  ()

and pp_region_param (env : fmt_ctx) (fmt : Format.formatter) (x : region_param)
    : unit =
  region_param_pretty x env fmt

and rvalue_pretty : rvalue -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | Use (x, x_1) ->
      let _ =
        match x_1 with
        | NoRetag -> str_pretty "noretag " c fmt
        | _ -> ()
      in
      operand_pretty x c fmt
  | RvRef (place, borrow_kind, ptr_metadata) ->
      let borrow_kind_1 =
        match borrow_kind with
        | BShared -> "&"
        | BMut -> "&mut "
        | BTwoPhaseMut -> "&two-phase-mut "
        | BShallow -> "&shallow "
        | BUniqueImmutable -> "&uniq "
      in
      str_pretty borrow_kind_1 c fmt;
      place_pretty place c fmt;
      let x_4 =
        if is_unit (operand_ty ptr_metadata) then ()
        else (
          str_pretty " with_metadata(" c fmt;
          operand_pretty ptr_metadata c fmt;
          str_pretty ")" c fmt)
      in
      x_4
  | RawPtr (place_1, mutability, ptr_metadata_1) ->
      let ptr_kind =
        match mutability with
        | RMut -> "&raw mut "
        | RShared -> "&raw const "
      in
      str_pretty ptr_kind c fmt;
      place_pretty place_1 c fmt;
      let x_5 =
        if is_unit (operand_ty ptr_metadata_1) then ()
        else (
          str_pretty " with_metadata(" c fmt;
          operand_pretty ptr_metadata_1 c fmt;
          str_pretty ")" c fmt)
      in
      x_5
  | BinaryOp (binop, x_2, y) ->
      operand_pretty x_2 c fmt;
      str_pretty " " c fmt;
      binop_pretty binop c fmt;
      str_pretty " " c fmt;
      operand_pretty y c fmt
  | UnaryOp (unop, x_3) ->
      unop_pretty unop c fmt;
      str_pretty "(" c fmt;
      operand_pretty x_3 c fmt;
      str_pretty ")" c fmt
  | NullaryOp op -> nullop_pretty op c fmt
  | Discriminant p ->
      str_pretty "@discriminant(" c fmt;
      place_pretty p c fmt;
      str_pretty ")" c fmt
  | Aggregate (kind, ops) ->
      let x_10 =
        match kind with
        | AggregatedAdt (ty_ref, variant_id, field_id) ->
            let x_11 =
              if type_decl_ref_is_tuple ty_ref then (
                str_pretty "(" c fmt;
                (list operand_pretty) c fmt ", " ops;
                let _ =
                  if List.length ops = 1 then str_pretty "," c fmt else ()
                in
                str_pretty ")" c fmt)
              else
                let x_12 =
                  match variant_id with
                  | None -> type_decl_id_pretty ty_ref.id c fmt
                  | Some variant_id_1 ->
                      fmt_ctx_enum_variant c fmt ty_ref.id variant_id_1
                in
                str_pretty " { " c fmt;
                join_with c fmt
                  ((List.mapi (fun i x -> (i, x))) (Fun.id ops))
                  ", "
                  (fun c_1 fmt x_14 ->
                    fmt_ctx_field_name c_1 fmt ty_ref.id variant_id
                      (option_unwrap_or field_id
                         (field_id_new
                            (match x_14 with
                            | x0, x1 -> x0)));
                    str_pretty ": " c_1 fmt;
                    operand_pretty
                      (match x_14 with
                      | x0, x1 -> x1)
                      c_1 fmt);
                str_pretty " }" c fmt
            in
            x_11
        | AggregatedArray _ ->
            str_pretty "[" c fmt;
            (list operand_pretty) c fmt ", " ops;
            str_pretty "]" c fmt
        | AggregatedRawPtr (_, rmut) ->
            let mutability_1 =
              match rmut with
              | RMut -> "mut "
              | RShared -> "const"
            in
            str_pretty "*" c fmt;
            str_pretty mutability_1 c fmt;
            str_pretty " (" c fmt;
            (list operand_pretty) c fmt ", " ops;
            str_pretty ")" c fmt
      in
      x_10
  | Repeat (operand, count, _, _) ->
      str_pretty "[" c fmt;
      operand_pretty operand c fmt;
      str_pretty "; " c fmt;
      constant_expr_pretty count c fmt;
      str_pretty "]" c fmt

and pp_rvalue (env : fmt_ctx) (fmt : Format.formatter) (x : rvalue) : unit =
  rvalue_pretty x env fmt

and integer_value_pretty : integer_value -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  match self with
  | UnsignedInteger (x, x_1) ->
      u128_pretty x_1 c fmt;
      u_int_ty_pretty x c fmt
  | SignedInteger (ty', v) ->
      i128_pretty v c fmt;
      int_ty_pretty ty' c fmt

and pp_integer_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : integer_value) : unit =
  integer_value_pretty x env fmt

and trait_decl_id_pretty : trait_decl_id -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt -> item_id_pretty (IdTraitDecl self) c fmt

and pp_trait_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_id) : unit =
  trait_decl_id_pretty x env fmt

and trait_decl_ref_pretty :
    trait_decl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  trait_decl_id_pretty self.id c fmt;
  generic_args_pretty self.generics c fmt

and pp_trait_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_ref) : unit =
  trait_decl_ref_pretty x env fmt

and trait_impl_id_pretty : trait_impl_id -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt -> item_id_pretty (IdTraitImpl self) c fmt

and pp_trait_impl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_id) : unit =
  trait_impl_id_pretty x env fmt

and trait_impl_ref_pretty :
    trait_impl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  trait_impl_id_pretty self.id c fmt;
  generic_args_pretty self.generics c fmt

and pp_trait_impl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_ref) : unit =
  trait_impl_ref_pretty x env fmt

and trait_item_name_pretty :
    trait_item_name -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> str_pretty self c fmt

and pp_trait_item_name (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_item_name) : unit =
  trait_item_name_pretty x env fmt

and trait_ref_pretty : trait_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = self.kind in
  match x with
  | TraitImpl x_1 -> trait_impl_ref_pretty x_1 c fmt
  | Clause (id, args) ->
      clause_db_var_pretty id c fmt;
      region_args_pretty args c fmt
  | ParentClause (sub, clause_id, args_1) ->
      trait_ref_pretty sub c fmt;
      str_pretty "::" c fmt;
      trait_clause_id_format_as_implied clause_id c fmt;
      region_args_pretty args_1 c fmt
  | ItemClause (trait_ref, type_id, generics, clause_id_1, clause_args) ->
      trait_ref_pretty trait_ref c fmt;
      str_pretty "::" c fmt;
      fmt_ctx_assoc_type_name c fmt (trait_ref_trait_id trait_ref) type_id;
      generic_args_pretty generics c fmt;
      str_pretty "::" c fmt;
      trait_clause_id_format_as_implied clause_id_1 c fmt;
      region_args_pretty clause_args c fmt
  | Self -> str_pretty "Self" c fmt
  | BuiltinOrAuto (_, _, types, _) ->
      str_pretty "{built_in impl " c fmt;
      trait_decl_ref_format_as_impl self.trait_decl_ref c fmt;
      let _ =
        if
          (let module I = IdxPrims (AssocTypeId) in
          I.is_empty)
            types
        then ()
        else (
          str_pretty " where " c fmt;
          join_with c fmt
            ((let module I = IdxPrims (AssocTypeId) in
             I.iter_indexed)
               types)
            ", "
            (fun c_1 fmt x_3 ->
              fmt_ctx_assoc_type_name c_1 fmt self.trait_decl_ref.id
                (match x_3 with
                | x0, x1 -> x0);
              str_pretty "  = " c_1 fmt;
              ty_pretty
                (match x_3 with
                | x0, x1 -> x1)
                  .value c_1 fmt))
      in
      str_pretty "}" c fmt
  | Dyn -> trait_decl_ref_pretty self.trait_decl_ref c fmt
  | UnknownTrait msg ->
      str_pretty "UNKNOWN(" c fmt;
      string_pretty msg c fmt;
      str_pretty ")" c fmt

and pp_trait_ref (env : fmt_ctx) (fmt : Format.formatter) (x : trait_ref) : unit
    =
  trait_ref_pretty x env fmt

and ty_pretty : ty -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = ty_kind self in
  match x with
  | TScalar x_1 -> scalar_type_pretty x_1 c fmt
  | TArray (ty', len, _) ->
      str_pretty "[" c fmt;
      ty_pretty ty' c fmt;
      str_pretty "; " c fmt;
      constant_expr_pretty len c fmt;
      str_pretty "]" c fmt
  | TSlice (ty_1, _) ->
      str_pretty "[" c fmt;
      ty_pretty ty_1 c fmt;
      str_pretty "]" c fmt
  | TAdt tref ->
      let k =
       fun () ->
        if type_decl_ref_is_str tref then str_pretty "str" c fmt
        else type_decl_ref_pretty tref c fmt
      in
      if type_decl_ref_is_tuple tref then
        let x_4 = get_crate c in
        match x_4 with
        | Some krate ->
            let fields = as_tuple_fields self krate in
            str_pretty "(" c fmt;
            (list ty_pretty) c fmt ", " fields;
            let _ =
              if List.length fields = 1 then str_pretty "," c fmt else ()
            in
            str_pretty ")" c fmt
        | _ -> k ()
      else k ()
  | TRef (r, ty_2, kind) ->
      str_pretty "&" c fmt;
      region_pretty r c fmt;
      str_pretty " " c fmt;
      let _ =
        match kind with
        | RMut -> str_pretty "mut " c fmt
        | _ -> ()
      in
      ty_pretty ty_2 c fmt
  | TRawPtr (ty_3, kind_1) ->
      let kind_2 =
        match kind_1 with
        | RMut -> "mut"
        | RShared -> "const"
      in
      str_pretty "*" c fmt;
      str_pretty kind_2 c fmt;
      str_pretty " " c fmt;
      ty_pretty ty_3 c fmt
  | TFnDef binder -> (region_binder_pretty_as_for fn_ptr_pretty) binder c fmt
  | TFnPtr io -> region_binder_fun_sig_pretty io c fmt
  | TDynTrait pred ->
      str_pretty "(dyn " c fmt;
      dyn_predicate_pretty pred c fmt;
      str_pretty ")" c fmt
  | TPattern (ty_4, pat) ->
      ty_pretty ty_4 c fmt;
      str_pretty " is " c fmt;
      type_pattern_pretty pat c fmt
  | TNever -> str_pretty "!" c fmt
  | TVar id -> type_db_var_pretty id c fmt
  | TTraitType (trait_ref, type_id, generics) ->
      trait_ref_pretty trait_ref c fmt;
      str_pretty "::" c fmt;
      fmt_ctx_assoc_type_name c fmt (trait_ref_trait_id trait_ref) type_id;
      generic_args_pretty generics c fmt
  | TPtrMetadata ty_5 ->
      str_pretty "PtrMetadata<" c fmt;
      ty_pretty ty_5 c fmt;
      str_pretty ">" c fmt
  | TError msg ->
      str_pretty "type_error(\"" c fmt;
      string_pretty msg c fmt;
      str_pretty "\")" c fmt

and pp_ty (env : fmt_ctx) (fmt : Format.formatter) (x : ty) : unit =
  ty_pretty x env fmt

and type_pattern_pretty : type_pattern -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | Range (x, x_1) ->
      constant_expr_pretty x c fmt;
      str_pretty "..=" c fmt;
      constant_expr_pretty x_1 c fmt
  | OrPattern patterns ->
      str_pretty "(" c fmt;
      (list type_pattern_pretty) c fmt " | " patterns;
      str_pretty ")" c fmt
  | NotNull -> str_pretty "!null" c fmt

and pp_type_pattern (env : fmt_ctx) (fmt : Format.formatter) (x : type_pattern)
    : unit =
  type_pattern_pretty x env fmt

and type_decl_id_pretty : type_decl_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> item_id_pretty (IdType self) c fmt

and pp_type_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : type_decl_id)
    : unit =
  type_decl_id_pretty x env fmt

and type_decl_ref_pretty : type_decl_ref -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  type_decl_id_pretty self.id c fmt;
  generic_args_pretty self.generics c fmt

and pp_type_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : type_decl_ref) : unit =
  type_decl_ref_pretty x env fmt

and type_param_pretty : type_param -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> string_pretty self.name c fmt

and pp_type_param (env : fmt_ctx) (fmt : Format.formatter) (x : type_param) :
    unit =
  type_param_pretty x env fmt

and unop_pretty : unop -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | Not -> str_pretty "~" c fmt
  | Neg mode ->
      overflow_mode_pretty mode c fmt;
      str_pretty ".-" c fmt
  | Cast kind -> cast_kind_pretty kind c fmt
  | VTableLookup (vtable, field) ->
      str_pretty "vtable_lookup<" c fmt;
      let x = vtable_field_name c vtable field in
      let x_1 =
        match x with
        | None -> pretty_debug field c fmt
        | Some name -> string_pretty name c fmt
      in
      str_pretty ">" c fmt

and pp_unop (env : fmt_ctx) (fmt : Format.formatter) (x : unop) : unit =
  unop_pretty x env fmt

and rustc_extern_abi_rust_name : rustc_extern_abi -> string =
 fun self ->
  match self with
  | RustcExternAbiC unwind ->
      let x = if unwind then "C-unwind" else "C" in
      x
  | RustcExternAbiSystem unwind_1 ->
      let x_1 = if unwind_1 then "system-unwind" else "system" in
      x_1
  | RustcExternAbiRust -> "Rust"
  | RustcExternAbiRustCall -> "rust-call"
  | RustcExternAbiRustCold -> "rust-cold"
  | RustcExternAbiRustInvalid -> "rust-invalid"
  | RustcExternAbiRustPreserveNone -> "rust-preserve-none"
  | RustcExternAbiRustTail -> "tail"
  | RustcExternAbiLlvmIntrinsic -> "llvm-intrinsic"
  | RustcExternAbiCustom -> "custom"
  | RustcExternAbiEfiApi -> "efiapi"
  | RustcExternAbiSwift -> "Swift"
  | RustcExternAbiAapcs unwind_2 ->
      let x_2 = if unwind_2 then "aapcs-unwind" else "aapcs" in
      x_2
  | RustcExternAbiCmseNonSecureCall -> "cmse-nonsecure-call"
  | RustcExternAbiCmseNonSecureEntry -> "cmse-nonsecure-entry"
  | RustcExternAbiGpuKernel -> "gpu-kernel"
  | RustcExternAbiPtxKernel -> "ptx-kernel"
  | RustcExternAbiAvrInterrupt -> "avr-interrupt"
  | RustcExternAbiAvrNonBlockingInterrupt -> "avr-non-blocking-interrupt"
  | RustcExternAbiMsp430Interrupt -> "msp430-interrupt"
  | RustcExternAbiRiscvInterruptM -> "riscv-interrupt-m"
  | RustcExternAbiRiscvInterruptS -> "riscv-interrupt-s"
  | RustcExternAbiX86Interrupt -> "x86-interrupt"
  | RustcExternAbiCdecl unwind_3 ->
      let x_3 = if unwind_3 then "cdecl-unwind" else "cdecl" in
      x_3
  | RustcExternAbiStdcall unwind_4 ->
      let x_4 = if unwind_4 then "stdcall-unwind" else "stdcall" in
      x_4
  | RustcExternAbiFastcall unwind_5 ->
      let x_5 = if unwind_5 then "fastcall-unwind" else "fastcall" in
      x_5
  | RustcExternAbiThiscall unwind_6 ->
      let x_6 = if unwind_6 then "thiscall-unwind" else "thiscall" in
      x_6
  | RustcExternAbiVectorcall unwind_7 ->
      let x_7 = if unwind_7 then "vectorcall-unwind" else "vectorcall" in
      x_7
  | RustcExternAbiSysV64 unwind_8 ->
      let x_8 = if unwind_8 then "sysv64-unwind" else "sysv64" in
      x_8
  | RustcExternAbiWin64 unwind_9 ->
      let x_9 = if unwind_9 then "win64-unwind" else "win64" in
      x_9

and trait_ref_trait_id : trait_ref -> trait_decl_id =
 fun self -> self.trait_decl_ref.id

and fmt_ctx_method_name :
    fmt_ctx -> Format.formatter -> trait_decl_id -> trait_method_id -> unit =
 fun self fmt trait_id method_id ->
  let x = get_crate self in
  let k =
   fun () ->
    str_pretty "@TraitMethod" self fmt;
    trait_method_id_pretty method_id self fmt
  in
  match x with
  | Some tr -> (
      let x_1 =
        (let module I = IdxPrims (TraitDeclId) in
        I.index_map_get)
          tr.assoc_item_names trait_id
      in
      let k_1 = fun () -> k () in
      match x_1 with
      | Some names -> (
          let x_2 =
            (let module I = IdxPrims (TraitMethodId) in
            I.(
              let module I = IdxPrims (TraitMethodId) in
              I.index_vec_get))
              names.methods method_id
          in
          match x_2 with
          | Some name -> trait_item_name_pretty name self fmt
          | _ -> k_1 ())
      | _ -> k_1 ())
  | _ -> k ()

and rustc_extern_abi_is_rust : rustc_extern_abi -> bool =
 fun self ->
  match self with
  | RustcExternAbiRust -> true
  | _ -> false

and region_binder_pretty_params :
    'a0. 'a0 region_binder -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  (list region_param_pretty) c fmt ", " self.binder_regions;
  if List.is_empty self.outlives then ()
  else
    let _ =
      if List.is_empty self.binder_regions then () else str_pretty " " c fmt
    in
    str_pretty "where " c fmt;
    join_with c fmt self.outlives ", " (fun c_1 fmt pred ->
        (region_binder_pretty_as_for outlives_pred_pretty) pred c_1 fmt)

and generic_args_has_explicits : generic_args -> bool =
 fun self ->
  let k = fun () -> true in
  if List.is_empty self.regions then
    if List.is_empty self.types then not (List.is_empty self.const_generics)
    else k ()
  else k ()

and generic_args_pretty_explicits :
    generic_args -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let has_regions = not (List.is_empty self.regions) in
  let has_types = not (List.is_empty self.types) in
  (list region_pretty) c fmt ", " self.regions;
  let _ =
    if has_regions then if has_types then str_pretty ", " c fmt else () else ()
  in
  (list ty_pretty) c fmt ", " self.types;
  let _ =
    if has_regions then
      let x_2 = self.const_generics in
      let x_3 = List.is_empty x_2 in
      if x_3 then () else str_pretty ", " c fmt
    else if has_types then
      let x = self.const_generics in
      let x_1 = List.is_empty x in
      if x_1 then () else str_pretty ", " c fmt
    else ()
  in
  (list constant_expr_pretty) c fmt ", " self.const_generics

and generic_args_has_implicits : generic_args -> bool =
 fun self -> not (List.is_empty self.trait_refs)

and builtin_path_elem_is_rust_name : builtin_path_elem -> bool =
 fun self ->
  match self with
  | PeTuple _ -> true
  | PeStr -> true
  | PeDropGlue -> true
  | _ -> false

and builtin_path_elem_ident : builtin_path_elem -> string =
 fun self ->
  match self with
  | PeTuple x -> (
      match x with
      | 0 -> "unit"
      | _ -> "tuple")
  | PeStr -> "str"
  | PeClosure -> "closure"
  | PeUse -> "use"
  | PeAnonConst -> "const"
  | PePromotedConst -> "promoted_const"
  | PeClosureAsFn -> "as_fn"
  | PeDropGlue -> "drop_glue"
  | PeVTable -> "vtable"
  | PeVTableMethod -> "vtable_method"
  | PeVTableDropShim -> "vtable_drop_shim"
  | PeIntrinsicFallback -> "fallback"

and place_ty : place -> ty = fun self -> self.ty

and field_projection :
    'a0.
    ('a0 -> fmt_ctx -> Format.formatter -> unit) ->
    fmt_ctx ->
    Format.formatter ->
    'a0 ->
    ty ->
    variant_id option ->
    field_id ->
    unit =
 fun dict c fmt sub sub_ty variant_id field_id ->
  let x = ty_as_adt sub_ty in
  match x with
  | None ->
      dict sub c fmt;
      str_pretty "." c fmt;
      field_id_pretty field_id c fmt
  | Some tref ->
      let x_1 =
        match variant_id with
        | None ->
            dict sub c fmt;
            str_pretty "." c fmt
        | Some variant_id_1 ->
            str_pretty "(" c fmt;
            dict sub c fmt;
            str_pretty " as variant " c fmt;
            fmt_ctx_enum_variant c fmt tref.id variant_id_1;
            str_pretty ")." c fmt
      in
      fmt_ctx_field_name c fmt tref.id variant_id field_id

and region_binder_pretty_as_for :
    'a0.
    ('a0 -> fmt_ctx -> Format.formatter -> unit) ->
    'a0 region_binder ->
    fmt_ctx ->
    Format.formatter ->
    unit =
 fun dict self c fmt ->
  region_binder_pretty_as_for_with self c fmt (fun c_1 fmt x_1 ->
      dict x_1 c_1 fmt)

and ty_as_adt : ty -> type_decl_ref option =
 fun self -> ty_kind_as_adt (ty_kind self)

and fmt_ctx_enum_variant :
    fmt_ctx -> Format.formatter -> type_decl_id -> variant_id -> unit =
 fun self fmt type_id variant_id ->
  type_decl_id_pretty type_id self fmt;
  str_pretty "::" self fmt;
  fmt_ctx_enum_variant_name self fmt type_id variant_id

and option_unwrap : 'a0. 'a0 option -> 'a0 =
 fun self ->
  match self with
  | None -> failwith "unreachable"
  | Some val_ -> val_

and type_decl_ref_is_tuple : type_decl_ref -> bool =
 fun self ->
  let k = fun () -> false in
  match self.builtin with
  | Some x -> (
      match x with
      | TTuple -> true
      | _ -> k ())
  | _ -> k ()

and fmt_ctx_assoc_const_name :
    fmt_ctx -> Format.formatter -> trait_decl_id -> assoc_const_id -> unit =
 fun self fmt trait_id const_id ->
  let x = get_crate self in
  let k =
   fun () ->
    str_pretty "@AssocConst" self fmt;
    assoc_const_id_pretty const_id self fmt
  in
  match x with
  | Some tr -> (
      let x_1 =
        (let module I = IdxPrims (TraitDeclId) in
        I.index_map_get)
          tr.assoc_item_names trait_id
      in
      let k_1 = fun () -> k () in
      match x_1 with
      | Some names -> (
          let x_2 =
            (let module I = IdxPrims (AssocConstId) in
            I.(
              let module I = IdxPrims (AssocConstId) in
              I.index_vec_get))
              names.consts const_id
          in
          match x_2 with
          | Some name -> trait_item_name_pretty name self fmt
          | _ -> k_1 ())
      | _ -> k_1 ())
  | _ -> k ()

and fmt_ctx_enum_variant_name :
    fmt_ctx -> Format.formatter -> type_decl_id -> variant_id -> unit =
 fun self fmt type_id variant_id ->
  let x = get_crate self in
  let k =
   fun () ->
    str_pretty "@Variant" self fmt;
    variant_id_pretty variant_id self fmt
  in
  match x with
  | Some tr -> (
      let x_1 =
        (let module I = IdxPrims (TypeDeclId) in
        I.index_map_get)
          tr.type_decls type_id
      in
      match x_1 with
      | Some def ->
          let x_2 = def.kind in
          let x_5 =
            match x_2 with
            | Struct _ -> str_pretty "_" self fmt
            | Enum variants ->
                string_pretty
                  ((let module I = IdxPrims (VariantId) in
                   I.list_index)
                     variants variant_id)
                    .variant_name
                  self fmt
            | Union _ -> str_pretty "_" self fmt
            | _ ->
                str_pretty "@Variant" self fmt;
                variant_id_pretty variant_id self fmt
          in
          x_5
      | _ -> k ())
  | _ -> k ()

and fmt_ctx_field_name :
    fmt_ctx ->
    Format.formatter ->
    type_decl_id ->
    variant_id option ->
    field_id ->
    unit =
 fun self fmt type_id opt_variant_id field_id ->
  let x = get_crate self in
  let k = fun () -> field_id_pretty field_id self fmt in
  match x with
  | Some tr -> (
      let x_1 =
        (let module I = IdxPrims (TypeDeclId) in
        I.index_map_get)
          tr.type_decls type_id
      in
      match x_1 with
      | Some def ->
          let x_2 = def.kind in
          let x_3 =
            match x_2 with
            | Struct fields ->
                let x_4 =
                  (let module I = IdxPrims (FieldId) in
                  I.list_index)
                    fields field_id
                in
                let x_5 = x_4.field_name in
                string_pretty x_5 self fmt
            | Enum variants -> (
                match opt_variant_id with
                | Some variant_id ->
                    string_pretty
                      ((let module I = IdxPrims (FieldId) in
                       I.list_index)
                         ((let module I = IdxPrims (VariantId) in
                          I.list_index)
                            variants variant_id)
                           .fields
                         field_id)
                        .field_name
                      self fmt
                | _ -> field_id_pretty field_id self fmt)
            | Union fields_1 ->
                let x_7 =
                  (let module I = IdxPrims (FieldId) in
                  I.list_index)
                    fields_1 field_id
                in
                let x_8 = x_7.field_name in
                string_pretty x_8 self fmt
            | _ -> field_id_pretty field_id self fmt
          in
          x_3
      | _ -> k ())
  | _ -> k ()

and lifetime_mutability_is_mutable : lifetime_mutability -> bool =
 fun self ->
  match self with
  | LtMutable -> true
  | _ -> false

and operand_ty : operand -> ty =
 fun self ->
  let x_1 =
    match self with
    | Copy (place, _) ->
        let x_2 = place_ty place in
        x_2
    | Read place_1 ->
        let x_3 = place_ty place_1 in
        x_3
    | Move place_2 ->
        let x_4 = place_ty place_2 in
        x_4
    | Constant constant_expr -> ty constant_expr
  in
  x_1

and trait_clause_id_format_as_implied :
    trait_clause_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  str_pretty "ImpliedClause" c fmt;
  trait_clause_id_pretty self c fmt

and fmt_ctx_assoc_type_name :
    fmt_ctx -> Format.formatter -> trait_decl_id -> assoc_type_id -> unit =
 fun self fmt trait_id type_id ->
  let x = get_crate self in
  let k =
   fun () ->
    str_pretty "@AssocType" self fmt;
    assoc_type_id_pretty type_id self fmt
  in
  match x with
  | Some tr -> (
      let x_1 =
        (let module I = IdxPrims (TraitDeclId) in
        I.index_map_get)
          tr.assoc_item_names trait_id
      in
      let k_1 = fun () -> k () in
      match x_1 with
      | Some names -> (
          let x_2 =
            (let module I = IdxPrims (AssocTypeId) in
            I.(
              let module I = IdxPrims (AssocTypeId) in
              I.index_vec_get))
              names.types type_id
          in
          match x_2 with
          | Some name -> trait_item_name_pretty name self fmt
          | _ -> k_1 ())
      | _ -> k_1 ())
  | _ -> k ()

and trait_decl_ref_format_as_impl :
    trait_decl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = split_self self in
  let self_ty =
    match x with
    | x0, x1 -> x0
  in
  let pred =
    match x with
    | x0, x1 -> x1
  in
  let x_1 =
    match self_ty with
    | None -> trait_decl_ref_pretty pred c fmt
    | Some self_ty_1 ->
        trait_decl_ref_pretty pred c fmt;
        str_pretty " for " c fmt;
        ty_pretty self_ty_1 c fmt
  in
  x_1

and type_decl_ref_is_str : type_decl_ref -> bool =
 fun self ->
  let k = fun () -> false in
  match self.builtin with
  | Some x -> (
      match x with
      | TStr -> true
      | _ -> k ())
  | _ -> k ()

and vtable_field_name :
    fmt_ctx -> type_decl_ref -> v_table_field -> string option =
 fun c vtable field ->
  let x = get_crate c in
  let k = fun x_1 -> x_1 in
  match x with
  | Some val_ -> (
      let x_2 =
        (let module I = IdxPrims (TypeDeclId) in
        I.index_map_get)
          val_.type_decls vtable.id
      in
      let k_1 = fun x_3 -> k x_3 in
      match x_2 with
      | Some val_1 -> (
          let x_4 = val_1.kind in
          let k_2 = fun x_5 -> k_1 x_5 in
          match x_4 with
          | Struct fields -> (
              let x_6 = val_1.src in
              let k_3 = fun x_7 -> k_2 x_7 in
              match x_6 with
              | VTableType (_, field_map, _) -> (
                  let x_10 =
                    (fun xs f -> List.find_opt f xs)
                      ((let module I = IdxPrims (FieldId) in
                       I.iter_enumerated)
                         field_map)
                      (fun x_9 ->
                        (match x_9 with
                        | x0, x1 -> x1)
                        = field)
                  in
                  let k_4 = fun x_11 -> k_3 x_11 in
                  match x_10 with
                  | Some val_2 -> (
                      let x_12 =
                        (let module I = IdxPrims (FieldId) in
                        I.(
                          let module I = IdxPrims (FieldId) in
                          I.index_vec_get))
                          fields
                          (match val_2 with
                          | x0, x1 -> x0)
                      in
                      match x_12 with
                      | Some val_3 -> Some val_3.field_name
                      | None -> k_4 None)
                  | None -> k_4 None)
              | _ -> k_3 None)
          | _ -> k_2 None)
      | None -> k_1 None)
  | None -> k None

and region_binder_pretty_as_for_with :
    'a0.
    'a0 region_binder ->
    fmt_ctx ->
    Format.formatter ->
    (fmt_ctx -> Format.formatter -> 'a0 -> unit) ->
    unit =
 fun self c fmt pretty_inner ->
  let c_1 = push_bound_regions c fmt self.binder_regions in
  region_binder_pretty_for self c_1 fmt;
  pretty_inner c_1 fmt self.binder_value

and ty_kind_as_adt : ty_kind -> type_decl_ref option =
 fun self ->
  match self with
  | TAdt x -> Some x
  | _ -> None

and region_is_erased : region -> bool =
 fun self ->
  match self with
  | RErased -> true
  | _ -> false

and region_binder_pretty_for :
    'a0. 'a0 region_binder -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let has_params =
    if List.is_empty self.binder_regions then not (List.is_empty self.outlives)
    else true
  in
  if has_params then (
    str_pretty "for<" c fmt;
    region_binder_pretty_params self c fmt;
    str_pretty "> " c fmt)
  else ()

and option_unwrap_or : 'a0. 'a0 option -> 'a0 -> 'a0 =
 fun self default ->
  match self with
  | None -> default
  | Some x -> x

and trait_ref_dyn_clause_id : trait_ref -> trait_clause_id =
 fun self ->
  let x = self.kind in
  let k = fun () -> failwith "unreachable" in
  match x with
  | Clause (x_1, _) -> (
      match x_1 with
      | Bound (_, clause_id) -> clause_id
      | _ -> k ())
  | ParentClause (parent_trait_ref, _, _) ->
      trait_ref_dyn_clause_id parent_trait_ref
  | _ -> k ()

and trait_ref_dyn_clause_path : trait_ref -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  let x = self.kind in
  match x with
  | ParentClause (x_1, x_2, _) ->
      trait_clause_id_format_as_implied x_2 c fmt;
      str_pretty "::" c fmt;
      trait_ref_dyn_clause_path x_1 c fmt
  | _ -> ()

and assoc_const_id_index (id : assoc_const_id) : int = AssocConstId.to_int id
and assoc_type_id_index (id : assoc_type_id) : int = AssocTypeId.to_int id
and disambiguator_index (id : disambiguator) : int = Disambiguator.to_int id

and disambiguator_is_zero (id : disambiguator) : bool =
  Disambiguator.to_int id = 0

and field_id_index (id : field_id) : int = FieldId.to_int id
and field_id_new (i : int) : field_id = FieldId.of_int i
and fun_decl_id_index (id : fun_decl_id) : int = FunDeclId.to_int id
and global_decl_id_index (id : global_decl_id) : int = GlobalDeclId.to_int id
and region_id_index (id : region_id) : int = RegionId.to_int id
and trait_clause_id_index (id : trait_clause_id) : int = TraitClauseId.to_int id
and trait_decl_id_index (id : trait_decl_id) : int = TraitDeclId.to_int id
and trait_impl_id_index (id : trait_impl_id) : int = TraitImplId.to_int id
and trait_method_id_index (id : trait_method_id) : int = TraitMethodId.to_int id
and type_decl_id_index (id : type_decl_id) : int = TypeDeclId.to_int id
and variant_id_index (id : variant_id) : int = VariantId.to_int id
