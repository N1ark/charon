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
open Generated_UllbcAst
open Generated_LlbcAst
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

and trait_type_constraint_id_pretty :
    trait_type_constraint_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (trait_type_constraint_id_index self) c fmt

and pp_trait_type_constraint_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint_id) : unit =
  trait_type_constraint_id_pretty x env fmt

and ullbc_block_id_pretty :
    Generated_UllbcAst.block_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (ullbc_block_id_index self) c fmt

and pp_ullbc_block_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.block_id) : unit =
  ullbc_block_id_pretty x env fmt

and variant_id_pretty : variant_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> usize_pretty (variant_id_index self) c fmt

and pp_variant_id (env : fmt_ctx) (fmt : Format.formatter) (x : variant_id) :
    unit =
  variant_id_pretty x env fmt

and abort_kind_pretty : abort_kind -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x_1 =
    match self with
    | AbortPanic -> "panic"
    | AbortUndefinedBehavior -> "undefined_behavior"
    | AbortUnwindTerminate x -> (
        match x with
        | Abi -> "unwind_terminate(abi)"
        | InCleanup -> "unwind_terminate(in_cleanup)")
  in
  str_pretty x_1 c fmt

and pp_abort_kind (env : fmt_ctx) (fmt : Format.formatter) (x : abort_kind) :
    unit =
  abort_kind_pretty x env fmt

and rustc_extern_abi_pretty :
    rustc_extern_abi -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> str_pretty (rustc_extern_abi_rust_name self) c fmt

and pp_rustc_extern_abi (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_extern_abi) : unit =
  rustc_extern_abi_pretty x env fmt

and builtin_assert_kind_pretty :
    builtin_assert_kind -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x_7 =
    match self with
    | BoundsCheck _ -> "bounds_check"
    | Overflow _ -> "overflow"
    | OverflowNeg _ -> "overflow_neg"
    | DivisionByZero _ -> "division_by_zero"
    | RemainderByZero _ -> "remainder_by_zero"
    | MisalignedPointerDereference _ -> "misaligned_pointer_dereference"
    | NullPointerDereference -> "null_pointer_dereference"
    | NullReferenceCreated -> "null_reference_created"
    | InvalidEnumConstruction _ -> "invalid_enum_construction"
    | ResumedAfterReturn -> "resumed_after_return"
    | ResumedAfterPanic -> "resumed_after_panic"
    | ResumedAfterDrop -> "resumed_after_drop"
  in
  str_pretty x_7 c fmt

and pp_builtin_assert_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : builtin_assert_kind) : unit =
  builtin_assert_kind_pretty x env fmt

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

and maybe_assoc_item_id_pretty :
    maybe_assoc_item_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | ItemFree x -> item_id_pretty x c fmt
  | ItemAssoc (trait_id, item_id) ->
      item_id_pretty (IdTraitDecl trait_id) c fmt;
      str_pretty "::" c fmt;
      fmt_ctx_assoc_item_name c fmt trait_id item_id

and pp_maybe_assoc_item_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : maybe_assoc_item_id) : unit =
  maybe_assoc_item_id_pretty x env fmt

and assertion_pretty : assertion -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  str_pretty "assert(" c fmt;
  operand_pretty self.cond c fmt;
  str_pretty " == " c fmt;
  bool_pretty self.expected c fmt;
  str_pretty ")" c fmt;
  let x = self.check_kind in
  match x with
  | Some x_1 ->
      str_pretty " (" c fmt;
      builtin_assert_kind_pretty x_1 c fmt;
      str_pretty ")" c fmt
  | _ -> ()

and pp_assertion (env : fmt_ctx) (fmt : Format.formatter) (x : assertion) : unit
    =
  assertion_pretty x env fmt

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

and llbc_block_pretty :
    Generated_LlbcAst.block -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  (list llbc_statement_pretty)
    c fmt "" (self : Generated_LlbcAst.block).statements

and pp_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block) : unit =
  llbc_block_pretty x env fmt

and ullbc_block_pretty :
    Generated_UllbcAst.block -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  (list ullbc_statement_pretty)
    c fmt "" (self : Generated_UllbcAst.block).statements;
  terminator_pretty self.terminator c fmt;
  str_pretty ";" c fmt

and pp_ullbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.block) : unit =
  ullbc_block_pretty x env fmt

and body_pretty : body -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  newline c fmt;
  let x =
    match self with
    | UnstructuredBody body ->
        str_pretty "{" c fmt;
        gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty body
          (increase_indent c fmt) fmt;
        newline c fmt;
        str_pretty "}" c fmt
    | StructuredBody body_1 ->
        str_pretty "{" c fmt;
        gexpr_body_llbc_block_pretty body_1 (increase_indent c fmt) fmt;
        newline c fmt;
        str_pretty "}" c fmt
    | TargetDispatchBody targets ->
        str_pretty "= target_dispatch {" c fmt;
        join_with (increase_indent c fmt) fmt targets "" (fun c_1 fmt x_2 ->
            newline c_1 fmt;
            string_pretty
              (match x_2 with
              | x0, x1 -> x0)
              c_1 fmt;
            str_pretty " => " c_1 fmt;
            fun_decl_ref_pretty
              (match x_2 with
              | x0, x1 -> x1)
              c_1 fmt;
            str_pretty "," c_1 fmt);
        newline c fmt;
        str_pretty "}" c fmt
    | ExternBody (symbol, definition) ->
        str_pretty "= <extern:" c fmt;
        string_pretty symbol c fmt;
        str_pretty ">" c fmt;
        let x_3 =
          match definition with
          | StronglyLinked fun_ ->
              str_pretty " linked(strong) to " c fmt;
              fun_decl_ref_pretty fun_ c fmt
          | WeaklyLinked funs ->
              str_pretty " linked(weak) to " c fmt;
              (list fun_decl_ref_pretty) c fmt ", " funs
          | AllocatorShim fun_1 ->
              str_pretty " linked(alloc) to " c fmt;
              fun_decl_ref_pretty fun_1 c fmt
          | Unlinked -> ()
        in
        ()
    | IntrinsicBody (name, _, fallback, fallback_is_spec) ->
        str_pretty "= <intrinsic:" c fmt;
        string_pretty name c fmt;
        str_pretty ">" c fmt;
        let x_4 =
          match fallback with
          | Some fallback_1 ->
              str_pretty " with fallback" c fmt;
              let _ =
                if fallback_is_spec then str_pretty " (spec)" c fmt else ()
              in
              str_pretty " " c fmt;
              fun_decl_ref_pretty fallback_1 c fmt
          | _ -> ()
        in
        x_4
    | OpaqueBody -> str_pretty "= <opaque>" c fmt
    | MissingBody -> str_pretty "= <missing>" c fmt
    | ErrorBody error ->
        str_pretty "= error(\"" c fmt;
        string_pretty error.msg c fmt;
        str_pretty "\")" c fmt
  in
  ()

and pp_body (env : fmt_ctx) (fmt : Format.formatter) (x : body) : unit =
  body_pretty x env fmt

and call_pretty : call -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  fn_operand_pretty self.func c fmt;
  str_pretty "(" c fmt;
  (list operand_pretty) c fmt ", " (self : call).args;
  str_pretty ")" c fmt

and pp_call (env : fmt_ctx) (fmt : Format.formatter) (x : call) : unit =
  call_pretty x env fmt

and asm_operand_pretty : asm_operand -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | In (reg, value) ->
      str_pretty "in(" c fmt;
      asm_register_pretty reg c fmt;
      str_pretty ") " c fmt;
      operand_pretty value c fmt
  | Out (reg_1, late, place) ->
      let op = if late then "lateout" else "out" in
      str_pretty op c fmt;
      str_pretty "(" c fmt;
      asm_register_pretty reg_1 c fmt;
      str_pretty ") " c fmt;
      let x =
        match place with
        | None -> str_pretty "_" c fmt
        | Some place_1 -> place_pretty place_1 c fmt
      in
      ()
  | InOut (reg_2, late_1, in_value, out_place) ->
      let op_1 = if late_1 then "inlateout" else "inout" in
      str_pretty op_1 c fmt;
      str_pretty "(" c fmt;
      asm_register_pretty reg_2 c fmt;
      str_pretty ") " c fmt;
      operand_pretty in_value c fmt;
      str_pretty " => " c fmt;
      let x_1 =
        match out_place with
        | None -> str_pretty "_" c fmt
        | Some place_2 -> place_pretty place_2 c fmt
      in
      ()
  | Const value_1 ->
      str_pretty "const " c fmt;
      constant_expr_pretty value_1 c fmt
  | SymFn value_2 ->
      str_pretty "sym " c fmt;
      fn_ptr_pretty value_2 c fmt
  | SymStatic value_3 ->
      str_pretty "sym " c fmt;
      global_decl_ref_pretty value_3 c fmt
  | Label branch ->
      str_pretty "label(branch " c fmt;
      usize_pretty (branch_id_index branch) c fmt;
      str_pretty ")" c fmt

and pp_asm_operand (env : fmt_ctx) (fmt : Format.formatter) (x : asm_operand) :
    unit =
  asm_operand_pretty x env fmt

and inline_asm_pretty : inline_asm -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let mac =
    match (self : inline_asm).kind with
    | Asm -> "asm"
    | NakedAsm -> "naked_asm"
  in
  let options = self.options in
  let flags =
    Fun.id
      ((fun xs f -> List.filter f xs)
         (Fun.id
            [
              (options.pure, "pure");
              (options.nomem, "nomem");
              (options.readonly, "readonly");
              (options.preserves_flags, "preserves_flags");
              (options.noreturn, "noreturn");
              (options.nostack, "nostack");
              (options.att_syntax, "att_syntax");
              (options.may_unwind, "may_unwind");
            ])
         (fun x_1 ->
           match x_1 with
           | x0, x1 -> x0))
  in
  str_pretty mac c fmt;
  str_pretty "!(" c fmt;
  string_pretty (asm_template self.template) c fmt;
  join_with c fmt self.operands "" (fun c_1 fmt operand ->
      str_pretty ", " c_1 fmt;
      asm_operand_pretty operand c_1 fmt);
  let _ =
    if List.is_empty flags then ()
    else (
      str_pretty ", options(" c fmt;
      join_with c fmt flags ", " (fun c_2 fmt x_4 ->
          (ref_pretty str_pretty)
            (match x_4 with
            | x0, x1 -> x1)
            c_2 fmt);
      str_pretty ")" c fmt)
  in
  str_pretty ")" c fmt

and pp_inline_asm (env : fmt_ctx) (fmt : Format.formatter) (x : inline_asm) :
    unit =
  inline_asm_pretty x env fmt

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

and const_generic_param_pretty :
    const_generic_param -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  str_pretty "const " c fmt;
  string_pretty (self : const_generic_param).name c fmt;
  str_pretty " : " c fmt;
  ty_pretty (self : const_generic_param).ty c fmt

and pp_const_generic_param (env : fmt_ctx) (fmt : Format.formatter)
    (x : const_generic_param) : unit =
  const_generic_param_pretty x env fmt

and declaration_group_pretty :
    declaration_group -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | TypeGroup x ->
      str_pretty "Type decls group: " c fmt;
      (g_declaration_group_pretty type_decl_id_pretty) x c fmt
  | FunGroup g ->
      str_pretty "Fun decls group: " c fmt;
      (g_declaration_group_pretty fun_decl_id_pretty) g c fmt
  | GlobalGroup g_1 ->
      str_pretty "Global decls group: " c fmt;
      (g_declaration_group_pretty global_decl_id_pretty) g_1 c fmt
  | TraitDeclGroup g_2 ->
      str_pretty "Trait decls group: " c fmt;
      (g_declaration_group_pretty trait_decl_id_pretty) g_2 c fmt
  | TraitImplGroup g_3 ->
      str_pretty "Trait impls group: " c fmt;
      (g_declaration_group_pretty trait_impl_id_pretty) g_3 c fmt
  | MixedGroup g_4 ->
      str_pretty "Mixed group: " c fmt;
      (g_declaration_group_pretty item_id_pretty) g_4 c fmt

and pp_declaration_group (env : fmt_ctx) (fmt : Format.formatter)
    (x : declaration_group) : unit =
  declaration_group_pretty x env fmt

and discriminator_pretty : discriminator -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  match self with
  | Known x -> current_variant_name c fmt x
  | Invalid -> str_pretty "invalid" c fmt
  | Branch (offset, _, children, fallback) ->
      str_pretty "read at offset " c fmt;
      offset_expr_pretty offset c fmt;
      str_pretty " { " c fmt;
      join_with c fmt children "" (fun c_1 fmt x_2 ->
          let range =
            match x_2 with
            | x0, x1 -> x0
          in
          let _ =
            if fst range = snd range then
              integer_value_pretty (fst range) c_1 fmt
            else (
              integer_value_pretty (fst range) c_1 fmt;
              str_pretty "..=" c_1 fmt;
              integer_value_pretty (snd range) c_1 fmt)
          in
          str_pretty " => " c_1 fmt;
          discriminator_pretty
            (match x_2 with
            | x0, x1 -> x1)
            c_1 fmt;
          str_pretty ", " c_1 fmt);
      str_pretty "_ => " c fmt;
      discriminator_pretty fallback c fmt;
      str_pretty " }" c fmt

and pp_discriminator (env : fmt_ctx) (fmt : Format.formatter)
    (x : discriminator) : unit =
  discriminator_pretty x env fmt

and dyn_predicate_pretty : dyn_predicate -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  let params = self.binder.binder_params in
  let c_1 = push_params c fmt params in
  let types = (params : generic_params).types in
  let trait_clauses = params.trait_clauses in
  let outlives = (params : generic_params).outlives in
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
               trait_ref_dyn_clause_id
                 (cstr : _ region_binder).binder_value.trait_ref
               = clause.clause_id))
      in
      let pred =
        match split_self (clause.trait : _ region_binder).binder_value with
        | x0, x1 -> x1
      in
      let has_generics =
        if generic_args_has_explicits (pred : trait_decl_ref).generics then true
        else
          let has_generics_1 = not (List.is_empty cstrs) in
          has_generics_1
      in
      let c_3 = push_bound_regions c_2 fmt clause.trait.binder_regions in
      region_binder_pretty_for clause.trait c_3 fmt;
      trait_decl_id_pretty (pred : trait_decl_ref).id c_3 fmt;
      let x_4 =
        if has_generics then (
          str_pretty "<" c_3 fmt;
          generic_args_pretty_explicits (pred : trait_decl_ref).generics c_3 fmt)
        else ()
      in
      let _ =
        if generic_args_has_explicits (pred : trait_decl_ref).generics then
          if List.is_empty cstrs then () else str_pretty ", " c_2 fmt
        else ()
      in
      join_with c_2 fmt cstrs ", " (fun c_4 fmt cstr_1 ->
          let c_5 = push_bound_regions c_4 fmt cstr_1.binder_regions in
          let cstr_2 = (cstr_1 : _ region_binder).binder_value in
          trait_ref_dyn_clause_path cstr_2.trait_ref c_5 fmt;
          fmt_ctx_assoc_type_name c_5 fmt
            (trait_ref_trait_id cstr_2.trait_ref)
            cstr_2.type_id;
          str_pretty " = " c_5 fmt;
          ty_pretty (cstr_2 : trait_type_constraint).ty c_5 fmt);
      let x_6 = if has_generics then str_pretty ">" c_2 fmt else () in
      x_6);
  let _ =
    if List.is_empty trait_clauses then ()
    else if
      (fun xs f -> List.exists f xs) (Fun.id outlives) (fun x_1 ->
          not
            (region_is_erased
               (match (x_1 : _ region_binder).binder_value with
               | x0, x1 -> x1)))
    then str_pretty " + " c_1 fmt
    else ()
  in
  join_with c_1 fmt
    ((fun xs f -> List.filter f xs) (Fun.id outlives) (fun x_8 ->
         not
           (region_is_erased
              (match (x_8 : _ region_binder).binder_value with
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

and field_pretty : field -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  string_pretty self.field_name c fmt;
  str_pretty ": " c fmt;
  ty_pretty self.field_ty c fmt

and pp_field (env : fmt_ctx) (fmt : Format.formatter) (x : field) : unit =
  field_pretty x env fmt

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

and fn_operand_pretty : fn_operand -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | FnOpRegular x -> fn_ptr_pretty x c fmt
  | FnOpDynamic (op, regions) ->
      str_pretty "(" c fmt;
      operand_pretty op c fmt;
      str_pretty ")" c fmt;
      region_args_pretty regions c fmt

and pp_fn_operand (env : fmt_ctx) (fmt : Format.formatter) (x : fn_operand) :
    unit =
  fn_operand_pretty x env fmt

and fn_ptr_pretty : fn_ptr -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = (self : fn_ptr).kind in
  let x_1 =
    match x with
    | Fun def_id -> fun_decl_id_pretty def_id c fmt
    | TraitMethod (trait_ref, method_id) ->
        trait_ref_pretty trait_ref c fmt;
        str_pretty "::" c fmt;
        fmt_ctx_method_name c fmt (trait_ref_trait_id trait_ref) method_id
  in
  generic_args_pretty (self : fn_ptr).generics c fmt

and pp_fn_ptr (env : fmt_ctx) (fmt : Format.formatter) (x : fn_ptr) : unit =
  fn_ptr_pretty x env fmt

and fun_decl_pretty : fun_decl -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  item_meta_item_intro (self : fun_decl).item_meta c fmt
    (fun c_1 fmt ->
      let _ =
        if ((self : fun_decl).signature : fun_sig).is_unsafe then
          str_pretty "unsafe " c_1 fmt
        else ()
      in
      let _ =
        if rustc_extern_abi_is_rust (self : fun_decl).signature.abi then ()
        else (
          str_pretty "extern \"" c_1 fmt;
          rustc_extern_abi_pretty (self : fun_decl).signature.abi c_1 fmt;
          str_pretty "\" " c_1 fmt)
      in
      str_pretty "fn" c_1 fmt)
    (IdFun (self : fun_decl).def_id);
  let c_2 = set_generics c fmt (self : fun_decl).generics in
  let inputs = (self : fun_decl).signature.inputs in
  let args_of_locals =
   fun c_3 fmt l ->
    join_with (set_locals c_3 fmt l) fmt
      ((fun xs ys -> List.of_seq (Seq.zip (List.to_seq xs) (List.to_seq ys)))
         (Fun.id inputs)
         ((fun xs n -> List.filteri (fun i _ -> i >= n) xs)
            (Fun.id (l : locals).locals)
            1))
      ", "
      (fun c_4 fmt x_3 ->
        local_id_pretty
          (match x_3 with
           | x0, x1 -> x1
            : local)
            .index c_4 fmt;
        str_pretty ": " c_4 fmt;
        ty_pretty
          (match x_3 with
          | x0, x1 -> x0)
          c_4 fmt)
  in
  generic_params_pretty_bracketed (self : fun_decl).generics c_2 fmt;
  str_pretty "(" c_2 fmt;
  let x_4 = (self : fun_decl).body in
  let x_7 =
    match x_4 with
    | UnstructuredBody body ->
        args_of_locals c_2 fmt (body : _ gexpr_body).locals
    | StructuredBody body_1 ->
        args_of_locals c_2 fmt (body_1 : _ gexpr_body).locals
    | TargetDispatchBody _ ->
        join_with c_2 fmt
          ((List.mapi (fun i x -> (i, x))) (Fun.id inputs))
          ", "
          (fun c_5 fmt x_9 ->
            local_id_pretty
              (local_id_new
                 ((match x_9 with
                  | x0, x1 -> x0)
                 + 1))
              c_5 fmt;
            str_pretty ": " c_5 fmt;
            ty_pretty
              (match x_9 with
              | x0, x1 -> x1)
              c_5 fmt)
    | ExternBody _ ->
        join_with c_2 fmt
          ((List.mapi (fun i x -> (i, x))) (Fun.id inputs))
          ", "
          (fun c_6 fmt x_11 ->
            local_id_pretty
              (local_id_new
                 ((match x_11 with
                  | x0, x1 -> x0)
                 + 1))
              c_6 fmt;
            str_pretty ": " c_6 fmt;
            ty_pretty
              (match x_11 with
              | x0, x1 -> x1)
              c_6 fmt)
    | IntrinsicBody (_, arg_names, _, _) ->
        join_with c_2 fmt
          ((List.mapi (fun i x -> (i, x)))
             ((fun xs ys ->
                List.of_seq (Seq.zip (List.to_seq xs) (List.to_seq ys)))
                (Fun.id inputs) arg_names))
          ", "
          (fun c_7 fmt x_13 ->
            let name_1 =
              match
                match x_13 with
                | x0, x1 -> x1
              with
              | x0, x1 -> x1
            in
            let _ =
              match name_1 with
              | Some name_2 -> string_pretty name_2 c_7 fmt
              | _ -> ()
            in
            str_pretty "_" c_7 fmt;
            usize_pretty
              ((match x_13 with
               | x0, x1 -> x0)
              + 1)
              c_7 fmt;
            str_pretty ": " c_7 fmt;
            ty_pretty
              (match
                 match x_13 with
                 | x0, x1 -> x1
               with
              | x0, x1 -> x0)
              c_7 fmt)
    | OpaqueBody ->
        join_with c_2 fmt
          ((List.mapi (fun i x -> (i, x))) (Fun.id inputs))
          ", "
          (fun c_8 fmt x_15 ->
            local_id_pretty
              (local_id_new
                 ((match x_15 with
                  | x0, x1 -> x0)
                 + 1))
              c_8 fmt;
            str_pretty ": " c_8 fmt;
            ty_pretty
              (match x_15 with
              | x0, x1 -> x1)
              c_8 fmt)
    | MissingBody ->
        join_with c_2 fmt
          ((List.mapi (fun i x -> (i, x))) (Fun.id inputs))
          ", "
          (fun c_9 fmt x_17 ->
            local_id_pretty
              (local_id_new
                 ((match x_17 with
                  | x0, x1 -> x0)
                 + 1))
              c_9 fmt;
            str_pretty ": " c_9 fmt;
            ty_pretty
              (match x_17 with
              | x0, x1 -> x1)
              c_9 fmt)
    | ErrorBody _ ->
        join_with c_2 fmt
          ((List.mapi (fun i x -> (i, x))) (Fun.id inputs))
          ", "
          (fun c_10 fmt x_19 ->
            local_id_pretty
              (local_id_new
                 ((match x_19 with
                  | x0, x1 -> x0)
                 + 1))
              c_10 fmt;
            str_pretty ": " c_10 fmt;
            ty_pretty
              (match x_19 with
              | x0, x1 -> x1)
              c_10 fmt)
  in
  let _ =
    if (self : fun_decl).signature.is_variadic then
      let _ = if List.is_empty inputs then () else str_pretty ", " c_2 fmt in
      str_pretty "..." c_2 fmt
    else ()
  in
  str_pretty ")" c_2 fmt;
  let _ =
    if is_unit (self : fun_decl).signature.output then ()
    else (
      str_pretty " -> " c_2 fmt;
      ty_pretty (self : fun_decl).signature.output c_2 fmt)
  in
  generic_params_pretty_where (self : fun_decl).generics c_2 fmt;
  body_pretty (self : fun_decl).body c_2 fmt

and pp_fun_decl (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl) : unit =
  fun_decl_pretty x env fmt

and fun_decl_id_pretty : fun_decl_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> item_id_pretty (IdFun self) c fmt

and pp_fun_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl_id) :
    unit =
  fun_decl_id_pretty x env fmt

and fun_decl_ref_pretty : fun_decl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  fun_decl_id_pretty (self : fun_decl_ref).id c fmt;
  generic_args_pretty (self : fun_decl_ref).generics c fmt

and pp_fun_decl_ref (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl_ref)
    : unit =
  fun_decl_ref_pretty x env fmt

and region_binder_fun_sig_pretty :
    fun_sig region_binder -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let c_1 = push_bound_regions c fmt self.binder_regions in
  let x = (self : _ region_binder).binder_value in
  let abi = x.abi in
  let inputs = x.inputs in
  let output = x.output in
  let has_params =
    if List.is_empty self.binder_regions then
      not (List.is_empty (self : _ region_binder).outlives)
    else true
  in
  let _ =
    if (x : fun_sig).is_unsafe then str_pretty "unsafe " c_1 fmt else ()
  in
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

and region_binder_trait_decl_ref_pretty :
    trait_decl_ref region_binder -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  (region_binder_pretty_as_for trait_decl_ref_pretty) self c fmt

and pp_region_binder_trait_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_ref region_binder) : unit =
  region_binder_trait_decl_ref_pretty x env fmt

and g_declaration_group_pretty :
    'a0.
    ('a0 -> fmt_ctx -> Format.formatter -> unit) ->
    'a0 g_declaration_group ->
    fmt_ctx ->
    Format.formatter ->
    unit =
 fun dict self c fmt ->
  match self with
  | NonRecGroup x ->
      str_pretty "Non rec: " c fmt;
      dict x c fmt
  | RecGroup ids ->
      str_pretty "Rec: " c fmt;
      (list dict) c fmt ", " ids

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
  if List.is_empty (self : region_args).regions then ()
  else (
    str_pretty "<" c fmt;
    (list region_pretty) c fmt ", " (self : region_args).regions;
    str_pretty ">" c fmt)

and pp_region_args (env : fmt_ctx) (fmt : Format.formatter) (x : region_args) :
    unit =
  region_args_pretty x env fmt

and gexpr_body_llbc_block_pretty :
    Generated_LlbcAst.block gexpr_body -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  gexpr_body_pretty_with self c fmt (fun c_1 fmt body ->
      str_pretty "\n" c_1 fmt;
      llbc_block_pretty body c_1 fmt)

and pp_gexpr_body_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block gexpr_body) : unit =
  gexpr_body_llbc_block_pretty x env fmt

and gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty :
    Generated_UllbcAst.block list gexpr_body ->
    fmt_ctx ->
    Format.formatter ->
    unit =
 fun self c fmt ->
  gexpr_body_pretty_with self c fmt (fun c_1 fmt body ->
      join_with c_1 fmt
        ((let module I = IdxPrims (Generated_UllbcAst.BlockId) in
         I.list_iter_enumerated)
           body)
        ""
        (fun c_2 fmt x_2 ->
          let block =
            match x_2 with
            | x0, x1 -> x1
          in
          let kind =
            match (block : Generated_UllbcAst.block).kind with
            | Regular -> ""
            | Cleanup -> " (cleanup)"
            | Terminate -> " (terminate)"
          in
          str_pretty "\n" c_2 fmt;
          newline c_2 fmt;
          str_pretty "bb" c_2 fmt;
          usize_pretty
            (ullbc_block_id_index
               (match x_2 with
               | x0, x1 -> x0))
            c_2 fmt;
          str_pretty kind c_2 fmt;
          str_pretty ": {" c_2 fmt;
          ullbc_block_pretty block (increase_indent c_2 fmt) fmt;
          newline c_2 fmt;
          str_pretty "}" c_2 fmt))

and pp_gexpr_body_index_vec_ullbc_block_id_ullbc_block (env : fmt_ctx)
    (fmt : Format.formatter) (x : Generated_UllbcAst.block list gexpr_body) :
    unit =
  gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty x env fmt

and global_decl_pretty : global_decl -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  item_meta_item_intro (self : global_decl).item_meta c fmt
    (fun c_1 fmt ->
      let x_1 = self.global_kind in
      match x_1 with
      | Static (is_mut, is_safe, is_thread_local) ->
          let _ = if is_safe then () else str_pretty "unsafe " c_1 fmt in
          let _ =
            if is_thread_local then str_pretty "thread_local" c_1 fmt
            else str_pretty "static" c_1 fmt
          in
          let x_2 = if is_mut then str_pretty " mut" c_1 fmt else () in
          x_2
      | NamedConst -> str_pretty "const" c_1 fmt
      | AnonConst -> str_pretty "const" c_1 fmt
      | VTableGlobal -> str_pretty "vtable" c_1 fmt)
    (IdGlobal (self : global_decl).def_id);
  let c_2 = set_generics c fmt (self : global_decl).generics in
  generic_params_pretty_bracketed (self : global_decl).generics c_2 fmt;
  str_pretty ": " c_2 fmt;
  ty_pretty (self : global_decl).ty c_2 fmt;
  generic_params_pretty_where (self : global_decl).generics c_2 fmt;
  let _ =
    if generic_params_has_predicates (self : global_decl).generics then
      str_pretty "\n" c_2 fmt
    else ()
  in
  str_pretty " = " c_2 fmt;
  constant_expr_pretty (self : global_decl).value c_2 fmt;
  let _ =
    if is_unit (ty (self : global_decl).ptr_metadata) then ()
    else (
      str_pretty " with_metadata(" c_2 fmt;
      constant_expr_pretty (self : global_decl).ptr_metadata c_2 fmt;
      str_pretty ")" c_2 fmt)
  in
  let x_3 =
    if include_layouts c_2 then (
      str_pretty "\n// size: " c_2 fmt;
      size_pretty (self : global_decl).size c_2 fmt;
      str_pretty ", align: " c_2 fmt;
      size_pretty (self : global_decl).align c_2 fmt)
    else ()
  in
  x_3

and pp_global_decl (env : fmt_ctx) (fmt : Format.formatter) (x : global_decl) :
    unit =
  global_decl_pretty x env fmt

and global_decl_id_pretty :
    global_decl_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> item_id_pretty (IdGlobal self) c fmt

and pp_global_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_id) : unit =
  global_decl_id_pretty x env fmt

and global_decl_ref_pretty :
    global_decl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  global_decl_id_pretty (self : global_decl_ref).id c fmt;
  generic_args_pretty (self : global_decl_ref).generics c fmt

and pp_global_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_ref) : unit =
  global_decl_ref_pretty x env fmt

and impl_elem_pretty : impl_elem -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  str_pretty "{" c fmt;
  let x =
    match self with
    | ImplElemTy bound_ty ->
        ty_pretty (bound_ty : _ binder).binder_value
          (set_generics c fmt bound_ty.binder_params)
          fmt
    | ImplElemTrait (_, impl_trait, is_negative) ->
        let c_1 = set_generics c fmt impl_trait.binder_params in
        let x_1 = split_self (impl_trait : _ binder).binder_value in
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

and inhabited_predicate_pretty :
    inhabited_predicate -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = inhabited_predicate_kind self in
  match x with
  | InhabitedPredicateTrue -> str_pretty "true" c fmt
  | InhabitedPredicateFalse -> str_pretty "false" c fmt
  | InhabitedPredicateConstIsZero value ->
      constant_expr_pretty value c fmt;
      str_pretty " == 0" c fmt
  | InhabitedPredicateGenericType ty' ->
      str_pretty "if_inhabited(" c fmt;
      ty_pretty ty' c fmt;
      str_pretty ")" c fmt
  | InhabitedPredicateAnd predicates ->
      str_pretty "(" c fmt;
      (list inhabited_predicate_pretty) c fmt " && " predicates;
      str_pretty ")" c fmt
  | InhabitedPredicateOr predicates_1 ->
      str_pretty "(" c fmt;
      (list inhabited_predicate_pretty) c fmt " || " predicates_1;
      str_pretty ")" c fmt

and pp_inhabited_predicate (env : fmt_ctx) (fmt : Format.formatter)
    (x : inhabited_predicate) : unit =
  inhabited_predicate_pretty x env fmt

and layout_pretty : layout -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  newline c fmt;
  str_pretty "size: " c fmt;
  size_pretty (self : layout).size c fmt;
  str_pretty "," c fmt;
  newline c fmt;
  str_pretty "align: " c fmt;
  size_pretty (self : layout).align c fmt;
  str_pretty "," c fmt;
  newline c fmt;
  str_pretty "discriminator: " c fmt;
  let x = self.discriminator in
  let x_1 =
    match x with
    | None -> str_pretty "none" c fmt
    | Some discriminator -> discriminator_pretty discriminator c fmt
  in
  str_pretty "," c fmt;
  newline c fmt;
  str_pretty "inhabited: " c fmt;
  inhabited_predicate_pretty (self : layout).inhabited c fmt;
  str_pretty "," c fmt;
  newline c fmt;
  str_pretty "variants: [" c fmt;
  join_with (increase_indent c fmt) fmt
    ((let module I = IdxPrims (VariantId) in
     I.list_iter_enumerated)
       self.variant_layouts)
    ""
    (fun c_1 fmt x_3 ->
      let variant_id =
        match x_3 with
        | x0, x1 -> x0
      in
      let layout =
        match x_3 with
        | x0, x1 -> x1
      in
      newline c_1 fmt;
      current_variant_name c_1 fmt variant_id;
      str_pretty ": " c_1 fmt;
      let x_4 =
        match layout with
        | None -> str_pretty "none" c_1 fmt
        | Some layout_1 ->
            variant_layout_pretty_variant layout_1 c_1 fmt variant_id
      in
      str_pretty "," c_1 fmt);
  newline c fmt;
  str_pretty "]," c fmt;
  let x_5 = self.union_chunks in
  let _ =
    match x_5 with
    | Some chunks ->
        newline c fmt;
        str_pretty "union chunks: [" c fmt;
        join_with c fmt chunks ", " (fun c_2 fmt x_7 ->
            let offset =
              match x_7 with
              | x0, x1 -> x0
            in
            u64_pretty offset c_2 fmt;
            str_pretty ".." c_2 fmt;
            u64_pretty
              (offset
              +
              match x_7 with
              | x0, x1 -> x1)
              c_2 fmt);
        str_pretty "]," c fmt
    | _ -> ()
  in
  newline c fmt;
  repr_options_pretty self.repr c fmt;
  str_pretty "," c fmt

and pp_layout (env : fmt_ctx) (fmt : Format.formatter) (x : layout) : unit =
  layout_pretty x env fmt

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

and metadata_value_pretty :
    metadata_value -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x =
    match self with
    | LayoutValueDynSize -> "dyn_size"
    | LayoutValueDynAlign -> "dyn_align"
    | LayoutValueSliceLength -> "slice_length"
  in
  str_pretty x c fmt

and pp_metadata_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : metadata_value) : unit =
  metadata_value_pretty x env fmt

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

and offset_expr_pretty : offset_expr -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x =
    match (self : offset_expr).chosen with
    | None -> str_pretty "?" c fmt
    | Some chosen -> u64_pretty chosen c fmt
  in
  let x_1 = (self : offset_expr).guarantee in
  match x_1 with
  | Some x_2 ->
      str_pretty " (guaranteed: " c fmt;
      offset_guarantee_pretty x_2 c fmt;
      str_pretty ")" c fmt
  | _ -> ()

and pp_offset_expr (env : fmt_ctx) (fmt : Format.formatter) (x : offset_expr) :
    unit =
  offset_expr_pretty x env fmt

and offset_guarantee_pretty :
    offset_guarantee -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | AtOffset x -> size_expr_pretty x c fmt
  | GuaranteedAlignment align ->
      str_pretty "aligned(" c fmt;
      size_expr_pretty align c fmt;
      str_pretty ")" c fmt
  | ReprCField x_1 -> (
      match x_1 with
      | PredecessorField x_2 ->
          str_pretty "repr_c_after(" c fmt;
          field_id_pretty x_2 c fmt;
          str_pretty ")" c fmt
      | PredecessorTag -> str_pretty "repr_c_after_tag" c fmt)

and pp_offset_guarantee (env : fmt_ctx) (fmt : Format.formatter)
    (x : offset_guarantee) : unit =
  offset_guarantee_pretty x env fmt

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
      ustr_pretty x c fmt;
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
      generic_args_pretty_explicits (binder : _ binder).binder_value c_1 fmt;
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
  let x = (self : place).kind in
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

and attribute_pretty : attribute -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x_1 =
    (function
      | x :: xs -> Some (x, xs)
      | [] -> None)
      (fmt_ctx_lines c (fun c_1 fmt -> attribute_unindented self c_1 fmt))
  in
  match x_1 with
  | Some x_2 ->
      string_pretty
        (match x_2 with
        | x0, x1 -> x0)
        c fmt;
      join_with c fmt
        (match x_2 with
        | x0, x1 -> x1)
        ""
        (fun c_2 fmt line ->
          newline c_2 fmt;
          string_pretty line c_2 fmt)
  | _ -> ()

and pp_attribute (env : fmt_ctx) (fmt : Format.formatter) (x : attribute) : unit
    =
  attribute_pretty x env fmt

and rustc_attribute_kind_pretty :
    rustc_attribute_kind -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | RustcAttributeKindAutomaticallyDerived ->
      str_pretty "automatically_derived" c fmt
  | RustcAttributeKindCold -> str_pretty "cold" c fmt
  | RustcAttributeKindDeprecated (deprecation, _, _) ->
      let x_8 =
        match deprecation.since with
        | RustcDeprecatedSinceUnspecified -> true
        | RustcDeprecatedSinceErr -> true
        | _ -> false
      in
      let has_since = not x_8 in
      let has_note = option_is_some deprecation.note in
      str_pretty "deprecated" c fmt;
      let x_9 =
        if has_since then (
          str_pretty "(" c fmt;
          let _ = if has_since then str_pretty "since = \"" c fmt else () in
          let x_18 = deprecation.since in
          let x_19 =
            match x_18 with
            | RustcDeprecatedSinceRustcVersion v_1 ->
                let x_20 = v_1.major in
                u16_pretty x_20 c fmt;
                str_pretty "." c fmt;
                let x_21 = v_1.minor in
                u16_pretty x_21 c fmt;
                str_pretty "." c fmt;
                let x_22 = v_1.patch in
                u16_pretty x_22 c fmt
            | RustcDeprecatedSinceFuture -> str_pretty "future" c fmt
            | RustcDeprecatedSinceNonStandard since_1 ->
                ustr_pretty since_1 c fmt
            | RustcDeprecatedSinceUnspecified -> ()
            | RustcDeprecatedSinceErr -> ()
          in
          let _ = if has_since then str_pretty "\"" c fmt else () in
          let _ =
            if has_since then if has_note then str_pretty ", " c fmt else ()
            else ()
          in
          let x_23 = deprecation.note in
          let _ =
            match x_23 with
            | Some note_1 ->
                str_pretty "note = \"" c fmt;
                let x_24 = (note_1 : rustc_ident).name in
                ustr_pretty x_24 c fmt;
                str_pretty "\"" c fmt
            | _ -> ()
          in
          str_pretty ")" c fmt)
        else if has_note then (
          str_pretty "(" c fmt;
          let _ = if has_since then str_pretty "since = \"" c fmt else () in
          let x_11 = deprecation.since in
          let x_12 =
            match x_11 with
            | RustcDeprecatedSinceRustcVersion v ->
                let x_13 = v.major in
                u16_pretty x_13 c fmt;
                str_pretty "." c fmt;
                let x_14 = v.minor in
                u16_pretty x_14 c fmt;
                str_pretty "." c fmt;
                let x_15 = v.patch in
                u16_pretty x_15 c fmt
            | RustcDeprecatedSinceFuture -> str_pretty "future" c fmt
            | RustcDeprecatedSinceNonStandard since -> ustr_pretty since c fmt
            | RustcDeprecatedSinceUnspecified -> ()
            | RustcDeprecatedSinceErr -> ()
          in
          let _ = if has_since then str_pretty "\"" c fmt else () in
          let _ =
            if has_since then if has_note then str_pretty ", " c fmt else ()
            else ()
          in
          let x_16 = deprecation.note in
          let _ =
            match x_16 with
            | Some note ->
                str_pretty "note = \"" c fmt;
                let x_17 = (note : rustc_ident).name in
                ustr_pretty x_17 c fmt;
                str_pretty "\"" c fmt
            | _ -> ()
          in
          str_pretty ")" c fmt)
        else ()
      in
      x_9
  | RustcAttributeKindExportName (name, _) ->
      str_pretty "export_name = \"" c fmt;
      ustr_pretty name c fmt;
      str_pretty "\"" c fmt
  | RustcAttributeKindFundamental -> str_pretty "fundamental" c fmt
  | RustcAttributeKindIgnore (_, reason) ->
      str_pretty "ignore" c fmt;
      let x_25 =
        match reason with
        | Some reason_2 ->
            str_pretty " = \"" c fmt;
            ustr_pretty reason_2 c fmt;
            str_pretty "\"" c fmt
        | _ -> ()
      in
      x_25
  | RustcAttributeKindInline (inline, _) ->
      let x_26 =
        match inline with
        | RustcInlineAttrNone -> "inline"
        | RustcInlineAttrHint -> "inline(hint)"
        | RustcInlineAttrAlways -> "inline(always)"
        | RustcInlineAttrNever -> "inline(never)"
        | RustcInlineAttrForce _ -> "rustc_force_inline"
      in
      str_pretty x_26 c fmt
  | RustcAttributeKindLinkSection name_1 ->
      str_pretty "link_section = \"" c fmt;
      ustr_pretty name_1 c fmt;
      str_pretty "\"" c fmt
  | RustcAttributeKindLinkage (linkage, _) ->
      let linkage_1 =
        match linkage with
        | RustcLinkageAvailableExternally -> "available_externally"
        | RustcLinkageExternalWeak -> "extern_weak"
        | RustcLinkageExternal -> "external"
        | RustcLinkageInternal -> "internal"
        | RustcLinkageLinkOnceAny -> "linkonce"
        | RustcLinkageLinkOnceODR -> "linkonce_odr"
        | RustcLinkageWeakAny -> "weak"
        | RustcLinkageWeakODR -> "weak_odr"
      in
      str_pretty "linkage = \"" c fmt;
      str_pretty linkage_1 c fmt;
      str_pretty "\"" c fmt
  | RustcAttributeKindMayDangle _ -> str_pretty "may_dangle" c fmt
  | RustcAttributeKindNaked _ -> str_pretty "naked" c fmt
  | RustcAttributeKindNoLink -> str_pretty "no_link" c fmt
  | RustcAttributeKindNoMangle _ -> str_pretty "no_mangle" c fmt
  | RustcAttributeKindNonExhaustive _ -> str_pretty "non_exhaustive" c fmt
  | RustcAttributeKindOptimize (optimize, _) ->
      let x_27 =
        match optimize with
        | RustcOptimizeAttrDefault -> "optimize(default)"
        | RustcOptimizeAttrDoNotOptimize -> "optimize(none)"
        | RustcOptimizeAttrSpeed -> "optimize(speed)"
        | RustcOptimizeAttrSize -> "optimize(size)"
      in
      str_pretty x_27 c fmt
  | RustcAttributeKindRustcAlign (align, _) ->
      str_pretty "rustc_align(" c fmt;
      u64_pretty align c fmt;
      str_pretty ")" c fmt
  | RustcAttributeKindRustcAllocator -> str_pretty "rustc_allocator" c fmt
  | RustcAttributeKindRustcAllocatorZeroed ->
      str_pretty "rustc_allocator_zeroed" c fmt
  | RustcAttributeKindRustcAllocatorZeroedVariant name_2 ->
      str_pretty "rustc_allocator_zeroed_variant = \"" c fmt;
      ustr_pretty name_2 c fmt;
      str_pretty "\"" c fmt
  | RustcAttributeKindRustcDeallocator -> str_pretty "rustc_deallocator" c fmt
  | RustcAttributeKindRustcIntrinsic llvm ->
      str_pretty "rustc_intrinsic" c fmt;
      let x_28 =
        match llvm with
        | Some llvm_1 ->
            str_pretty "(llvm = \"" c fmt;
            ustr_pretty llvm_1 c fmt;
            str_pretty "\")" c fmt
        | _ -> ()
      in
      x_28
  | RustcAttributeKindRustcNoWritable -> str_pretty "rustc_no_writable" c fmt
  | RustcAttributeKindRustcNonnullOptimizationGuaranteed ->
      str_pretty "rustc_nonnull_optimization_guaranteed" c fmt
  | RustcAttributeKindRustcReallocator -> str_pretty "rustc_reallocator" c fmt
  | RustcAttributeKindRustcTestEntrypointMarker -> str_pretty "test" c fmt
  | RustcAttributeKindShouldPanic reason_1 ->
      str_pretty "should_panic" c fmt;
      let x_29 =
        match reason_1 with
        | Some reason_4 ->
            str_pretty "(expected = \"" c fmt;
            ustr_pretty reason_4 c fmt;
            str_pretty "\")" c fmt
        | _ -> ()
      in
      x_29
  | RustcAttributeKindTargetFeature (features, _, was_forced) ->
      let key = if was_forced then "force" else "enable" in
      str_pretty "target_feature(" c fmt;
      str_pretty key c fmt;
      str_pretty " = \"" c fmt;
      join_with c fmt features "," (fun c_1 fmt x_31 ->
          ustr_pretty
            (match x_31 with
            | x0, x1 -> x0)
            c_1 fmt);
      str_pretty "\")" c fmt
  | RustcAttributeKindTrackCaller _ -> str_pretty "track_caller" c fmt

and pp_rustc_attribute_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_attribute_kind) : unit =
  rustc_attribute_kind_pretty x env fmt

and raw_attribute_pretty : raw_attribute -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  string_pretty self.path c fmt;
  let x = (self : raw_attribute).args in
  match x with
  | Some x_1 ->
      str_pretty "(" c fmt;
      string_pretty x_1 c fmt;
      str_pretty ")" c fmt
  | _ -> ()

and pp_raw_attribute (env : fmt_ctx) (fmt : Format.formatter)
    (x : raw_attribute) : unit =
  raw_attribute_pretty x env fmt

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
      u8_pretty (frag : pointer_fragment).index c fmt;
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
            | None -> type_decl_id_pretty (ty_ref : type_decl_ref).id c fmt
            | Some variant_id_2 ->
                fmt_ctx_enum_variant c fmt (ty_ref : type_decl_ref).id
                  variant_id_2
          in
          str_pretty " { " c fmt;
          join_with c fmt
            ((let module I = IdxPrims (FieldId) in
             I.list_iter_enumerated)
               values)
            ", "
            (fun c_1 fmt x_5 ->
              fmt_ctx_field_name c_1 fmt (ty_ref : type_decl_ref).id variant_id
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
      fmt_ctx_enum_variant c fmt (type_ref : type_decl_ref).id variant_id_1;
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
            fmt_ctx_enum_variant_name c fmt (ty_3 : type_decl_ref).id variant_1;
            str_pretty "." c fmt
        | _ -> ()
      in
      fmt_ctx_field_name c fmt (ty_3 : type_decl_ref).id variant field;
      str_pretty ")" c fmt
  | COpaque cause ->
      str_pretty "Opaque(" c fmt;
      string_pretty cause c fmt;
      str_pretty ")" c fmt

and pp_constant_expr (env : fmt_ctx) (fmt : Format.formatter)
    (x : constant_expr) : unit =
  constant_expr_pretty x env fmt

and repr_options_pretty : repr_options -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let algorithm =
    match self.repr_algo with
    | Rust -> "Rust"
    | C -> "C"
    | Simd -> "simd"
  in
  str_pretty "repr(" c fmt;
  str_pretty algorithm c fmt;
  let x = self.align_modif in
  let _ =
    match x with
    | Some modifier ->
        let x_1 =
          match modifier with
          | Align align ->
              str_pretty ", align(" c fmt;
              u64_pretty align c fmt;
              str_pretty ")" c fmt
          | Pack pack ->
              str_pretty ", packed(" c fmt;
              u64_pretty pack c fmt;
              str_pretty ")" c fmt
        in
        ()
    | _ -> ()
  in
  let _ = if self.transparent then str_pretty ", transparent" c fmt else () in
  let _ =
    match self.explicit_discr_type with
    | Some int_ty ->
        str_pretty ", discriminant " c fmt;
        integer_type_pretty int_ty c fmt
    | _ -> ()
  in
  str_pretty ")" c fmt

and pp_repr_options (env : fmt_ctx) (fmt : Format.formatter) (x : repr_options)
    : unit =
  repr_options_pretty x env fmt

and size_pretty : size -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = (self : size).chosen in
  let x_1 =
    match x with
    | None -> str_pretty "?" c fmt
    | Some chosen -> size_expr_pretty chosen c fmt
  in
  let x_2 = (self : size).guarantee in
  match x_2 with
  | Some x_3 ->
      str_pretty " (guaranteed: " c fmt;
      size_expr_pretty x_3 c fmt;
      str_pretty ")" c fmt
  | _ -> ()

and pp_size (env : fmt_ctx) (fmt : Format.formatter) (x : size) : unit =
  size_pretty x env fmt

and size_expr_pretty : size_expr -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = size_expr_kind self in
  match x with
  | SizeExprConstant x_1 -> constant_expr_pretty x_1 c fmt
  | SizeExprFromMetadata metadata -> metadata_value_pretty metadata c fmt
  | SizeExprMax values ->
      str_pretty "max(" c fmt;
      (list size_expr_pretty) c fmt ", " values;
      str_pretty ")" c fmt
  | SizeExprMin values_1 ->
      str_pretty "min(" c fmt;
      (list size_expr_pretty) c fmt ", " values_1;
      str_pretty ")" c fmt
  | SizeExprPlus (left, right) ->
      str_pretty "(" c fmt;
      size_expr_pretty left c fmt;
      str_pretty " + " c fmt;
      size_expr_pretty right c fmt;
      str_pretty ")" c fmt
  | SizeExprScale (base, multiplier) ->
      str_pretty "(" c fmt;
      size_expr_pretty base c fmt;
      str_pretty " * " c fmt;
      constant_expr_pretty multiplier c fmt;
      str_pretty ")" c fmt
  | SizeExprAtLeast value ->
      str_pretty "at_least(" c fmt;
      size_expr_pretty value c fmt;
      str_pretty ")" c fmt
  | SizeExprAlignTo (base_1, target_align) ->
      str_pretty "align_to(" c fmt;
      size_expr_pretty base_1 c fmt;
      str_pretty ", " c fmt;
      size_expr_pretty target_align c fmt;
      str_pretty ")" c fmt
  | SizeExprIfInhabited (ty', then_size, else_size) ->
      str_pretty "if_inhabited(" c fmt;
      ty_pretty ty' c fmt;
      str_pretty ", " c fmt;
      size_expr_pretty then_size c fmt;
      str_pretty ", " c fmt;
      size_expr_pretty else_size c fmt;
      str_pretty ")" c fmt

and pp_size_expr (env : fmt_ctx) (fmt : Format.formatter) (x : size_expr) : unit
    =
  size_expr_pretty x env fmt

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
  let x = (self : region_param).name in
  let x_1 =
    match x with
    | None ->
        str_pretty "'_" c fmt;
        region_id_pretty (self : region_param).index c fmt;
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
                  | None ->
                      type_decl_id_pretty (ty_ref : type_decl_ref).id c fmt
                  | Some variant_id_1 ->
                      fmt_ctx_enum_variant c fmt (ty_ref : type_decl_ref).id
                        variant_id_1
                in
                str_pretty " { " c fmt;
                join_with c fmt
                  ((List.mapi (fun i x -> (i, x))) (Fun.id ops))
                  ", "
                  (fun c_1 fmt x_14 ->
                    fmt_ctx_field_name c_1 fmt (ty_ref : type_decl_ref).id
                      variant_id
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

and place_type_constraint_pretty :
    place_type_constraint -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let relation =
    match (self : place_type_constraint).variance with
    | Covariant -> ":<"
    | Invariant -> ":="
    | Contravariant -> ":>"
    | Bivariant -> failwith "unreachable"
    | VaUnknown -> failwith "unreachable"
  in
  place_pretty self.place c fmt;
  str_pretty " " c fmt;
  str_pretty relation c fmt;
  str_pretty " " c fmt;
  ty_pretty (self : place_type_constraint).ty c fmt

and pp_place_type_constraint (env : fmt_ctx) (fmt : Format.formatter)
    (x : place_type_constraint) : unit =
  place_type_constraint_pretty x env fmt

and borrowck_statement_pretty :
    borrowck_statement -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | FakeRead x ->
      str_pretty "fake_read(" c fmt;
      place_pretty x c fmt;
      str_pretty ")" c fmt
  | SetType constraint_ ->
      str_pretty "set " c fmt;
      place_type_constraint_pretty constraint_ c fmt
  | SetOutlives pred ->
      str_pretty "set " c fmt;
      outlives_pred_pretty pred c fmt

and pp_borrowck_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : borrowck_statement) : unit =
  borrowck_statement_pretty x env fmt

and ullbc_statement_pretty :
    Generated_UllbcAst.statement -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let k =
   fun () ->
    join_with c fmt (self : Generated_UllbcAst.statement).comments_before ""
      (fun c_1 fmt line ->
        newline c_1 fmt;
        str_pretty "// " c_1 fmt;
        string_pretty line c_1 fmt);
    safety_comment c fmt self;
    newline c fmt;
    let x_1 = (self : Generated_UllbcAst.statement).kind in
    let x_2 =
      match x_1 with
      | Assign (place, rvalue) ->
          place_pretty place c fmt;
          str_pretty " = " c fmt;
          rvalue_pretty rvalue c fmt
      | SetDiscriminant (place_1, variant_id) ->
          str_pretty "@discriminant(" c fmt;
          place_pretty place_1 c fmt;
          str_pretty ") = " c fmt;
          variant_id_pretty variant_id c fmt
      | StorageLive var_id ->
          str_pretty "storage_live(" c fmt;
          local_id_pretty var_id c fmt;
          str_pretty ")" c fmt
      | StorageDead var_id_1 ->
          str_pretty "storage_dead(" c fmt;
          local_id_pretty var_id_1 c fmt;
          str_pretty ")" c fmt
      | PlaceMention place_2 ->
          str_pretty "_ = " c fmt;
          place_pretty place_2 c fmt
      | Borrowck statement -> borrowck_statement_pretty statement c fmt
      | Assert (assert_, on_failure) ->
          assertion_pretty assert_ c fmt;
          str_pretty " else " c fmt;
          let x_3 =
            match on_failure with
            | AbortPanic ->
                str_pretty "panic(" c fmt;
                call_pretty assert_.call c fmt;
                str_pretty ")" c fmt
            | _ -> abort_kind_pretty on_failure c fmt
          in
          ()
      | Nop -> str_pretty "nop" c fmt
    in
    str_pretty ";" c fmt
  in
  if hide_storage_statements c then
    if
      ullbc_statement_kind_is_storage_live
        (self : Generated_UllbcAst.statement).kind
    then ()
    else if
      ullbc_statement_kind_is_storage_dead
        (self : Generated_UllbcAst.statement).kind
    then ()
    else k ()
  else k ()

and pp_ullbc_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.statement) : unit =
  ullbc_statement_pretty x env fmt

and llbc_statement_pretty :
    Generated_LlbcAst.statement -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let comments =
   fun c_1 fmt ->
    join_with c_1 fmt (self : Generated_LlbcAst.statement).comments_before ""
      (fun c_2 fmt line ->
        newline c_2 fmt;
        str_pretty "// " c_2 fmt;
        string_pretty line c_2 fmt)
  in
  let k =
   fun () ->
    let x_2 =
      if llbc_statement_kind_is_nop (self : Generated_LlbcAst.statement).kind
      then comments c fmt
      else (
        comments c fmt;
        safety_comment c fmt self;
        newline c fmt;
        let x_3 = (self : Generated_LlbcAst.statement).kind in
        let x_5 =
          match x_3 with
          | Assign (place, rvalue) ->
              place_pretty place c fmt;
              str_pretty " = " c fmt;
              rvalue_pretty rvalue c fmt
          | SetDiscriminant (place_1, variant_id) ->
              str_pretty "@discriminant(" c fmt;
              place_pretty place_1 c fmt;
              str_pretty ") = " c fmt;
              variant_id_pretty variant_id c fmt
          | StorageLive var_id ->
              str_pretty "storage_live(" c fmt;
              local_id_pretty var_id c fmt;
              str_pretty ")" c fmt
          | StorageDead var_id_1 ->
              str_pretty "storage_dead(" c fmt;
              local_id_pretty var_id_1 c fmt;
              str_pretty ")" c fmt
          | PlaceMention place_2 ->
              str_pretty "_ = " c fmt;
              place_pretty place_2 c fmt
          | Borrowck statement -> borrowck_statement_pretty statement c fmt
          | Drop (place_3, fn_ptr, kind, on_unwind) ->
              let kind_1 =
                match kind with
                | Precise -> "drop"
                | Conditional -> "conditional_drop"
              in
              str_pretty kind_1 c fmt;
              str_pretty "[" c fmt;
              fn_ptr_pretty fn_ptr c fmt;
              str_pretty "] " c fmt;
              place_pretty place_3 c fmt;
              unwind_block c fmt on_unwind
          | DropEmptyBox (place_4, on_unwind_1) ->
              str_pretty "drop_empty_box " c fmt;
              place_pretty place_4 c fmt;
              unwind_block c fmt on_unwind_1
          | Assert (assert_, on_failure, on_unwind_2) ->
              assertion_pretty assert_ c fmt;
              str_pretty " else " c fmt;
              let x_6 =
                match on_failure with
                | AbortPanic ->
                    str_pretty "panic(" c fmt;
                    call_pretty assert_.call c fmt;
                    str_pretty ")" c fmt
                | _ -> abort_kind_pretty on_failure c fmt
              in
              unwind_block c fmt on_unwind_2
          | InlineAsm (asm, fallthrough, labels, on_unwind_3) ->
              inline_asm_pretty asm c fmt;
              let _ =
                if option_is_some fallthrough then (
                  str_pretty " {" c fmt;
                  let x_13 = increase_indent c fmt in
                  let _ =
                    match fallthrough with
                    | Some target_1 ->
                        newline x_13 fmt;
                        str_pretty "fallthrough => {" x_13 fmt;
                        let x_14 = increase_indent x_13 fmt in
                        llbc_block_pretty target_1 x_14 fmt;
                        newline x_13 fmt;
                        str_pretty "}" x_13 fmt
                    | _ -> ()
                  in
                  let x_15 =
                    (let module I = IdxPrims (BranchId) in
                    I.list_iter_enumerated)
                      labels
                  in
                  let x_18 =
                   fun c_4 fmt x_17 ->
                    newline c_4 fmt;
                    str_pretty "label " c_4 fmt;
                    usize_pretty
                      (branch_id_index
                         (match x_17 with
                         | x0, x1 -> x0))
                      c_4 fmt;
                    str_pretty " => {" c_4 fmt;
                    llbc_block_pretty
                      (match x_17 with
                      | x0, x1 -> x1)
                      (increase_indent c_4 fmt) fmt;
                    newline c_4 fmt;
                    str_pretty "}" c_4 fmt
                  in
                  join_with x_13 fmt x_15 "" x_18;
                  newline c fmt;
                  str_pretty "}" c fmt)
                else if List.is_empty labels then ()
                else (
                  str_pretty " {" c fmt;
                  let x_7 = increase_indent c fmt in
                  let _ =
                    match fallthrough with
                    | Some target ->
                        newline x_7 fmt;
                        str_pretty "fallthrough => {" x_7 fmt;
                        let x_8 = increase_indent x_7 fmt in
                        llbc_block_pretty target x_8 fmt;
                        newline x_7 fmt;
                        str_pretty "}" x_7 fmt
                    | _ -> ()
                  in
                  let x_9 =
                    (let module I = IdxPrims (BranchId) in
                    I.list_iter_enumerated)
                      labels
                  in
                  let x_12 =
                   fun c_3 fmt x_11 ->
                    newline c_3 fmt;
                    str_pretty "label " c_3 fmt;
                    usize_pretty
                      (branch_id_index
                         (match x_11 with
                         | x0, x1 -> x0))
                      c_3 fmt;
                    str_pretty " => {" c_3 fmt;
                    llbc_block_pretty
                      (match x_11 with
                      | x0, x1 -> x1)
                      (increase_indent c_3 fmt) fmt;
                    newline c_3 fmt;
                    str_pretty "}" c_3 fmt
                  in
                  join_with x_7 fmt x_9 "" x_12;
                  newline c fmt;
                  str_pretty "}" c fmt)
              in
              unwind_block c fmt on_unwind_3
          | Call (call, dest, on_unwind_4) ->
              place_pretty dest c fmt;
              str_pretty " = " c fmt;
              call_pretty call c fmt;
              unwind_block c fmt on_unwind_4
          | Switch (data, branches) ->
              let x_19 = data.scrutinee in
              let x_20 =
                match x_19 with
                | SwitchValue discr -> (
                    let x_21 = switch_data_as_if data in
                    match x_21 with
                    | Some x_22 ->
                        str_pretty "if " c fmt;
                        operand_pretty discr c fmt;
                        str_pretty " {" c fmt;
                        llbc_block_pretty
                          ((let module I = IdxPrims (BranchId) in
                           I.list_index)
                             branches
                             (match x_22 with
                             | x0, x1 -> x0))
                          (increase_indent c fmt) fmt;
                        newline c fmt;
                        str_pretty "} else {" c fmt;
                        llbc_block_pretty
                          ((let module I = IdxPrims (BranchId) in
                           I.list_index)
                             branches
                             (match x_22 with
                             | x0, x1 -> x1))
                          (increase_indent c fmt) fmt;
                        newline c fmt;
                        str_pretty "}" c fmt
                    | _ ->
                        str_pretty "switch " c fmt;
                        operand_pretty discr c fmt;
                        str_pretty " {" c fmt;
                        let c_5 = increase_indent c fmt in
                        switch_arms c_5 fmt data branches (fun c_6 fmt value ->
                            constant_expr_pretty value c_6 fmt);
                        newline c fmt;
                        str_pretty "}" c fmt)
                | SwitchDiscriminant discr_1 ->
                    str_pretty "match " c fmt;
                    place_pretty discr_1 c fmt;
                    str_pretty " {" c fmt;
                    let c_7 = increase_indent c fmt in
                    switch_arms c_7 fmt data branches (fun c_8 fmt value_1 ->
                        constant_expr_format_as_match_pattern value_1 c_8 fmt);
                    newline c fmt;
                    str_pretty "}" c fmt
              in
              x_20
          | Loop body ->
              str_pretty "loop {" c fmt;
              llbc_block_pretty body (increase_indent c fmt) fmt;
              newline c fmt;
              str_pretty "}" c fmt
          | Break index ->
              str_pretty "break " c fmt;
              usize_pretty index c fmt
          | Continue index_1 ->
              str_pretty "continue " c fmt;
              usize_pretty index_1 c fmt
          | Panic (call_1, on_unwind_5) ->
              str_pretty "panic(" c fmt;
              call_pretty call_1 c fmt;
              str_pretty ")" c fmt;
              unwind_block c fmt on_unwind_5
          | UnwindTerminate (reason, _) ->
              abort_kind_pretty (AbortUnwindTerminate reason) c fmt
          | UnwindResume -> str_pretty "unwind_continue" c fmt
          | Return -> str_pretty "return" c fmt
          | UndefinedBehavior -> abort_kind_pretty AbortUndefinedBehavior c fmt
          | Nop -> failwith "unreachable"
        in
        ())
    in
    x_2
  in
  if hide_storage_statements c then
    if
      llbc_statement_kind_is_storage_live
        (self : Generated_LlbcAst.statement).kind
    then ()
    else if
      llbc_statement_kind_is_storage_dead
        (self : Generated_LlbcAst.statement).kind
    then ()
    else k ()
  else k ()

and pp_llbc_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.statement) : unit =
  llbc_statement_pretty x env fmt

and switch_scrutinee_pretty :
    switch_scrutinee -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | SwitchValue x -> operand_pretty x c fmt
  | SwitchDiscriminant place -> place_pretty place c fmt

and pp_switch_scrutinee (env : fmt_ctx) (fmt : Format.formatter)
    (x : switch_scrutinee) : unit =
  switch_scrutinee_pretty x env fmt

and terminator_pretty : terminator -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  join_with c fmt (self : terminator).comments_before "" (fun c_4 fmt line ->
      newline c_4 fmt;
      str_pretty "// " c_4 fmt;
      string_pretty line c_4 fmt);
  safety_comment c fmt self;
  newline c fmt;
  let f =
   fun c_1 fmt ->
    let x_1 = (self : terminator).kind in
    match x_1 with
    | Goto target ->
        str_pretty "goto bb" c_1 fmt;
        ullbc_block_id_pretty target c_1 fmt
    | Switch (data, branches) ->
        let x_3 = switch_data_as_if data in
        let x_5 =
          match x_3 with
          | Some x_4 ->
              str_pretty "if " c_1 fmt;
              switch_scrutinee_pretty data.scrutinee c_1 fmt;
              str_pretty " -> bb" c_1 fmt;
              ullbc_block_id_pretty
                ((let module I = IdxPrims (BranchId) in
                 I.list_index)
                   branches
                   (match x_4 with
                   | x0, x1 -> x0))
                c_1 fmt;
              str_pretty " else -> bb" c_1 fmt;
              ullbc_block_id_pretty
                ((let module I = IdxPrims (BranchId) in
                 I.list_index)
                   branches
                   (match x_4 with
                   | x0, x1 -> x1))
                c_1 fmt
          | _ -> (
              let x_6 = data.scrutinee in
              let x_7 =
                match x_6 with
                | SwitchValue discr ->
                    str_pretty "switch " c_1 fmt;
                    operand_pretty discr c_1 fmt
                | SwitchDiscriminant place_2 ->
                    str_pretty "match " c_1 fmt;
                    place_pretty place_2 c_1 fmt
              in
              str_pretty " -> " c_1 fmt;
              join_with c_1 fmt data.branches ", " (fun c_2 fmt x_9 ->
                  constant_expr_format_as_match_pattern
                    (match x_9 with
                    | x0, x1 -> x0)
                    c_2 fmt;
                  str_pretty ": bb" c_2 fmt;
                  ullbc_block_id_pretty
                    ((let module I = IdxPrims (BranchId) in
                     I.list_index)
                       branches
                       (match x_9 with
                       | x0, x1 -> x1))
                    c_2 fmt);
              match data.fallback with
              | Some branch_id ->
                  let _ =
                    if List.is_empty data.branches then ()
                    else str_pretty ", " c_1 fmt
                  in
                  str_pretty "otherwise: bb" c_1 fmt;
                  ullbc_block_id_pretty
                    ((let module I = IdxPrims (BranchId) in
                     I.list_index)
                       branches branch_id)
                    c_1 fmt
              | _ -> ())
        in
        x_5
    | Call (call, dest, target_1, on_unwind) ->
        place_pretty dest c_1 fmt;
        str_pretty " = " c_1 fmt;
        call_pretty call c_1 fmt;
        str_pretty " -> bb" c_1 fmt;
        ullbc_block_id_pretty target_1 c_1 fmt;
        str_pretty " (unwind: bb" c_1 fmt;
        ullbc_block_id_pretty on_unwind c_1 fmt;
        str_pretty ")" c_1 fmt
    | Drop (kind, place, fn_ptr, target_2, on_unwind_1) ->
        let kind_1 =
          match kind with
          | Precise -> "drop"
          | Conditional -> "conditional_drop"
        in
        str_pretty kind_1 c_1 fmt;
        str_pretty "[" c_1 fmt;
        fn_ptr_pretty fn_ptr c_1 fmt;
        str_pretty "] " c_1 fmt;
        place_pretty place c_1 fmt;
        str_pretty " -> bb" c_1 fmt;
        ullbc_block_id_pretty target_2 c_1 fmt;
        str_pretty " (unwind: bb" c_1 fmt;
        ullbc_block_id_pretty on_unwind_1 c_1 fmt;
        str_pretty ")" c_1 fmt
    | DropEmptyBox (place_1, target_3, on_unwind_2) ->
        str_pretty "drop_empty_box " c_1 fmt;
        place_pretty place_1 c_1 fmt;
        str_pretty " -> bb" c_1 fmt;
        ullbc_block_id_pretty target_3 c_1 fmt;
        str_pretty " (unwind: bb" c_1 fmt;
        ullbc_block_id_pretty on_unwind_2 c_1 fmt;
        str_pretty ")" c_1 fmt
    | InlineAsm (asm, fallthrough, labels, on_unwind_3) ->
        inline_asm_pretty asm c_1 fmt;
        str_pretty " -> " c_1 fmt;
        let _ =
          match fallthrough with
          | Some target_5 ->
              str_pretty "fallthrough: bb" c_1 fmt;
              ullbc_block_id_pretty target_5 c_1 fmt;
              str_pretty ", " c_1 fmt
          | _ -> ()
        in
        join_with c_1 fmt
          ((let module I = IdxPrims (BranchId) in
           I.list_iter_enumerated)
             labels)
          ""
          (fun c_3 fmt x_12 ->
            str_pretty "label " c_3 fmt;
            usize_pretty
              (branch_id_index
                 (match x_12 with
                 | x0, x1 -> x0))
              c_3 fmt;
            str_pretty ": bb" c_3 fmt;
            ullbc_block_id_pretty
              (match x_12 with
              | x0, x1 -> x1)
              c_3 fmt;
            str_pretty ", " c_3 fmt);
        str_pretty "unwind: bb" c_1 fmt;
        ullbc_block_id_pretty on_unwind_3 c_1 fmt
    | TAssert (assert_, target_4, on_unwind_4) ->
        str_pretty "assert " c_1 fmt;
        assertion_pretty assert_ c_1 fmt;
        str_pretty " -> bb" c_1 fmt;
        ullbc_block_id_pretty target_4 c_1 fmt;
        str_pretty " (unwind: bb" c_1 fmt;
        ullbc_block_id_pretty on_unwind_4 c_1 fmt;
        str_pretty ")" c_1 fmt
    | Panic (call_1, on_unwind_5) ->
        str_pretty "panic(" c_1 fmt;
        call_pretty call_1 c_1 fmt;
        str_pretty ") -> (unwind: bb" c_1 fmt;
        ullbc_block_id_pretty on_unwind_5 c_1 fmt;
        str_pretty ")" c_1 fmt
    | UnwindTerminate (reason, _) ->
        abort_kind_pretty (AbortUnwindTerminate reason) c_1 fmt
    | UnwindResume -> str_pretty "unwind_continue" c_1 fmt
    | Return -> str_pretty "return" c_1 fmt
    | UndefinedBehavior -> abort_kind_pretty AbortUndefinedBehavior c_1 fmt
  in
  f c fmt

and pp_terminator (env : fmt_ctx) (fmt : Format.formatter) (x : terminator) :
    unit =
  terminator_pretty x env fmt

and trait_param_pretty : trait_param -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let depth = binder_depth c in
  trait_clause_id_format_as_required self.clause_id c fmt;
  let _ =
    if depth > 1 then (
      str_pretty "_" c fmt;
      usize_pretty (depth - 1) c fmt)
    else ()
  in
  str_pretty ": " c fmt;
  region_binder_trait_decl_ref_format_as_pred self.trait c fmt

and pp_trait_param (env : fmt_ctx) (fmt : Format.formatter) (x : trait_param) :
    unit =
  trait_param_pretty x env fmt

and trait_decl_pretty : trait_decl -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let c_1 = set_generics c fmt (self : trait_decl).generics in
  item_meta_item_intro (self : trait_decl).item_meta c_1 fmt
    (fun c_2 fmt ->
      let x_1 = self.impl_restriction in
      let x_2 =
        match x_1 with
        | Unrestricted -> ()
        | Restricted name ->
            str_pretty "impl(in " c_2 fmt;
            name_pretty name c_2 fmt;
            str_pretty ") " c_2 fmt
      in
      let _ =
        if (self : trait_decl).is_unsafe then str_pretty "unsafe " c_2 fmt
        else ()
      in
      let _ = if self.is_auto then str_pretty "auto " c_2 fmt else () in
      str_pretty "trait" c_2 fmt)
    (IdTraitDecl (self : trait_decl).def_id);
  let any_item =
    if List.is_empty (self : trait_decl).implied_clauses then
      if
        (let module I = IdxPrims (AssocConstId) in
        I.is_empty)
          (self : trait_decl).consts
      then
        if
          (let module I = IdxPrims (AssocTypeId) in
          I.is_empty)
            (self : trait_decl).types
        then
          not
            ((let module I = IdxPrims (TraitMethodId) in
             I.is_empty)
               (self : trait_decl).methods)
        else true
      else true
    else true
  in
  generic_params_pretty_bracketed (self : trait_decl).generics c_1 fmt;
  generic_params_pretty_where (self : trait_decl).generics c_1 fmt;
  let x_3 =
    if any_item then (
      newline c_1 fmt;
      str_pretty "{" c_1 fmt;
      let c_3 = increase_indent c_1 fmt in
      join_with c_3 fmt (Fun.id (self : trait_decl).implied_clauses) ""
        (fun c_4 fmt clause ->
          newline c_4 fmt;
          str_pretty "proof " c_4 fmt;
          trait_clause_id_format_as_implied clause.clause_id c_4 fmt;
          str_pretty ": " c_4 fmt;
          region_binder_trait_decl_ref_format_as_pred clause.trait c_4 fmt);
      join_with c_3 fmt
        ((let module I = IdxPrims (AssocConstId) in
         I.iter)
           (self : trait_decl).consts)
        ""
        (fun c_5 fmt assoc_const ->
          newline c_5 fmt;
          str_pretty "const " c_5 fmt;
          trait_item_name_pretty (assoc_const : trait_assoc_const).name c_5 fmt;
          str_pretty " : " c_5 fmt;
          ty_pretty (assoc_const : trait_assoc_const).ty c_5 fmt);
      join_with c_3 fmt
        ((let module I = IdxPrims (AssocTypeId) in
         I.iter)
           (self : trait_decl).types)
        ""
        (fun c_6 fmt assoc_ty ->
          let c_7 = push_params c_6 fmt assoc_ty.binder_params in
          let implied_clauses =
            ((assoc_ty : _ binder).binder_value : trait_assoc_ty)
              .implied_clauses
          in
          let has_clauses =
            generic_params_has_predicates assoc_ty.binder_params
          in
          newline c_7 fmt;
          str_pretty "type " c_7 fmt;
          trait_item_name_pretty (binder_trait_assoc_ty_name assoc_ty) c_7 fmt;
          let _ =
            if generic_params_has_explicits assoc_ty.binder_params then (
              str_pretty "<" c_7 fmt;
              generic_params_pretty_params assoc_ty.binder_params c_7 fmt;
              str_pretty ">" c_7 fmt)
            else ()
          in
          let x_7 =
            ((assoc_ty : _ binder).binder_value : trait_assoc_ty).default
          in
          let _ =
            match x_7 with
            | Some default ->
                str_pretty " = " c_7 fmt;
                ty_pretty (default : trait_assoc_ty_impl).value c_7 fmt
            | _ -> ()
          in
          let x_8 =
            if has_clauses then (
              newline c_7 fmt;
              str_pretty "where" c_7 fmt;
              let x_18 = assoc_ty.binder_params in
              let x_20 =
               fun c_10 fmt ->
                newline c_10 fmt;
                str_pretty "    " c_10 fmt
              in
              generic_params_pretty_clauses x_18 c_7 fmt true "," x_20;
              let x_21 = Fun.id implied_clauses in
              let x_22 = (List.mapi (fun i x -> (i, x))) x_21 in
              let x_25 =
               fun c_11 fmt x_24 ->
                let clause_2 =
                  match x_24 with
                  | x0, x1 -> x1
                in
                let _ =
                  if has_clauses then str_pretty "," c_11 fmt
                  else if
                    (match x_24 with
                    | x0, x1 -> x0)
                    > 0
                  then str_pretty "," c_11 fmt
                  else ()
                in
                newline c_11 fmt;
                str_pretty "    " c_11 fmt;
                str_pretty "proof " c_11 fmt;
                trait_clause_id_format_as_implied clause_2.clause_id c_11 fmt;
                str_pretty ": " c_11 fmt;
                region_binder_trait_decl_ref_format_as_pred clause_2.trait c_11
                  fmt
              in
              join_with c_7 fmt x_22 "" x_25;
              str_pretty ";" c_7 fmt)
            else if List.is_empty implied_clauses then ()
            else (
              newline c_7 fmt;
              str_pretty "where" c_7 fmt;
              let x_10 = assoc_ty.binder_params in
              let x_12 =
               fun c_8 fmt ->
                newline c_8 fmt;
                str_pretty "    " c_8 fmt
              in
              generic_params_pretty_clauses x_10 c_7 fmt true "," x_12;
              let x_13 = Fun.id implied_clauses in
              let x_14 = (List.mapi (fun i x -> (i, x))) x_13 in
              let x_17 =
               fun c_9 fmt x_16 ->
                let clause_1 =
                  match x_16 with
                  | x0, x1 -> x1
                in
                let _ =
                  if has_clauses then str_pretty "," c_9 fmt
                  else if
                    (match x_16 with
                    | x0, x1 -> x0)
                    > 0
                  then str_pretty "," c_9 fmt
                  else ()
                in
                newline c_9 fmt;
                str_pretty "    " c_9 fmt;
                str_pretty "proof " c_9 fmt;
                trait_clause_id_format_as_implied clause_1.clause_id c_9 fmt;
                str_pretty ": " c_9 fmt;
                region_binder_trait_decl_ref_format_as_pred clause_1.trait c_9
                  fmt
              in
              join_with c_7 fmt x_14 "" x_17;
              str_pretty ";" c_7 fmt)
          in
          x_8);
      join_with c_3 fmt
        ((let module I = IdxPrims (TraitMethodId) in
         I.iter)
           (self : trait_decl).methods)
        ""
        (fun c_12 fmt method_ ->
          join_with c_12 fmt
            (((method_ : _ binder).binder_value : trait_method).item_meta
              : item_meta)
              .attr_info
              .attributes "" (fun c_13 fmt attr ->
              if attribute_is_doc_comment attr then ()
              else (
                newline c_13 fmt;
                attribute_pretty attr c_13 fmt));
          newline c_12 fmt;
          str_pretty "fn " c_12 fmt;
          trait_item_name_pretty (binder_trait_method_name method_) c_12 fmt;
          binder_pretty_with method_ c_12 fmt (fun c_14 fmt method_1 ->
              let x_29 = (method_1 : trait_method).default in
              match x_29 with
              | None -> str_pretty ";" c_14 fmt
              | Some fn_ref ->
                  str_pretty " = " c_14 fmt;
                  fun_decl_ref_pretty fn_ref c_14 fmt));
      let x_30 = (self : trait_decl).vtable in
      let x_31 =
        match x_30 with
        | None ->
            newline c_3 fmt;
            str_pretty "non-dyn-compatible" c_3 fmt
        | Some vtb_ref ->
            newline c_3 fmt;
            str_pretty "vtable: " c_3 fmt;
            type_decl_ref_pretty vtb_ref c_3 fmt
      in
      newline c_1 fmt;
      str_pretty "}" c_1 fmt)
    else ()
  in
  x_3

and pp_trait_decl (env : fmt_ctx) (fmt : Format.formatter) (x : trait_decl) :
    unit =
  trait_decl_pretty x env fmt

and trait_decl_id_pretty : trait_decl_id -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt -> item_id_pretty (IdTraitDecl self) c fmt

and pp_trait_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_id) : unit =
  trait_decl_id_pretty x env fmt

and trait_decl_ref_pretty :
    trait_decl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  trait_decl_id_pretty (self : trait_decl_ref).id c fmt;
  generic_args_pretty (self : trait_decl_ref).generics c fmt

and pp_trait_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_ref) : unit =
  trait_decl_ref_pretty x env fmt

and trait_impl_pretty : trait_impl -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let trait_id = (self.impl_trait : trait_decl_ref).id in
  str_pretty "// Full name: " c fmt;
  name_full_name ((self : trait_impl).item_meta : item_meta).name c fmt;
  newline c fmt;
  unsafe_to_comments c fmt (IdTraitImpl (self : trait_impl).def_id);
  let c_1 = set_generics c fmt (self : trait_impl).generics in
  let any_item =
    if List.is_empty (self : trait_impl).implied_trait_refs then
      if
        (let module I = IdxPrims (AssocConstId) in
        I.is_empty)
          (self : trait_impl).consts
      then
        if
          (let module I = IdxPrims (AssocTypeId) in
          I.is_empty)
            (self : trait_impl).types
        then
          not
            ((let module I = IdxPrims (TraitMethodId) in
             I.is_empty)
               (self : trait_impl).methods)
        else true
      else true
    else true
  in
  let _ =
    if (self : trait_impl).is_unsafe then str_pretty "unsafe " c_1 fmt else ()
  in
  str_pretty "impl" c_1 fmt;
  generic_params_pretty_bracketed (self : trait_impl).generics c_1 fmt;
  let x = trait_impl_short_name c_1 (self : trait_impl).def_id in
  let _ =
    match x with
    | Some short_name ->
        str_pretty " \"" c_1 fmt;
        name_pretty short_name c_1 fmt;
        str_pretty "\"" c_1 fmt
    | _ -> ()
  in
  str_pretty " " c_1 fmt;
  let _ = if self.is_negative then str_pretty "!" c_1 fmt else () in
  trait_decl_ref_format_as_impl self.impl_trait c_1 fmt;
  generic_params_pretty_where (self : trait_impl).generics c_1 fmt;
  let _ =
    if generic_params_has_predicates (self : trait_impl).generics then
      newline c_1 fmt
    else str_pretty " " c_1 fmt
  in
  str_pretty "{" c_1 fmt;
  let c_2 = increase_indent c_1 fmt in
  let _ =
    if any_item then (
      join_with c_2 fmt
        ((let module I = IdxPrims (TraitClauseId) in
         I.list_iter_enumerated)
           (self : trait_impl).implied_trait_refs)
        ""
        (fun c_3 fmt x_2 ->
          newline c_3 fmt;
          poly_trait_ref_trait_proof
            (match x_2 with
            | x0, x1 -> x1)
            (match x_2 with
            | x0, x1 -> x0)
            c_3 fmt);
      join_with c_2 fmt
        ((let module I = IdxPrims (AssocConstId) in
         I.index_map_iter_enumerated)
           (self : trait_impl).consts)
        ""
        (fun c_4 fmt x_4 ->
          newline c_4 fmt;
          str_pretty "const " c_4 fmt;
          fmt_ctx_assoc_const_name c_4 fmt trait_id
            (match x_4 with
            | x0, x1 -> x0);
          str_pretty " = " c_4 fmt;
          global_decl_ref_pretty
            (match x_4 with
            | x0, x1 -> x1)
            c_4 fmt);
      join_with c_2 fmt
        ((let module I = IdxPrims (AssocTypeId) in
         I.index_map_iter_enumerated)
           (self : trait_impl).types)
        ""
        (fun c_5 fmt x_6 ->
          let assoc_ty =
            match x_6 with
            | x0, x1 -> x1
          in
          let c_6 = push_params c_5 fmt assoc_ty.binder_params in
          let implied_trait_refs =
            ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl)
              .implied_trait_refs
          in
          let has_clauses =
            generic_params_has_predicates assoc_ty.binder_params
          in
          newline c_6 fmt;
          str_pretty "type " c_6 fmt;
          fmt_ctx_assoc_type_name c_6 fmt trait_id
            (match x_6 with
            | x0, x1 -> x0);
          let _ =
            if generic_params_has_explicits assoc_ty.binder_params then (
              str_pretty "<" c_6 fmt;
              generic_params_pretty_params assoc_ty.binder_params c_6 fmt;
              str_pretty ">" c_6 fmt)
            else ()
          in
          str_pretty " = " c_6 fmt;
          ty_pretty
            ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl).value c_6
            fmt;
          let x_7 =
            if has_clauses then (
              newline c_6 fmt;
              str_pretty "where" c_6 fmt;
              let x_17 = assoc_ty.binder_params in
              let x_19 =
               fun c_9 fmt ->
                newline c_9 fmt;
                str_pretty "    " c_9 fmt
              in
              generic_params_pretty_clauses x_17 c_6 fmt true "," x_19;
              let x_20 =
                (let module I = IdxPrims (TraitClauseId) in
                I.list_iter_enumerated)
                  implied_trait_refs
              in
              let x_21 = (List.mapi (fun i x -> (i, x))) x_20 in
              let x_24 =
               fun c_10 fmt x_23 ->
                let _ =
                  if has_clauses then str_pretty "," c_10 fmt
                  else if
                    (match x_23 with
                    | x0, x1 -> x0)
                    > 0
                  then str_pretty "," c_10 fmt
                  else ()
                in
                newline c_10 fmt;
                str_pretty "    " c_10 fmt;
                poly_trait_ref_trait_proof
                  (match
                     match x_23 with
                     | x0, x1 -> x1
                   with
                  | x0, x1 -> x1)
                  (match
                     match x_23 with
                     | x0, x1 -> x1
                   with
                  | x0, x1 -> x0)
                  c_10 fmt
              in
              join_with c_6 fmt x_21 "" x_24;
              str_pretty ";" c_6 fmt)
            else if List.is_empty implied_trait_refs then ()
            else (
              newline c_6 fmt;
              str_pretty "where" c_6 fmt;
              let x_9 = assoc_ty.binder_params in
              let x_11 =
               fun c_7 fmt ->
                newline c_7 fmt;
                str_pretty "    " c_7 fmt
              in
              generic_params_pretty_clauses x_9 c_6 fmt true "," x_11;
              let x_12 =
                (let module I = IdxPrims (TraitClauseId) in
                I.list_iter_enumerated)
                  implied_trait_refs
              in
              let x_13 = (List.mapi (fun i x -> (i, x))) x_12 in
              let x_16 =
               fun c_8 fmt x_15 ->
                let _ =
                  if has_clauses then str_pretty "," c_8 fmt
                  else if
                    (match x_15 with
                    | x0, x1 -> x0)
                    > 0
                  then str_pretty "," c_8 fmt
                  else ()
                in
                newline c_8 fmt;
                str_pretty "    " c_8 fmt;
                poly_trait_ref_trait_proof
                  (match
                     match x_15 with
                     | x0, x1 -> x1
                   with
                  | x0, x1 -> x1)
                  (match
                     match x_15 with
                     | x0, x1 -> x1
                   with
                  | x0, x1 -> x0)
                  c_8 fmt
              in
              join_with c_6 fmt x_13 "" x_16;
              str_pretty ";" c_6 fmt)
          in
          x_7);
      join_with c_2 fmt
        ((let module I = IdxPrims (TraitMethodId) in
         I.index_map_iter_enumerated)
           (self : trait_impl).methods)
        ""
        (fun c_11 fmt x_26 ->
          newline c_11 fmt;
          str_pretty "fn " c_11 fmt;
          fmt_ctx_method_name c_11 fmt trait_id
            (match x_26 with
            | x0, x1 -> x0);
          binder_pretty_with
            (match x_26 with
            | x0, x1 -> x1)
            c_11 fmt
            (fun c_12 fmt fn_ref ->
              str_pretty " = " c_12 fmt;
              fun_decl_ref_pretty fn_ref c_12 fmt)))
    else ()
  in
  let x_28 = (self : trait_impl).vtable in
  let x_29 =
    match x_28 with
    | NotDynCompatible ->
        newline c_2 fmt;
        str_pretty "non-dyn-compatible" c_2 fmt
    | Lazy ->
        newline c_2 fmt;
        str_pretty "vtable: lazy" c_2 fmt
    | VTableInstance vtb_ref ->
        newline c_2 fmt;
        str_pretty "vtable: " c_2 fmt;
        global_decl_ref_pretty vtb_ref c_2 fmt
    | UnknownVTable msg ->
        newline c_2 fmt;
        str_pretty "vtable: unknown // " c_2 fmt;
        string_pretty msg c_2 fmt
  in
  newline c_1 fmt;
  str_pretty "}" c_1 fmt

and pp_trait_impl (env : fmt_ctx) (fmt : Format.formatter) (x : trait_impl) :
    unit =
  trait_impl_pretty x env fmt

and trait_impl_id_pretty : trait_impl_id -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt -> item_id_pretty (IdTraitImpl self) c fmt

and pp_trait_impl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_id) : unit =
  trait_impl_id_pretty x env fmt

and trait_impl_ref_pretty :
    trait_impl_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  trait_impl_id_pretty (self : trait_impl_ref).id c fmt;
  generic_args_pretty (self : trait_impl_ref).generics c fmt

and pp_trait_impl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_ref) : unit =
  trait_impl_ref_pretty x env fmt

and trait_item_name_pretty :
    trait_item_name -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> ustr_pretty self c fmt

and pp_trait_item_name (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_item_name) : unit =
  trait_item_name_pretty x env fmt

and trait_ref_pretty : trait_ref -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = (self : trait_ref_contents).kind in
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
              fmt_ctx_assoc_type_name c_1 fmt
                (self.trait_decl_ref : trait_decl_ref).id
                (match x_3 with
                | x0, x1 -> x0);
              str_pretty "  = " c_1 fmt;
              ty_pretty
                (match x_3 with
                 | x0, x1 -> x1
                  : trait_assoc_ty_impl)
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

and trait_type_constraint_pretty :
    trait_type_constraint -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  trait_ref_pretty self.trait_ref c fmt;
  str_pretty "::" c fmt;
  fmt_ctx_assoc_type_name c fmt (trait_ref_trait_id self.trait_ref) self.type_id;
  str_pretty " = " c fmt;
  ty_pretty (self : trait_type_constraint).ty c fmt

and pp_trait_type_constraint (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint) : unit =
  trait_type_constraint_pretty x env fmt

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

and type_decl_pretty : type_decl -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let keyword =
    match (self : type_decl).kind with
    | Struct _ -> "struct"
    | Enum _ -> "enum"
    | Union _ -> "union"
    | Opaque -> "opaque type"
    | Alias _ -> "type"
    | TDeclError _ -> "opaque type"
  in
  item_meta_item_intro (self : type_decl).item_meta c fmt
    (fun c_1 fmt -> str_pretty keyword c_1 fmt)
    (IdType (self : type_decl).def_id);
  let c_2 =
    set_current_type
      (set_generics c fmt (self : type_decl).generics)
      fmt (self : type_decl).def_id
  in
  let nl_or_space =
    if generic_params_has_predicates (self : type_decl).generics then "\n"
    else " "
  in
  generic_params_pretty_bracketed (self : type_decl).generics c_2 fmt;
  generic_params_pretty_where (self : type_decl).generics c_2 fmt;
  let x_19 = (self : type_decl).kind in
  let x_20 =
    match x_19 with
    | Struct fields ->
        str_pretty nl_or_space c_2 fmt;
        str_pretty "{" c_2 fmt;
        let _ =
          if List.is_empty fields then ()
          else (
            str_pretty "\n" c_2 fmt;
            join_with c_2 fmt fields "" (fun c_11 fmt field ->
                str_pretty "  " c_11 fmt;
                field_pretty field c_11 fmt;
                str_pretty ",\n" c_11 fmt))
        in
        str_pretty "}" c_2 fmt
    | Enum variants ->
        str_pretty nl_or_space c_2 fmt;
        str_pretty "{\n" c_2 fmt;
        join_with c_2 fmt variants "" (fun c_12 fmt variant ->
            str_pretty "  " c_12 fmt;
            variant_pretty variant c_12 fmt;
            str_pretty ",\n" c_12 fmt);
        str_pretty "}" c_2 fmt
    | Union fields_1 ->
        str_pretty nl_or_space c_2 fmt;
        str_pretty "{\n" c_2 fmt;
        join_with c_2 fmt fields_1 "" (fun c_13 fmt field_1 ->
            str_pretty "  " c_13 fmt;
            field_pretty field_1 c_13 fmt;
            str_pretty ",\n" c_13 fmt);
        str_pretty "}" c_2 fmt
    | Opaque -> ()
    | Alias ty_1 ->
        str_pretty " = " c_2 fmt;
        ty_pretty ty_1 c_2 fmt
    | TDeclError msg ->
        str_pretty " = ERROR(" c_2 fmt;
        string_pretty msg c_2 fmt;
        str_pretty ")" c_2 fmt
  in
  let x_24 =
    if include_layouts c_2 then
      let f =
       fun c_3 fmt ->
        let x_7 = (self : type_decl).kind in
        let layout_type_id =
          match x_7 with
          | Alias ty' ->
              option_unwrap_or
                (option_map (ty_as_adt ty') (fun tref ->
                     (tref : type_decl_ref).id))
                (self : type_decl).def_id
          | _ -> (self : type_decl).def_id
        in
        let c_4 = set_current_type c_3 fmt layout_type_id in
        let pretty_layout =
         fun c_5 fmt layout ->
          str_pretty ":" c_5 fmt;
          join_with c_5 fmt
            (fmt_ctx_lines c_5 (fun c_6 fmt ->
                 layout_pretty layout (increase_indent c_6 fmt) fmt;
                 newline c_6 fmt))
            ""
            (fun c_7 fmt line ->
              str_pretty "\n// " c_7 fmt;
              string_pretty line c_7 fmt)
        in
        let x_12 =
          match List.length self.layout with
          | 0 -> str_pretty "\n// layout: none" c_4 fmt
          | 1 ->
              str_pretty "\n// layout" c_4 fmt;
              pretty_layout c_4 fmt
                (option_unwrap
                   ((function
                      | x :: _ -> Some x
                      | [] -> None)
                      ((List.map snd) self.layout)))
          | _ ->
              join_with c_4 fmt
                ((List.mapi (fun i x -> (i, x))) (Fun.id self.layout))
                ""
                (fun c_8 fmt x_14 ->
                  let _ =
                    if
                      (match x_14 with
                      | x0, x1 -> x0)
                      = 0
                    then str_pretty "\n" c_8 fmt
                    else str_pretty "\n\n" c_8 fmt
                  in
                  str_pretty "// layout for target `" c_8 fmt;
                  string_pretty
                    (match
                       match x_14 with
                       | x0, x1 -> x1
                     with
                    | x0, x1 -> x0)
                    c_8 fmt;
                  str_pretty "`" c_8 fmt;
                  pretty_layout c_8 fmt
                    (match
                       match x_14 with
                       | x0, x1 -> x1
                     with
                    | x0, x1 -> x1))
        in
        join_with c_4 fmt self.monomorphic_layouts "" (fun c_9 fmt x_16 ->
            let layouts =
              match x_16 with
              | x0, x1 -> x1
            in
            join_with c_9 fmt (Fun.id layouts) "" (fun c_10 fmt x_18 ->
                str_pretty "\n// layout of `" c_10 fmt;
                ty_pretty
                  (into_ty
                     (TAdt
                        (type_decl_ref_new (self : type_decl).def_id
                           (match x_16 with
                           | x0, x1 -> x0)
                           (option_ref_copied
                              (type_source_as_builtin (self : type_decl).src)))))
                  c_10 fmt;
                str_pretty "`" c_10 fmt;
                let _ =
                  if List.length layouts <> 1 then (
                    str_pretty " for target `" c_10 fmt;
                    string_pretty
                      (match x_18 with
                      | x0, x1 -> x0)
                      c_10 fmt;
                    str_pretty "`" c_10 fmt)
                  else ()
                in
                pretty_layout c_10 fmt
                  (match x_18 with
                  | x0, x1 -> x1)))
      in
      f c_2 fmt
    else ()
  in
  x_24

and pp_type_decl (env : fmt_ctx) (fmt : Format.formatter) (x : type_decl) : unit
    =
  type_decl_pretty x env fmt

and type_decl_id_pretty : type_decl_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> item_id_pretty (IdType self) c fmt

and pp_type_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : type_decl_id)
    : unit =
  type_decl_id_pretty x env fmt

and type_decl_ref_pretty : type_decl_ref -> fmt_ctx -> Format.formatter -> unit
    =
 fun self c fmt ->
  type_decl_id_pretty (self : type_decl_ref).id c fmt;
  generic_args_pretty (self : type_decl_ref).generics c fmt

and pp_type_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : type_decl_ref) : unit =
  type_decl_ref_pretty x env fmt

and type_param_pretty : type_param -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt -> string_pretty (self : type_param).name c fmt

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

and variant_pretty : variant -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  string_pretty self.variant_name c fmt;
  if List.is_empty self.fields then ()
  else (
    str_pretty " { " c fmt;
    (list field_pretty) c fmt ", " self.fields;
    str_pretty " }" c fmt)

and pp_variant (env : fmt_ctx) (fmt : Format.formatter) (x : variant) : unit =
  variant_pretty x env fmt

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

and fmt_ctx_assoc_item_name :
    fmt_ctx -> Format.formatter -> trait_decl_id -> assoc_item_id -> unit =
 fun self fmt trait_id item_id ->
  match item_id with
  | AssocIdType x -> fmt_ctx_assoc_type_name self fmt trait_id x
  | AssocIdMethod id -> fmt_ctx_method_name self fmt trait_id id
  | AssocIdConst id_1 -> fmt_ctx_assoc_const_name self fmt trait_id id_1

and trait_ref_trait_id : trait_ref -> trait_decl_id =
 fun self -> (self.trait_decl_ref : trait_decl_ref).id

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
            I.index_vec_get)
              (names : assoc_item_names).methods method_id
          in
          match x_2 with
          | Some name -> trait_item_name_pretty name self fmt
          | _ -> k_1 ())
      | _ -> k_1 ())
  | _ -> k ()

and item_meta_item_intro :
    item_meta ->
    fmt_ctx ->
    Format.formatter ->
    (fmt_ctx -> Format.formatter -> unit) ->
    item_id ->
    unit =
 fun self c fmt keyword id ->
  let short_name = fmt_ctx_short_name c id in
  let name_is_full =
    if option_is_none short_name then
      not
        ((fun xs f -> List.exists f xs) (Fun.id (self : item_meta).name)
           (fun elem ->
             let k = fun () -> false in
             match elem with
             | PeImpl x_1 -> (
                 let k_1 = fun () -> k () in
                 match x_1 with
                 | ImplElemTrait (impl_id, _, _) ->
                     if option_is_some (trait_impl_short_name c impl_id) then
                       true
                     else k_1 ()
                 | _ -> k_1 ())
             | _ -> k ()))
    else false
  in
  let _ =
    if name_is_full then ()
    else (
      str_pretty "// Full name: " c fmt;
      name_full_name (self : item_meta).name c fmt;
      newline c fmt)
  in
  unsafe_to_comments c fmt id;
  join_with c fmt (self : item_meta).attr_info.attributes ""
    (fun c_1 fmt attr ->
      if attribute_is_doc_comment attr then ()
      else (
        attribute_pretty attr c_1 fmt;
        newline c_1 fmt));
  let x_3 = self.lang_item in
  let _ =
    match x_3 with
    | Some id_1 ->
        str_pretty "#[lang_item(" c fmt;
        rustc_lang_item_pretty id_1 c fmt;
        str_pretty ")]" c fmt;
        newline c fmt
    | _ -> ()
  in
  let x_4 = self.diagnostic_item in
  let _ =
    match x_4 with
    | Some id_2 ->
        str_pretty "#[diagnostic_item(\"" c fmt;
        string_pretty id_2 c fmt;
        str_pretty "\")]" c fmt;
        newline c fmt
    | _ -> ()
  in
  let _ =
    if (self : item_meta).attr_info.public then str_pretty "pub " c fmt else ()
  in
  let _ = if self.is_extern then str_pretty "extern " c fmt else () in
  keyword c fmt;
  str_pretty " " c fmt;
  name_pretty (option_unwrap_or short_name (self : item_meta).name) c fmt

and generic_params_pretty_bracketed :
    generic_params -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  if generic_params_has_explicits self then (
    str_pretty "<" c fmt;
    generic_params_pretty_params self c fmt;
    str_pretty ">" c fmt)
  else ()

and generic_params_pretty_where :
    generic_params -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  if generic_params_has_predicates self then (
    newline c fmt;
    str_pretty "where" c fmt;
    generic_params_pretty_clauses self c fmt true "," (fun c_1 fmt ->
        newline c_1 fmt;
        str_pretty "    " c_1 fmt);
    str_pretty "," c fmt)
  else ()

and rustc_extern_abi_is_rust : rustc_extern_abi -> bool =
 fun self ->
  match self with
  | RustcExternAbiRust -> true
  | _ -> false

and region_binder_pretty_params :
    'a0. 'a0 region_binder -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  (list region_param_pretty) c fmt ", " self.binder_regions;
  if List.is_empty (self : _ region_binder).outlives then ()
  else
    let _ =
      if List.is_empty self.binder_regions then () else str_pretty " " c fmt
    in
    str_pretty "where " c fmt;
    join_with c fmt (self : _ region_binder).outlives ", " (fun c_1 fmt pred ->
        (region_binder_pretty_as_for outlives_pred_pretty) pred c_1 fmt)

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

and generic_args_has_explicits : generic_args -> bool =
 fun self ->
  let k = fun () -> true in
  if List.is_empty (self : generic_args).regions then
    if List.is_empty (self : generic_args).types then
      not (List.is_empty (self : generic_args).const_generics)
    else k ()
  else k ()

and generic_args_pretty_explicits :
    generic_args -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let has_regions = not (List.is_empty (self : generic_args).regions) in
  let has_types = not (List.is_empty (self : generic_args).types) in
  (list region_pretty) c fmt ", " (self : generic_args).regions;
  let _ =
    if has_regions then if has_types then str_pretty ", " c fmt else () else ()
  in
  (list ty_pretty) c fmt ", " (self : generic_args).types;
  let _ =
    if has_regions then
      let x_2 = (self : generic_args).const_generics in
      let x_3 = List.is_empty x_2 in
      if x_3 then () else str_pretty ", " c fmt
    else if has_types then
      let x = (self : generic_args).const_generics in
      let x_1 = List.is_empty x in
      if x_1 then () else str_pretty ", " c fmt
    else ()
  in
  (list constant_expr_pretty) c fmt ", " (self : generic_args).const_generics

and generic_args_has_implicits : generic_args -> bool =
 fun self -> not (List.is_empty self.trait_refs)

and gexpr_body_pretty_with :
    'a0.
    'a0 gexpr_body ->
    fmt_ctx ->
    Format.formatter ->
    (fmt_ctx -> Format.formatter -> 'a0 -> unit) ->
    unit =
 fun self c fmt pretty_body ->
  let c_1 = set_locals c fmt (self : _ gexpr_body).locals in
  join_with c_1 fmt ((self : _ gexpr_body).locals : locals).locals ""
    (fun c_2 fmt v ->
      newline c_2 fmt;
      str_pretty "let " c_2 fmt;
      let _ = if v.is_mutable then str_pretty "mut " c_2 fmt else () in
      local_id_pretty (v : local).index c_2 fmt;
      str_pretty ": " c_2 fmt;
      ty_pretty v.local_ty c_2 fmt;
      str_pretty "; // " c_2 fmt;
      let _ =
        if local_id_is_zero (v : local).index then str_pretty "return" c_2 fmt
        else
          let _ =
            if
              locals_is_return_or_arg (self : _ gexpr_body).locals
                (v : local).index
            then (
              str_pretty "arg #" c_2 fmt;
              usize_pretty (local_id_index (v : local).index) c_2 fmt)
            else
              let _ =
                if option_is_some (v : local).name then
                  str_pretty "local" c_2 fmt
                else str_pretty "anonymous local" c_2 fmt
              in
              ()
          in
          ()
      in
      let x_1 = v.drop_flag_for in
      let _ =
        match x_1 with
        | Some place ->
            str_pretty "; drop flag for " c_2 fmt;
            place_pretty place c_2 fmt
        | _ -> ()
      in
      join_with c_2 fmt v.borrowck_constraints "" (fun c_3 fmt constraint_ ->
          newline c_3 fmt;
          str_pretty "    where " c_3 fmt;
          place_type_constraint_pretty constraint_ c_3 fmt;
          str_pretty ";" c_3 fmt));
  pretty_body c_1 fmt (self : _ gexpr_body).body

and generic_params_has_predicates : generic_params -> bool =
 fun self ->
  let k = fun () -> true in
  if List.is_empty self.trait_clauses then
    if List.is_empty (self : generic_params).outlives then
      not (List.is_empty self.trait_type_constraints)
    else k ()
  else k ()

and builtin_path_elem_is_rust_name : builtin_path_elem -> bool =
 fun self ->
  match self with
  | PeTuple _ -> true
  | PeStr -> true
  | PeDropGlue -> true
  | _ -> false

and trait_impl_short_name : fmt_ctx -> trait_impl_id -> name option =
 fun c impl_id ->
  let x = fmt_ctx_short_name c (IdTraitImpl impl_id) in
  match x with
  | Some x_1 ->
      let x_2 =
        (function
          | x :: _ -> Some x
          | [] -> None)
          x_1
      in
      let x_4 =
        match x_2 with
        | Some x_3 -> (
            match x_3 with
            | PeIdent _ -> true
            | _ -> false)
        | _ -> false
      in
      bool_then_some x_4 x_1
  | None -> None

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

and place_ty : place -> ty = fun self -> (self : place).ty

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
            fmt_ctx_enum_variant c fmt (tref : type_decl_ref).id variant_id_1;
            str_pretty ")." c fmt
      in
      fmt_ctx_field_name c fmt (tref : type_decl_ref).id variant_id field_id

and option_is_some : 'a0. 'a0 option -> bool =
 fun self ->
  (match self with
  | None -> 0
  | Some _ -> 1)
  = 1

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
            I.index_vec_get)
              (names : assoc_item_names).consts const_id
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
          let x_2 = (def : type_decl).kind in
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
          let x_2 = (def : type_decl).kind in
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

and ullbc_statement_kind_is_storage_live :
    Generated_UllbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageLive _ -> true
  | _ -> false

and ullbc_statement_kind_is_storage_dead :
    Generated_UllbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageDead _ -> true
  | _ -> false

and llbc_statement_kind_is_storage_live :
    Generated_LlbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageLive _ -> true
  | _ -> false

and llbc_statement_kind_is_nop : Generated_LlbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | Nop -> true
  | _ -> false

and llbc_statement_kind_is_storage_dead :
    Generated_LlbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageDead _ -> true
  | _ -> false

and unwind_block :
    fmt_ctx -> Format.formatter -> Generated_LlbcAst.block -> unit =
 fun c fmt on_unwind ->
  let x_1 =
    (function
      | x :: xs -> Some (x, xs)
      | [] -> None)
      (fmt_ctx_lines (reset_indent c fmt) (fun c_1 fmt ->
           llbc_block_pretty on_unwind c_1 fmt))
  in
  let x_3 =
    match x_1 with
    | Some x_2 ->
        newline c fmt;
        str_pretty "↳⚡ " c fmt;
        string_pretty
          (match x_2 with
          | x0, x1 -> x0)
          c fmt;
        join_with c fmt
          (match x_2 with
          | x0, x1 -> x1)
          ""
          (fun c_2 fmt line ->
            newline c_2 fmt;
            str_pretty "    " c_2 fmt;
            string_pretty line c_2 fmt)
    | _ -> ()
  in
  x_3

and switch_data_as_if : switch_data -> (branch_id * branch_id) option =
 fun self ->
  let x = self.scrutinee in
  match x with
  | SwitchValue x_1 ->
      let x_2 = ty_kind (operand_ty x_1) in
      let x_4 =
        match x_2 with
        | TScalar x_3 -> (
            match x_3 with
            | TBool -> true
            | _ -> false)
        | _ -> false
      in
      let k = fun x_6 -> x_6 in
      if x_4 then
        let branch_for =
         fun value ->
          option_or
            ((fun xs f -> List.find_map f xs) (Fun.id self.branches) (fun x_9 ->
                 let x_10 =
                   constant_expr_kind
                     (match x_9 with
                     | x0, x1 -> x0)
                 in
                 let k_1 = fun () -> None in
                 match x_10 with
                 | CBool case_value ->
                     if case_value = value then
                       Some
                         (match x_9 with
                         | x0, x1 -> x1)
                     else k_1 ()
                 | _ -> k_1 ()))
            self.fallback
        in
        let x_11 = branch_for true in
        let k_2 = fun x_12 -> k x_12 in
        match x_11 with
        | Some val_ -> (
            let x_13 = branch_for false in
            match x_13 with
            | Some val_1 -> Some (val_, val_1)
            | None -> k_2 None)
        | None -> k_2 None
      else k None
  | _ -> None

and switch_arms :
    fmt_ctx ->
    Format.formatter ->
    switch_data ->
    Generated_LlbcAst.block list ->
    (fmt_ctx -> Format.formatter -> constant_expr -> unit) ->
    unit =
 fun c fmt data branches pretty_case ->
  join_with c fmt
    ((let module I = IdxPrims (BranchId) in
     I.list_iter_enumerated)
       branches)
    ""
    (fun c_1 fmt x_1 ->
      let branch_id =
        match x_1 with
        | x0, x1 -> x0
      in
      let cases =
        Fun.id
          ((fun xs f -> List.filter f xs) (Fun.id data.branches) (fun x_3 ->
               (match x_3 with
               | x0, x1 -> x1)
               = branch_id))
      in
      newline c_1 fmt;
      join_with c_1 fmt cases " | " (fun c_2 fmt x_5 ->
          pretty_case c_2 fmt
            (match x_5 with
            | x0, x1 -> x0));
      let _ =
        if data.fallback = Some branch_id then
          let x_7 = List.is_empty cases in
          let _ = if x_7 then () else str_pretty " | " c_1 fmt in
          str_pretty "_" c_1 fmt
        else if List.is_empty cases then
          let x_6 = List.is_empty cases in
          let _ = if x_6 then () else str_pretty " | " c_1 fmt in
          str_pretty "_" c_1 fmt
        else ()
      in
      str_pretty " => {" c_1 fmt;
      llbc_block_pretty
        (match x_1 with
        | x0, x1 -> x1)
        (increase_indent c_1 fmt) fmt;
      newline c_1 fmt;
      str_pretty "}," c_1 fmt)

and trait_clause_id_format_as_required :
    trait_clause_id -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  str_pretty "TraitClause" c fmt;
  trait_clause_id_pretty self c fmt

and region_binder_trait_decl_ref_format_as_pred :
    trait_decl_ref region_binder -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  region_binder_pretty_as_for_with self c fmt (fun c_1 fmt pred ->
      str_pretty "(" c_1 fmt;
      trait_decl_ref_format_as_pred pred c_1 fmt;
      str_pretty ")" c_1 fmt)

and name_full_name : name -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  join_with (no_generics c fmt) fmt self "::" (fun c_1 fmt elem ->
      let x_1 =
        match elem with
        | PeImpl impl_elem -> impl_elem_pretty impl_elem c_1 fmt
        | _ -> path_elem_pretty elem c_1 fmt
      in
      ())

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
            I.index_vec_get)
              (names : assoc_item_names).types type_id
          in
          match x_2 with
          | Some name -> trait_item_name_pretty name self fmt
          | _ -> k_1 ())
      | _ -> k_1 ())
  | _ -> k ()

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
          val_.type_decls (vtable : type_decl_ref).id
      in
      let k_1 = fun x_3 -> k x_3 in
      match x_2 with
      | Some val_1 -> (
          let x_4 = (val_1 : type_decl).kind in
          let k_2 = fun x_5 -> k_1 x_5 in
          match x_4 with
          | Struct fields -> (
              let x_6 = (val_1 : type_decl).src in
              let k_3 = fun x_7 -> k_2 x_7 in
              match x_6 with
              | VTableType (_, field_map, _) -> (
                  let x_10 =
                    (fun xs f -> List.find_opt f xs)
                      ((let module I = IdxPrims (FieldId) in
                       I.list_iter_enumerated)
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
                        I.index_vec_get)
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

and fmt_ctx_short_name : fmt_ctx -> item_id -> name option =
 fun self id ->
  let x = get_crate self in
  match x with
  | Some x_1 -> pairs_get x_1.short_names id
  | None -> None

and option_is_none : 'a0. 'a0 option -> bool =
 fun self ->
  not
    ((match self with
     | None -> 0
     | Some _ -> 1)
    = 1)

and option_unwrap_or : 'a0. 'a0 option -> 'a0 -> 'a0 =
 fun self default ->
  match self with
  | None -> default
  | Some x -> x

and generic_params_has_explicits : generic_params -> bool =
 fun self ->
  let k = fun () -> true in
  if List.is_empty (self : generic_params).regions then
    if List.is_empty (self : generic_params).types then
      not (List.is_empty (self : generic_params).const_generics)
    else k ()
  else k ()

and generic_params_pretty_params :
    generic_params -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let has_regions = not (List.is_empty (self : generic_params).regions) in
  let has_types = not (List.is_empty (self : generic_params).types) in
  (list region_param_pretty) c fmt ", " (self : generic_params).regions;
  let _ =
    if has_regions then if has_types then str_pretty ", " c fmt else () else ()
  in
  (list type_param_pretty) c fmt ", " (self : generic_params).types;
  let _ =
    if has_regions then
      let x_2 = (self : generic_params).const_generics in
      let x_3 = List.is_empty x_2 in
      if x_3 then () else str_pretty ", " c fmt
    else if has_types then
      let x = (self : generic_params).const_generics in
      let x_1 = List.is_empty x in
      if x_1 then () else str_pretty ", " c fmt
    else ()
  in
  (list const_generic_param_pretty)
    c fmt ", " (self : generic_params).const_generics

and generic_params_pretty_clauses :
    generic_params ->
    fmt_ctx ->
    Format.formatter ->
    bool ->
    string ->
    (fmt_ctx -> Format.formatter -> unit) ->
    unit =
 fun self c fmt first sep before ->
  let n_trait_clauses = List.length self.trait_clauses in
  join_with c fmt
    ((List.mapi (fun i x -> (i, x))) (Fun.id self.trait_clauses))
    ""
    (fun c_1 fmt x_1 ->
      let _ =
        if first then
          if
            (match x_1 with
            | x0, x1 -> x0)
            > 0
          then str_pretty sep c_1 fmt
          else ()
        else str_pretty sep c_1 fmt
      in
      before c_1 fmt;
      trait_param_pretty
        (match x_1 with
        | x0, x1 -> x1)
        c_1 fmt);
  join_with c fmt
    ((List.mapi (fun i x -> (i, x))) (Fun.id (self : generic_params).outlives))
    ""
    (fun c_2 fmt x_3 ->
      let i =
        match x_3 with
        | x0, x1 -> x0
      in
      let _ =
        if first then
          if n_trait_clauses + i > 0 then str_pretty sep c_2 fmt else ()
        else str_pretty sep c_2 fmt
      in
      before c_2 fmt;
      str_pretty "Outlives" c_2 fmt;
      usize_pretty i c_2 fmt;
      str_pretty ": (" c_2 fmt;
      (region_binder_pretty_as_for outlives_pred_pretty)
        (match x_3 with
        | x0, x1 -> x1)
        c_2 fmt;
      str_pretty ")" c_2 fmt);
  join_with c fmt
    ((List.mapi (fun i x -> (i, x))) (Fun.id self.trait_type_constraints))
    ""
    (fun c_3 fmt x_5 ->
      let i_1 =
        match x_5 with
        | x0, x1 -> x0
      in
      let _ =
        if first then
          if
            n_trait_clauses + List.length (self : generic_params).outlives + i_1
            > 0
          then str_pretty sep c_3 fmt
          else ()
        else str_pretty sep c_3 fmt
      in
      before c_3 fmt;
      str_pretty "TypeConstraint" c_3 fmt;
      usize_pretty i_1 c_3 fmt;
      str_pretty ": " c_3 fmt;
      (region_binder_pretty_as_for trait_type_constraint_pretty)
        (match x_5 with
        | x0, x1 -> x1)
        c_3 fmt)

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
  pretty_inner c_1 fmt (self : _ region_binder).binder_value

and bool_then_some : 'a0. bool -> 'a0 -> 'a0 option =
 fun self t -> if self then Some t else None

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
    if List.is_empty self.binder_regions then
      not (List.is_empty (self : _ region_binder).outlives)
    else true
  in
  if has_params then (
    str_pretty "for<" c fmt;
    region_binder_pretty_params self c fmt;
    str_pretty "> " c fmt)
  else ()

and variant_layout_pretty_variant :
    variant_layout -> fmt_ctx -> Format.formatter -> variant_id -> unit =
 fun self c fmt variant_id ->
  str_pretty "{" c fmt;
  let c_1 = increase_indent c fmt in
  join_with c_1 fmt
    ((let module I = IdxPrims (FieldId) in
     I.list_iter_enumerated)
       self.field_offsets)
    ""
    (fun c_2 fmt x_1 ->
      newline c_2 fmt;
      str_pretty "offset of " c_2 fmt;
      current_field_name c_2 fmt variant_id
        (match x_1 with
        | x0, x1 -> x0);
      str_pretty ": " c_2 fmt;
      offset_expr_pretty
        (match x_1 with
        | x0, x1 -> x1)
        c_2 fmt;
      str_pretty "," c_2 fmt);
  newline c_1 fmt;
  str_pretty "inhabited: " c_1 fmt;
  inhabited_predicate_pretty (self : variant_layout).inhabited c_1 fmt;
  str_pretty "," c_1 fmt;
  newline c_1 fmt;
  str_pretty "tagger: [" c_1 fmt;
  join_with c_1 fmt self.tagger ", " (fun c_3 fmt x_3 ->
      u64_pretty
        (match x_3 with
        | x0, x1 -> x0)
        c_3 fmt;
      str_pretty " := " c_3 fmt;
      integer_value_pretty
        (match x_3 with
        | x0, x1 -> x1)
        c_3 fmt);
  str_pretty "]," c_1 fmt;
  newline c fmt;
  str_pretty "}" c fmt

and attribute_unindented : attribute -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  match self with
  | AttrOpaque -> str_pretty "#[charon::opaque]" c fmt
  | AttrExclude -> str_pretty "#[charon::exclude]" c fmt
  | AttrRename name ->
      str_pretty "#[charon::rename(\"" c fmt;
      string_pretty name c fmt;
      str_pretty "\")]" c fmt
  | AttrVariantsPrefix prefix ->
      str_pretty "#[charon::variants_prefix(\"" c fmt;
      string_pretty prefix c fmt;
      str_pretty "\")]" c fmt
  | AttrVariantsSuffix suffix ->
      str_pretty "#[charon::variants_suffix(\"" c fmt;
      string_pretty suffix c fmt;
      str_pretty "\")]" c fmt
  | AttrTransparent -> str_pretty "#[charon::transparent]" c fmt
  | AttrIsContract (kind, target) ->
      str_pretty "#[charon::contract(kind = " c fmt;
      quoted c fmt (fun c_1 fmt -> string_pretty kind c_1 fmt);
      str_pretty ", for = " c fmt;
      quoted c fmt (fun c_2 fmt -> maybe_assoc_item_id_pretty target c_2 fmt);
      str_pretty ")]" c fmt
  | AttrHasContract (kind_1, contract) ->
      str_pretty "#[charon::has_contract(kind = " c fmt;
      quoted c fmt (fun c_3 fmt -> string_pretty kind_1 c_3 fmt);
      str_pretty ", contract = " c fmt;
      item_id_pretty (IdFun contract) c fmt;
      str_pretty ")]" c fmt
  | AttrDocComment comment ->
      join_with c fmt (string_lines comment) "\n" (fun c_4 fmt line ->
          str_pretty "///" c_4 fmt;
          str_pretty line c_4 fmt)
  | AttrBuiltin kind_2 ->
      str_pretty "#[" c fmt;
      rustc_attribute_kind_pretty kind_2 c fmt;
      str_pretty "]" c fmt
  | AttrUnknown attr ->
      str_pretty "#[" c fmt;
      raw_attribute_pretty attr c fmt;
      str_pretty "]" c fmt

and constant_expr_format_as_match_pattern :
    constant_expr -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  let x = constant_expr_kind self in
  match x with
  | CDiscriminant (x_1, x_2) ->
      fmt_ctx_enum_variant c fmt (x_1 : type_decl_ref).id x_2
  | _ -> constant_expr_pretty self c fmt

and binder_trait_assoc_ty_name : trait_assoc_ty binder -> trait_item_name =
 fun self -> ((self : _ binder).binder_value : trait_assoc_ty).name

and binder_trait_method_name : trait_method binder -> trait_item_name =
 fun self -> ((self : _ binder).binder_value : trait_method).name

and binder_pretty_with :
    'a0.
    'a0 binder ->
    fmt_ctx ->
    Format.formatter ->
    (fmt_ctx -> Format.formatter -> 'a0 -> unit) ->
    unit =
 fun self c fmt pretty_inner ->
  let c_1 = push_params c fmt self.binder_params in
  generic_params_pretty_single_line self.binder_params c_1 fmt;
  pretty_inner c_1 fmt (self : _ binder).binder_value

and poly_trait_ref_trait_proof :
    poly_trait_ref -> trait_clause_id -> fmt_ctx -> Format.formatter -> unit =
 fun self id c fmt ->
  region_binder_pretty_as_for_with self c fmt (fun c_1 fmt trait_ref ->
      str_pretty "proof " c_1 fmt;
      trait_clause_id_format_as_implied id c_1 fmt;
      str_pretty ": (" c_1 fmt;
      trait_decl_ref_format_as_pred trait_ref.trait_decl_ref c_1 fmt;
      str_pretty ") = " c_1 fmt;
      trait_ref_pretty trait_ref c_1 fmt)

and option_map : 'a0 'a1. 'a0 option -> ('a0 -> 'a1) -> 'a1 option =
 fun self f ->
  match self with
  | None -> None
  | Some x -> Some (f x)

and type_source_as_builtin : type_source -> builtin_adt option =
 fun self ->
  match self with
  | BuiltinType x -> Some x
  | _ -> None

and option_ref_copied : 'a0. 'a0 option -> 'a0 option =
 fun self ->
  match self with
  | None -> None
  | Some x -> Some x

and attribute_is_doc_comment : attribute -> bool =
 fun self ->
  match self with
  | AttrDocComment _ -> true
  | _ -> false

and locals_is_return_or_arg : locals -> local_id -> bool =
 fun self lid -> local_id_index lid <= self.arg_count

and option_or : 'a0. 'a0 option -> 'a0 option -> 'a0 option =
 fun self optb ->
  match self with
  | None -> optb
  | Some _ -> self

and trait_decl_ref_format_as_pred :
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
        ty_pretty self_ty_1 c fmt;
        str_pretty ": " c fmt;
        trait_decl_ref_pretty pred c fmt
  in
  x_1

and generic_params_pretty_single_line :
    generic_params -> fmt_ctx -> Format.formatter -> unit =
 fun self c fmt ->
  if generic_params_is_empty self then ()
  else (
    str_pretty "<" c fmt;
    generic_params_pretty_params self c fmt;
    generic_params_pretty_clauses self c fmt
      (not (generic_params_has_explicits self))
      ", "
      (fun x_1 fmt -> ());
    str_pretty ">" c fmt)

and trait_ref_dyn_clause_id : trait_ref -> trait_clause_id =
 fun self ->
  let x = (self : trait_ref_contents).kind in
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
  let x = (self : trait_ref_contents).kind in
  match x with
  | ParentClause (x_1, x_2, _) ->
      trait_clause_id_format_as_implied x_2 c fmt;
      str_pretty "::" c fmt;
      trait_ref_dyn_clause_path x_1 c fmt
  | _ -> ()

and generic_params_is_empty : generic_params -> bool =
 fun self -> generic_params_len self = 0

and type_decl_ref_new :
    type_decl_id -> generic_args -> builtin_adt option -> type_decl_ref =
 fun id generics builtin -> ({ id; generics; builtin } : type_decl_ref)

and generic_params_len : generic_params -> int =
 fun self ->
  List.length (self : generic_params).regions
  + List.length (self : generic_params).types
  + List.length (self : generic_params).const_generics
  + List.length self.trait_clauses
  + List.length (self : generic_params).outlives
  + List.length self.trait_type_constraints

and assoc_const_id_index (id : assoc_const_id) : int = AssocConstId.to_int id
and assoc_type_id_index (id : assoc_type_id) : int = AssocTypeId.to_int id
and branch_id_index (id : branch_id) : int = BranchId.to_int id
and disambiguator_index (id : disambiguator) : int = Disambiguator.to_int id

and disambiguator_is_zero (id : disambiguator) : bool =
  Disambiguator.to_int id = 0

and field_id_index (id : field_id) : int = FieldId.to_int id
and field_id_new (i : int) : field_id = FieldId.of_int i
and fun_decl_id_index (id : fun_decl_id) : int = FunDeclId.to_int id
and global_decl_id_index (id : global_decl_id) : int = GlobalDeclId.to_int id
and local_id_index (id : local_id) : int = LocalId.to_int id
and local_id_new (i : int) : local_id = LocalId.of_int i
and local_id_is_zero (id : local_id) : bool = LocalId.to_int id = 0
and region_id_index (id : region_id) : int = RegionId.to_int id
and trait_clause_id_index (id : trait_clause_id) : int = TraitClauseId.to_int id
and trait_decl_id_index (id : trait_decl_id) : int = TraitDeclId.to_int id
and trait_impl_id_index (id : trait_impl_id) : int = TraitImplId.to_int id
and trait_method_id_index (id : trait_method_id) : int = TraitMethodId.to_int id

and trait_type_constraint_id_index (id : trait_type_constraint_id) : int =
  TraitTypeConstraintId.to_int id

and type_decl_id_index (id : type_decl_id) : int = TypeDeclId.to_int id

and ullbc_block_id_index (id : Generated_UllbcAst.block_id) : int =
  Generated_UllbcAst.BlockId.to_int id

and variant_id_index (id : variant_id) : int = VariantId.to_int id
