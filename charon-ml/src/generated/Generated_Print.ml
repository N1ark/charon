(** WARNING: this file is partially auto-generated. Do not edit `Print.ml` by
    hand. Edit `generate_ml/templates/Print.ml` instead, or improve the code
    generation tool so avoid the need for hand-writing things.

    `generate_ml/templates/Print.ml` contains the manual definitions and some
    `(* __REPLACEn__ *)` comments. These comments are replaced by auto-generated
    definitions by running `make generate-asts` in the crate root. The
    code-generation code is in `charon/src/bin/generate-asts`. *)

open Values
open Types
open Expressions
open GAst
open Generated_UllbcAst
open Generated_LlbcAst
open TypesUtils
open GAstUtils
include PrintUtils

let rec translated_crate_pretty : translated_crate -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  (match self.entry_point with
  | Some x1 ->
      str_pretty "// Entry point: " c out;
      fun_decl_ref_pretty x1 c out;
      str_pretty "\n\n" c out
  | _ -> ());
  match self.declarations with
  | None ->
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (TypeDeclId) in
         I.indexed_map_iter)
           self.type_decls)
        ""
        (fun x5 x6 x7 ->
          type_decl_pretty x7 x5 x6;
          str_pretty "\n\n" x5 x6);
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (GlobalDeclId) in
         I.indexed_map_iter)
           self.global_decls)
        ""
        (fun x9 x10 x11 ->
          global_decl_pretty x11 x9 x10;
          str_pretty "\n\n" x9 x10);
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (TraitDeclId) in
         I.indexed_map_iter)
           self.trait_decls)
        ""
        (fun x13 x14 x15 ->
          trait_decl_pretty x15 x13 x14;
          str_pretty "\n\n" x13 x14);
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (TraitImplId) in
         I.indexed_map_iter)
           self.trait_impls)
        ""
        (fun x17 x18 x19 ->
          trait_impl_pretty x19 x17 x18;
          str_pretty "\n\n" x17 x18);
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (FunDeclId) in
         I.indexed_map_iter)
           self.fun_decls)
        ""
        (fun x21 x22 x23 ->
          fun_decl_pretty x23 x21 x22;
          str_pretty "\n\n" x21 x22)
  | Some x3 ->
      fmt_ctx_join_with c out x3 "" (fun x25 x26 x27 ->
          fmt_ctx_join_with x25 x26 (declaration_group_get_ids x27) ""
            (fun x29 x30 x31 ->
              let x34 =
                match translated_crate_get_item self x31 with
                | None ->
                    str_pretty "Missing decl: " x29 x30;
                    item_id_pretty x31 x29 x30;
                    str_pretty "\n\n" x29 x30
                | Some x33 ->
                    item_ref_pretty x33 x29 x30;
                    str_pretty "\n\n" x29 x30
              in
              ()))

and pp_translated_crate (env : fmt_ctx) (fmt : Format.formatter)
    (x : translated_crate) : unit =
  translated_crate_pretty x env fmt

and assoc_const_id_pretty : assoc_const_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (assoc_const_id_index self) c out

and pp_assoc_const_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_const_id) : unit =
  assoc_const_id_pretty x env fmt

and assoc_type_id_pretty : assoc_type_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (assoc_type_id_index self) c out

and pp_assoc_type_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_type_id) : unit =
  assoc_type_id_pretty x env fmt

and const_generic_var_id_pretty :
    const_generic_var_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (const_generic_var_id_index self) c out

and pp_const_generic_var_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : const_generic_var_id) : unit =
  const_generic_var_id_pretty x env fmt

and disambiguator_pretty : disambiguator -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (disambiguator_index self) c out

and pp_disambiguator (env : fmt_ctx) (fmt : Format.formatter)
    (x : disambiguator) : unit =
  disambiguator_pretty x env fmt

and field_id_pretty : field_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (field_id_index self) c out

and pp_field_id (env : fmt_ctx) (fmt : Format.formatter) (x : field_id) : unit =
  field_id_pretty x env fmt

and region_id_pretty : region_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (region_id_index self) c out

and pp_region_id (env : fmt_ctx) (fmt : Format.formatter) (x : region_id) : unit
    =
  region_id_pretty x env fmt

and trait_clause_id_pretty : trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (trait_clause_id_index self) c out

and pp_trait_clause_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_clause_id) : unit =
  trait_clause_id_pretty x env fmt

and trait_method_id_pretty : trait_method_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (trait_method_id_index self) c out

and pp_trait_method_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_method_id) : unit =
  trait_method_id_pretty x env fmt

and trait_type_constraint_id_pretty :
    trait_type_constraint_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (trait_type_constraint_id_index self) c out

and pp_trait_type_constraint_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint_id) : unit =
  trait_type_constraint_id_pretty x env fmt

and type_var_id_pretty : type_var_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (type_var_id_index self) c out

and pp_type_var_id (env : fmt_ctx) (fmt : Format.formatter) (x : type_var_id) :
    unit =
  type_var_id_pretty x env fmt

and ullbc_block_id_pretty :
    Generated_UllbcAst.block_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (ullbc_block_id_index self) c out

and pp_ullbc_block_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.block_id) : unit =
  ullbc_block_id_pretty x env fmt

and variant_id_pretty : variant_id -> fmt_ctx -> output -> unit =
 fun self c out -> usize_pretty (variant_id_index self) c out

and pp_variant_id (env : fmt_ctx) (fmt : Format.formatter) (x : variant_id) :
    unit =
  variant_id_pretty x env fmt

and abort_kind_pretty : abort_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty
    (match self with
    | AbortPanic -> "panic"
    | AbortUndefinedBehavior -> "undefined_behavior"
    | AbortUnwindTerminate x -> (
        match x with
        | Abi -> "unwind_terminate(abi)"
        | InCleanup -> "unwind_terminate(in_cleanup)"))
    c out

and pp_abort_kind (env : fmt_ctx) (fmt : Format.formatter) (x : abort_kind) :
    unit =
  abort_kind_pretty x env fmt

and rustc_extern_abi_pretty : rustc_extern_abi -> fmt_ctx -> output -> unit =
 fun self c out -> str_pretty (rustc_extern_abi_rust_name self) c out

and pp_rustc_extern_abi (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_extern_abi) : unit =
  rustc_extern_abi_pretty x env fmt

and builtin_assert_kind_pretty :
    builtin_assert_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty
    (match self with
    | BoundsCheck (len, index) -> "bounds_check"
    | Overflow (x, x1, x2) -> "overflow"
    | OverflowNeg x3 -> "overflow_neg"
    | DivisionByZero x4 -> "division_by_zero"
    | RemainderByZero x5 -> "remainder_by_zero"
    | MisalignedPointerDereference (required, found) ->
        "misaligned_pointer_dereference"
    | NullPointerDereference -> "null_pointer_dereference"
    | NullReferenceCreated -> "null_reference_created"
    | InvalidEnumConstruction x6 -> "invalid_enum_construction"
    | ResumedAfterReturn -> "resumed_after_return"
    | ResumedAfterPanic -> "resumed_after_panic"
    | ResumedAfterDrop -> "resumed_after_drop")
    c out

and pp_builtin_assert_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : builtin_assert_kind) : unit =
  builtin_assert_kind_pretty x env fmt

and item_id_pretty : item_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  match fmt_ctx_get_crate c with
  | None -> (
      match self with
      | IdType x2 ->
          str_pretty "@Adt" c out;
          usize_pretty (type_decl_id_index x2) c out
      | IdTraitDecl x3 ->
          str_pretty "@TraitDecl" c out;
          usize_pretty (trait_decl_id_index x3) c out
      | IdTraitImpl x4 ->
          str_pretty "@TraitImpl" c out;
          usize_pretty (trait_impl_id_index x4) c out
      | IdFun x5 ->
          str_pretty "@Fun" c out;
          usize_pretty (fun_decl_id_index x5) c out
      | IdGlobal x6 ->
          str_pretty "@Global" c out;
          usize_pretty (global_decl_id_index x6) c out)
  | Some x1 -> name_pretty (translated_crate_item_short_name x1 self) c out

and pp_item_id (env : fmt_ctx) (fmt : Format.formatter) (x : item_id) : unit =
  item_id_pretty x env fmt

and maybe_assoc_item_id_pretty :
    maybe_assoc_item_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ItemFree x -> item_id_pretty x c out
  | ItemAssoc (x1, x2) ->
      item_id_pretty (IdTraitDecl x1) c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_item_name c out x1 x2

and pp_maybe_assoc_item_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : maybe_assoc_item_id) : unit =
  maybe_assoc_item_id_pretty x env fmt

and item_ref_pretty : item_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ItemType x -> (ref_pretty type_decl_pretty) x c out
  | ItemFun x1 -> (ref_pretty fun_decl_pretty) x1 c out
  | ItemGlobal x2 -> (ref_pretty global_decl_pretty) x2 c out
  | ItemTraitDecl x3 -> (ref_pretty trait_decl_pretty) x3 c out
  | ItemTraitImpl x4 -> (ref_pretty trait_impl_pretty) x4 c out

and pp_item_ref (env : fmt_ctx) (fmt : Format.formatter) (x : item_ref) : unit =
  item_ref_pretty x env fmt

and assertion_pretty : assertion -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "assert(" c out;
  operand_pretty self.cond c out;
  str_pretty " == " c out;
  bool_pretty self.expected c out;
  str_pretty ")" c out;
  match self.check_kind with
  | Some x1 ->
      str_pretty " (" c out;
      builtin_assert_kind_pretty x1 c out;
      str_pretty ")" c out
  | _ -> ()

and pp_assertion (env : fmt_ctx) (fmt : Format.formatter) (x : assertion) : unit
    =
  assertion_pretty x env fmt

and overflow_mode_pretty : overflow_mode -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | OPanic -> str_pretty "panic" c out
  | OUB -> str_pretty "ub" c out
  | OWrap -> str_pretty "wrap" c out

and pp_overflow_mode (env : fmt_ctx) (fmt : Format.formatter)
    (x : overflow_mode) : unit =
  overflow_mode_pretty x env fmt

and binop_pretty : binop -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | BitXor -> str_pretty "^" c out
  | BitAnd -> str_pretty "&" c out
  | BitOr -> str_pretty "|" c out
  | Eq -> str_pretty "==" c out
  | Lt -> str_pretty "<" c out
  | Le -> str_pretty "<=" c out
  | Ne -> str_pretty "!=" c out
  | Ge -> str_pretty ">=" c out
  | Gt -> str_pretty ">" c out
  | Add x ->
      overflow_mode_pretty x c out;
      str_pretty ".+" c out
  | Sub x1 ->
      overflow_mode_pretty x1 c out;
      str_pretty ".-" c out
  | Mul x2 ->
      overflow_mode_pretty x2 c out;
      str_pretty ".*" c out
  | Div x3 ->
      overflow_mode_pretty x3 c out;
      str_pretty "./" c out
  | Rem x4 ->
      overflow_mode_pretty x4 c out;
      str_pretty ".%" c out
  | Shl x5 ->
      overflow_mode_pretty x5 c out;
      str_pretty ".<<" c out
  | Shr x6 ->
      overflow_mode_pretty x6 c out;
      str_pretty ".>>" c out
  | Cmp -> str_pretty "cmp" c out

and pp_binop (env : fmt_ctx) (fmt : Format.formatter) (x : binop) : unit =
  binop_pretty x env fmt

and llbc_block_pretty : Generated_LlbcAst.block -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with c out (self : Generated_LlbcAst.block).statements ""
    (fun x1 x2 x3 ->
      if llbc_statement_is_printed x3 x1 then (
        fmt_ctx_newline x1 x2;
        llbc_statement_pretty x3 x1 x2))

and pp_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block) : unit =
  llbc_block_pretty x env fmt

and ullbc_block_pretty : Generated_UllbcAst.block -> fmt_ctx -> output -> unit =
 fun self c out ->
  (fmt_ctx_list ullbc_statement_pretty)
    c out "" (self : Generated_UllbcAst.block).statements;
  terminator_pretty self.terminator c out;
  str_pretty ";" c out

and pp_ullbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.block) : unit =
  ullbc_block_pretty x env fmt

and body_pretty : body -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_newline c out;
  let x4 =
    match self with
    | UnstructuredBody x ->
        str_pretty "{" c out;
        gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty x
          (fmt_ctx_increase_indent c)
          out;
        fmt_ctx_newline c out;
        str_pretty "}" c out
    | StructuredBody x1 ->
        str_pretty "{" c out;
        gexpr_body_llbc_block_pretty x1 (fmt_ctx_increase_indent c) out;
        fmt_ctx_newline c out;
        str_pretty "}" c out
    | TargetDispatchBody x2 ->
        str_pretty "= target_dispatch {" c out;
        fmt_ctx_join_with (fmt_ctx_increase_indent c) out x2 "" (fun x6 x7 x8 ->
            fmt_ctx_newline x6 x7;
            string_pretty (fst x8) x6 x7;
            str_pretty " => " x6 x7;
            fun_decl_ref_pretty (snd x8) x6 x7;
            str_pretty "," x6 x7);
        fmt_ctx_newline c out;
        str_pretty "}" c out
    | ExternBody (symbol, definition) ->
        str_pretty "= <extern:" c out;
        string_pretty symbol c out;
        str_pretty ">" c out;
        let x12 =
          match definition with
          | StronglyLinked x9 ->
              str_pretty " linked(strong) to " c out;
              fun_decl_ref_pretty x9 c out
          | WeaklyLinked x10 ->
              str_pretty " linked(weak) to " c out;
              (fmt_ctx_list fun_decl_ref_pretty) c out ", " x10
          | AllocatorShim x11 ->
              str_pretty " linked(alloc) to " c out;
              fun_decl_ref_pretty x11 c out
          | Unlinked -> ()
        in
        ()
    | IntrinsicBody (name, arg_names, fallback, fallback_is_spec) -> (
        str_pretty "= <intrinsic:" c out;
        string_pretty name c out;
        str_pretty ">" c out;
        match fallback with
        | Some x14 ->
            str_pretty " with fallback" c out;
            if fallback_is_spec then str_pretty " (spec)" c out;
            str_pretty " " c out;
            fun_decl_ref_pretty x14 c out
        | _ -> ())
    | OpaqueBody -> str_pretty "= <opaque>" c out
    | MissingBody -> str_pretty "= <missing>" c out
    | ErrorBody x3 ->
        str_pretty "= error(\"" c out;
        string_pretty x3.msg c out;
        str_pretty "\")" c out
  in
  ()

and pp_body (env : fmt_ctx) (fmt : Format.formatter) (x : body) : unit =
  body_pretty x env fmt

and call_pretty : call -> fmt_ctx -> output -> unit =
 fun self c out ->
  fn_operand_pretty self.func c out;
  str_pretty "(" c out;
  (fmt_ctx_list operand_pretty) c out ", " (self : call).args;
  str_pretty ")" c out

and pp_call (env : fmt_ctx) (fmt : Format.formatter) (x : call) : unit =
  call_pretty x env fmt

and asm_register_pretty : asm_register -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Explicit x -> fmt_ctx_quoted c out (fun x3 x4 -> ustr_pretty x x3 x4)
  | Class x1 -> ustr_pretty x1 c out

and pp_asm_register (env : fmt_ctx) (fmt : Format.formatter) (x : asm_register)
    : unit =
  asm_register_pretty x env fmt

and asm_operand_pretty : asm_operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | In (reg, value) ->
      str_pretty "in(" c out;
      asm_register_pretty reg c out;
      str_pretty ") " c out;
      operand_pretty value c out
  | Out (reg1, late, place) ->
      str_pretty (if late then "lateout" else "out") c out;
      str_pretty "(" c out;
      asm_register_pretty reg1 c out;
      str_pretty ") " c out;
      let x5 =
        match place with
        | None -> str_pretty "_" c out
        | Some x4 -> place_pretty x4 c out
      in
      ()
  | InOut (reg2, late1, in_value, out_place) ->
      str_pretty (if late1 then "inlateout" else "inout") c out;
      str_pretty "(" c out;
      asm_register_pretty reg2 c out;
      str_pretty ") " c out;
      operand_pretty in_value c out;
      str_pretty " => " c out;
      let x8 =
        match out_place with
        | None -> str_pretty "_" c out
        | Some x7 -> place_pretty x7 c out
      in
      ()
  | Const x ->
      str_pretty "const " c out;
      constant_expr_pretty x c out
  | SymFn x1 ->
      str_pretty "sym " c out;
      fn_ptr_pretty x1 c out
  | SymStatic x2 ->
      str_pretty "sym " c out;
      global_decl_ref_pretty x2 c out
  | Label x3 ->
      str_pretty "label(branch " c out;
      usize_pretty (branch_id_index x3) c out;
      str_pretty ")" c out

and pp_asm_operand (env : fmt_ctx) (fmt : Format.formatter) (x : asm_operand) :
    unit =
  asm_operand_pretty x env fmt

and inline_asm_pretty : inline_asm -> fmt_ctx -> output -> unit =
 fun self c out ->
  let options = self.options in
  let flags =
    List.filter
      (fun x2 -> fst x2)
      [
        (options.pure, "pure");
        (options.nomem, "nomem");
        (options.readonly, "readonly");
        (options.preserves_flags, "preserves_flags");
        (options.noreturn, "noreturn");
        (options.nostack, "nostack");
        (options.att_syntax, "att_syntax");
        (options.may_unwind, "may_unwind");
      ]
  in
  str_pretty
    (match (self : inline_asm).kind with
    | Asm -> "asm"
    | NakedAsm -> "naked_asm")
    c out;
  str_pretty "!(" c out;
  fmt_ctx_quoted c out (fun x5 x6 ->
      fmt_ctx_join_with x5 x6 self.template "" (fun x8 x9 x10 ->
          asm_template_piece_pretty x10 x8 x9));
  fmt_ctx_join_with c out self.operands "" (fun x13 x14 x15 ->
      str_pretty ", " x13 x14;
      asm_operand_pretty x15 x13 x14);
  if
    not
      (match flags with
      | [] -> true
      | _ -> false)
  then (
    str_pretty ", options(" c out;
    fmt_ctx_join_with c out flags ", " (fun x17 x18 x19 ->
        (ref_pretty str_pretty) (snd x19) x17 x18);
    str_pretty ")" c out);
  str_pretty ")" c out

and pp_inline_asm (env : fmt_ctx) (fmt : Format.formatter) (x : inline_asm) :
    unit =
  inline_asm_pretty x env fmt

and asm_template_piece_pretty : asm_template_piece -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  match self with
  | AsmTemplateText x ->
      fmt_ctx_join_with c out (str_chars x) "" (fun x3 x4 x5 ->
          if x5 = Uchar.of_int 123 then char_pretty x5 x3 x4
          else if x5 = Uchar.of_int 125 then char_pretty x5 x3 x4;
          char_pretty x5 x3 x4)
  | AsmTemplatePlaceholder (operand_id, modifier, span) ->
      str_pretty "{" c out;
      usize_pretty (asm_operand_id_index operand_id) c out;
      (match modifier with
      | Some x6 ->
          str_pretty ":" c out;
          char_pretty x6 c out
      | _ -> ());
      str_pretty "}" c out

and pp_asm_template_piece (env : fmt_ctx) (fmt : Format.formatter)
    (x : asm_template_piece) : unit =
  asm_template_piece_pretty x env fmt

and unsizing_metadata_pretty : unsizing_metadata -> fmt_ctx -> output -> unit =
 fun self c out ->
  let k = fun tref -> trait_ref_pretty tref c out in
  match self with
  | MetaLength x -> constant_expr_pretty x c out
  | MetaVTable (x1, x2) -> constant_expr_pretty x2 c out
  | MetaVTableUpcast x3 ->
      str_pretty " at [" c out;
      (fmt_ctx_list field_id_pretty) c out ", " x3;
      str_pretty "]" c out
  | MetaUnsizeClause x4 -> k x4
  | MetaCoerceUnsizedClause x5 -> k x5

and pp_unsizing_metadata (env : fmt_ctx) (fmt : Format.formatter)
    (x : unsizing_metadata) : unit =
  unsizing_metadata_pretty x env fmt

and cast_kind_pretty : cast_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | CastScalar x ->
      str_pretty "cast<" c out;
      scalar_type_pretty x c out;
      str_pretty ">" c out
  | CastRawPtr x1 ->
      str_pretty "cast<" c out;
      ty_pretty x1 c out;
      str_pretty ">" c out
  | CastPtrExposeProvenance x2 ->
      str_pretty "cast_expose<" c out;
      integer_type_pretty x2 c out;
      str_pretty ">" c out
  | CastPtrWithExposedProvenance x3 ->
      str_pretty "cast_with_exposed<" c out;
      ty_pretty x3 c out;
      str_pretty ">" c out
  | CastFnDefToFnPtr -> str_pretty "fn_def_to_fn_ptr" c out
  | CastFnPtrToUnsafe -> str_pretty "fn_ptr_to_unsafe" c out
  | CastSubtype x4 ->
      str_pretty "subtype<" c out;
      ty_pretty x4 c out;
      str_pretty ">" c out
  | CastUnsize (x5, x6, x7) ->
      str_pretty "unsize_cast<" c out;
      ty_pretty x5 c out;
      str_pretty ", " c out;
      unsizing_metadata_pretty x6 c out;
      str_pretty ">" c out
  | CastTransmute x8 ->
      str_pretty "transmute<" c out;
      ty_pretty x8 c out;
      str_pretty ">" c out
  | CastBoxDerefTransmute x9 ->
      str_pretty "box_deref_transmute<" c out;
      ty_pretty x9 c out;
      str_pretty ">" c out
  | CastConcretize (x10, x11) ->
      str_pretty "concretize<" c out;
      ty_pretty x10 c out;
      str_pretty ">" c out

and pp_cast_kind (env : fmt_ctx) (fmt : Format.formatter) (x : cast_kind) : unit
    =
  cast_kind_pretty x env fmt

and de_bruijn_var_trait_clause_id_pretty :
    trait_clause_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  (bound_var trait_clause_id_pretty)
    c out self "TraitClause"
    (fun x1 x2 ->
      (let module I = IdxPrims (TraitClauseId) in
      I.index_vec_get)
        x1.trait_clauses x2)
    (fun x5 -> None)

and pp_de_bruijn_var_trait_clause_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_clause_id de_bruijn_var) : unit =
  de_bruijn_var_trait_clause_id_pretty x env fmt

and de_bruijn_var_const_generic_var_id_pretty :
    const_generic_var_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  (bound_var const_generic_var_id_pretty)
    c out self "@ConstGeneric"
    (fun x1 x2 ->
      (let module I = IdxPrims (ConstGenericVarId) in
      I.index_vec_get)
        (x1 : generic_params).const_generics x2)
    (fun x5 -> Some (x5 : const_generic_param).name)

and pp_de_bruijn_var_const_generic_var_id (env : fmt_ctx)
    (fmt : Format.formatter) (x : const_generic_var_id de_bruijn_var) : unit =
  de_bruijn_var_const_generic_var_id_pretty x env fmt

and de_bruijn_var_region_id_pretty :
    region_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  (bound_var region_id_pretty)
    c out self "'_"
    (fun x1 x2 ->
      (let module I = IdxPrims (RegionId) in
      I.index_vec_get)
        (x1 : generic_params).regions x2)
    (fun x5 -> (x5 : region_param).name)

and pp_de_bruijn_var_region_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : region_id de_bruijn_var) : unit =
  de_bruijn_var_region_id_pretty x env fmt

and de_bruijn_var_type_var_id_pretty :
    type_var_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  (bound_var type_var_id_pretty)
    c out self "@Type"
    (fun x1 x2 ->
      (let module I = IdxPrims (TypeVarId) in
      I.index_vec_get)
        (x1 : generic_params).types x2)
    (fun x5 -> Some (x5 : type_param).name)

and pp_de_bruijn_var_type_var_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : type_var_id de_bruijn_var) : unit =
  de_bruijn_var_type_var_id_pretty x env fmt

and const_generic_param_pretty :
    const_generic_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "const " c out;
  string_pretty (self : const_generic_param).name c out;
  str_pretty " : " c out;
  ty_pretty (self : const_generic_param).ty c out

and pp_const_generic_param (env : fmt_ctx) (fmt : Format.formatter)
    (x : const_generic_param) : unit =
  const_generic_param_pretty x env fmt

and declaration_group_pretty : declaration_group -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | TypeGroup x ->
      str_pretty "Type decls group: " c out;
      (g_declaration_group_pretty type_decl_id_pretty) x c out
  | FunGroup x1 ->
      str_pretty "Fun decls group: " c out;
      (g_declaration_group_pretty fun_decl_id_pretty) x1 c out
  | GlobalGroup x2 ->
      str_pretty "Global decls group: " c out;
      (g_declaration_group_pretty global_decl_id_pretty) x2 c out
  | TraitDeclGroup x3 ->
      str_pretty "Trait decls group: " c out;
      (g_declaration_group_pretty trait_decl_id_pretty) x3 c out
  | TraitImplGroup x4 ->
      str_pretty "Trait impls group: " c out;
      (g_declaration_group_pretty trait_impl_id_pretty) x4 c out
  | MixedGroup x5 ->
      str_pretty "Mixed group: " c out;
      (g_declaration_group_pretty item_id_pretty) x5 c out

and pp_declaration_group (env : fmt_ctx) (fmt : Format.formatter)
    (x : declaration_group) : unit =
  declaration_group_pretty x env fmt

and discriminator_pretty : discriminator -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Known x -> fmt_ctx_current_variant_name c out x
  | Invalid -> str_pretty "invalid" c out
  | Branch (offset, int_ty, children, fallback) ->
      str_pretty "read at offset " c out;
      offset_expr_pretty offset c out;
      str_pretty " { " c out;
      fmt_ctx_join_with c out children "" (fun x2 x3 x4 ->
          let range = fst x4 in
          if range.range_start = range.range_end then
            integer_value_pretty range.range_start x2 x3
          else (
            integer_value_pretty range.range_start x2 x3;
            str_pretty "..=" x2 x3;
            integer_value_pretty range.range_end x2 x3);
          str_pretty " => " x2 x3;
          discriminator_pretty (snd x4) x2 x3;
          str_pretty ", " x2 x3);
      str_pretty "_ => " c out;
      discriminator_pretty fallback c out;
      str_pretty " }" c out

and pp_discriminator (env : fmt_ctx) (fmt : Format.formatter)
    (x : discriminator) : unit =
  discriminator_pretty x env fmt

and dyn_predicate_pretty : dyn_predicate -> fmt_ctx -> output -> unit =
 fun self c out ->
  let params = self.binder.binder_params in
  let c1 = fmt_ctx_push_params c params in
  let types = (params : generic_params).types in
  let trait_clauses = params.trait_clauses in
  let outlives = (params : generic_params).outlives in
  if List.length types > 1 then (
    str_pretty "exists<" c1 out;
    (fmt_ctx_list type_param_pretty)
      c1 out ", "
      (List.filteri (fun i _ -> i >= 1) types);
    str_pretty "> " c1 out);
  fmt_ctx_join_with c1 out trait_clauses " + " (fun x10 x11 x12 ->
      let cstrs =
        List.filter
          (fun x17 ->
            trait_ref_dyn_clause_id
              (x17 : _ region_binder).binder_value.trait_ref
            = x12.clause_id)
          params.trait_type_constraints
      in
      let pred =
        snd
          (trait_decl_ref_split_self (x12.trait : _ region_binder).binder_value)
      in
      let has_generics =
        if generic_args_has_explicits (pred : trait_decl_ref).generics then true
        else
          not
            (match cstrs with
            | [] -> true
            | _ -> false)
      in
      let c2 = fmt_ctx_push_bound_regions x10 x12.trait.binder_regions in
      region_binder_pretty_for x12.trait c2 x11;
      trait_decl_id_pretty (pred : trait_decl_ref).id c2 x11;
      let x20 =
        if has_generics then (
          str_pretty "<" c2 x11;
          generic_args_pretty_explicits (pred : trait_decl_ref).generics c2 x11)
      in
      if generic_args_has_explicits (pred : trait_decl_ref).generics then
        if
          not
            (match cstrs with
            | [] -> true
            | _ -> false)
        then str_pretty ", " x10 x11;
      fmt_ctx_join_with x10 x11 cstrs ", " (fun x24 x25 x26 ->
          let c6 = fmt_ctx_push_bound_regions x24 x26.binder_regions in
          let cstr = (x26 : _ region_binder).binder_value in
          trait_ref_dyn_clause_path cstr.trait_ref c6 x25;
          fmt_ctx_assoc_type_name c6 x25
            (trait_ref_trait_id cstr.trait_ref)
            cstr.type_id;
          str_pretty " = " c6 x25;
          ty_pretty (cstr : trait_type_constraint).ty c6 x25);
      if has_generics then str_pretty ">" x10 x11);
  if
    match trait_clauses with
    | [] -> true
    | _ -> false
  then ()
  else if
    List.exists
      (fun x3 ->
        not (region_is_erased (snd (x3 : _ region_binder).binder_value)))
      outlives
  then str_pretty " + " c1 out;
  fmt_ctx_join_with c1 out
    (List.filter
       (fun x35 ->
         not (region_is_erased (snd (x35 : _ region_binder).binder_value)))
       outlives)
    " + "
    (fun x37 x38 x39 ->
      region_binder_pretty_as_for_with x39 x37 x38 (fun x41 x42 x43 ->
          region_pretty (snd x43) x41 x42))

and pp_dyn_predicate (env : fmt_ctx) (fmt : Format.formatter)
    (x : dyn_predicate) : unit =
  dyn_predicate_pretty x env fmt

and field_pretty : field -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.field_name c out;
  str_pretty ": " c out;
  ty_pretty self.field_ty c out

and pp_field (env : fmt_ctx) (fmt : Format.formatter) (x : field) : unit =
  field_pretty x env fmt

and float_type_pretty : float_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty
    (match self with
    | F16 -> "f16"
    | F32 -> "f32"
    | F64 -> "f64"
    | F128 -> "f128")
    c out

and pp_float_type (env : fmt_ctx) (fmt : Format.formatter) (x : float_type) :
    unit =
  float_type_pretty x env fmt

and float_value_pretty : float_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.float_value c out;
  float_type_pretty self.float_ty c out

and pp_float_value (env : fmt_ctx) (fmt : Format.formatter) (x : float_value) :
    unit =
  float_value_pretty x env fmt

and fn_operand_pretty : fn_operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | FnOpRegular x -> fn_ptr_pretty x c out
  | FnOpDynamic (x1, x2) ->
      str_pretty "(" c out;
      operand_pretty x1 c out;
      str_pretty ")" c out;
      region_args_pretty x2 c out

and pp_fn_operand (env : fmt_ctx) (fmt : Format.formatter) (x : fn_operand) :
    unit =
  fn_operand_pretty x env fmt

and fn_ptr_pretty : fn_ptr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x4 =
    match (self : fn_ptr).kind with
    | Fun x1 -> fun_decl_id_pretty x1 c out
    | TraitMethod (x2, x3) ->
        trait_ref_pretty x2 c out;
        str_pretty "::" c out;
        fmt_ctx_method_name c out (trait_ref_trait_id x2) x3
  in
  generic_args_pretty (self : fn_ptr).generics c out

and pp_fn_ptr (env : fmt_ctx) (fmt : Format.formatter) (x : fn_ptr) : unit =
  fn_ptr_pretty x env fmt

and fun_decl_pretty : fun_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_meta_item_intro (self : fun_decl).item_meta c out
    (fun x1 x2 ->
      if ((self : fun_decl).signature : fun_sig).is_unsafe then
        str_pretty "unsafe " x1 x2;
      if not (rustc_extern_abi_is_rust (self : fun_decl).signature.abi) then (
        str_pretty "extern \"" x1 x2;
        rustc_extern_abi_pretty (self : fun_decl).signature.abi x1 x2;
        str_pretty "\" " x1 x2);
      str_pretty "fn" x1 x2)
    (IdFun (self : fun_decl).def_id);
  let c1 = fmt_ctx_set_generics c (self : fun_decl).generics in
  let inputs = (self : fun_decl).signature.inputs in
  let args_of_locals =
   fun x4 x5 x6 ->
    fmt_ctx_join_with (fmt_ctx_set_locals x4 x6) x5
      (List.of_seq
         (Seq.zip (List.to_seq inputs)
            (List.to_seq
               (List.filteri (fun i _ -> i >= 1) (x6 : locals).locals))))
      ", "
      (fun x13 x14 x15 ->
        local_id_pretty (snd x15 : local).index x13 x14;
        str_pretty ": " x13 x14;
        ty_pretty (fst x15) x13 x14)
  in
  generic_params_pretty_bracketed (self : fun_decl).generics c1 out;
  str_pretty "(" c1 out;
  let x22 =
    match (self : fun_decl).body with
    | UnstructuredBody x18 -> args_of_locals c1 out (x18 : _ gexpr_body).locals
    | StructuredBody x19 -> args_of_locals c1 out (x19 : _ gexpr_body).locals
    | TargetDispatchBody x20 ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun i1 x25 -> (i1, x25)) inputs)
          ", "
          (fun x27 x28 x29 ->
            local_id_pretty (local_id_new (fst x29 + 1)) x27 x28;
            str_pretty ": " x27 x28;
            ty_pretty (snd x29) x27 x28)
    | ExternBody (symbol, definition) ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun i2 x32 -> (i2, x32)) inputs)
          ", "
          (fun x34 x35 x36 ->
            local_id_pretty (local_id_new (fst x36 + 1)) x34 x35;
            str_pretty ": " x34 x35;
            ty_pretty (snd x36) x34 x35)
    | IntrinsicBody (name, arg_names, fallback, fallback_is_spec) ->
        fmt_ctx_join_with c1 out
          (List.mapi
             (fun i3 x39 -> (i3, x39))
             (List.of_seq
                (Seq.zip (List.to_seq inputs) (List.to_seq arg_names))))
          ", "
          (fun x41 x42 x43 ->
            (match snd (snd x43) with
            | Some x44 -> string_pretty x44 x41 x42
            | _ -> ());
            str_pretty "_" x41 x42;
            usize_pretty (fst x43 + 1) x41 x42;
            str_pretty ": " x41 x42;
            ty_pretty (fst (snd x43)) x41 x42)
    | OpaqueBody ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun i4 x47 -> (i4, x47)) inputs)
          ", "
          (fun x49 x50 x51 ->
            local_id_pretty (local_id_new (fst x51 + 1)) x49 x50;
            str_pretty ": " x49 x50;
            ty_pretty (snd x51) x49 x50)
    | MissingBody ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun i5 x54 -> (i5, x54)) inputs)
          ", "
          (fun x56 x57 x58 ->
            local_id_pretty (local_id_new (fst x58 + 1)) x56 x57;
            str_pretty ": " x56 x57;
            ty_pretty (snd x58) x56 x57)
    | ErrorBody x21 ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun i6 x61 -> (i6, x61)) inputs)
          ", "
          (fun x63 x64 x65 ->
            local_id_pretty (local_id_new (fst x65 + 1)) x63 x64;
            str_pretty ": " x63 x64;
            ty_pretty (snd x65) x63 x64)
  in
  if (self : fun_decl).signature.is_variadic then (
    if
      not
        (match inputs with
        | [] -> true
        | _ -> false)
    then str_pretty ", " c1 out;
    str_pretty "..." c1 out);
  str_pretty ")" c1 out;
  if not (ty_is_unit (self : fun_decl).signature.output) then (
    str_pretty " -> " c1 out;
    ty_pretty (self : fun_decl).signature.output c1 out);
  generic_params_pretty_where (self : fun_decl).generics c1 out;
  body_pretty (self : fun_decl).body c1 out

and pp_fun_decl (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl) : unit =
  fun_decl_pretty x env fmt

and fun_decl_id_pretty : fun_decl_id -> fmt_ctx -> output -> unit =
 fun self c out -> item_id_pretty (IdFun self) c out

and pp_fun_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl_id) :
    unit =
  fun_decl_id_pretty x env fmt

and fun_decl_ref_pretty : fun_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  fun_decl_id_pretty (self : fun_decl_ref).id c out;
  generic_args_pretty (self : fun_decl_ref).generics c out

and pp_fun_decl_ref (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl_ref)
    : unit =
  fun_decl_ref_pretty x env fmt

and region_binder_fun_sig_pretty :
    fun_sig region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  let c1 = fmt_ctx_push_bound_regions c self.binder_regions in
  let x = (self : _ region_binder).binder_value in
  let abi = x.abi in
  let inputs = x.inputs in
  let output = x.output in
  if (x : fun_sig).is_unsafe then str_pretty "unsafe " c1 out;
  if not (rustc_extern_abi_is_rust abi) then (
    str_pretty "extern \"" c1 out;
    rustc_extern_abi_pretty abi c1 out;
    str_pretty "\" " c1 out);
  str_pretty "fn" c1 out;
  if
    if
      match self.binder_regions with
      | [] -> true
      | _ -> false
    then
      not
        (match (self : _ region_binder).outlives with
        | [] -> true
        | _ -> false)
    else true
  then (
    str_pretty "<" c1 out;
    region_binder_pretty_params self c1 out;
    str_pretty ">" c1 out);
  str_pretty "(" c1 out;
  (fmt_ctx_list ty_pretty) c1 out ", " inputs;
  if x.is_variadic then (
    if
      not
        (match inputs with
        | [] -> true
        | _ -> false)
    then str_pretty ", " c1 out;
    str_pretty "..." c1 out);
  str_pretty ")" c1 out;
  if not (ty_is_unit output) then (
    str_pretty " -> " c1 out;
    ty_pretty output c1 out)

and pp_region_binder_fun_sig (env : fmt_ctx) (fmt : Format.formatter)
    (x : fun_sig region_binder) : unit =
  region_binder_fun_sig_pretty x env fmt

and region_binder_trait_decl_ref_pretty :
    trait_decl_ref region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  (region_binder_pretty_as_for trait_decl_ref_pretty) self c out

and pp_region_binder_trait_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_ref region_binder) : unit =
  region_binder_trait_decl_ref_pretty x env fmt

and g_declaration_group_pretty :
    'a0.
    ('a0 -> fmt_ctx -> Format.formatter -> unit) ->
    'a0 g_declaration_group ->
    fmt_ctx ->
    output ->
    unit =
 fun pp self c out ->
  match self with
  | NonRecGroup x ->
      str_pretty "Non rec: " c out;
      pp x c out
  | RecGroup x1 ->
      str_pretty "Rec: " c out;
      (fmt_ctx_list pp) c out ", " x1

and generic_args_pretty : generic_args -> fmt_ctx -> output -> unit =
 fun self c out ->
  if generic_args_has_explicits self then (
    str_pretty "<" c out;
    generic_args_pretty_explicits self c out;
    str_pretty ">" c out);
  if generic_args_has_implicits self then (
    str_pretty "[" c out;
    (fmt_ctx_list poly_trait_ref_pretty) c out ", " self.trait_refs;
    str_pretty "]" c out)

and pp_generic_args (env : fmt_ctx) (fmt : Format.formatter) (x : generic_args)
    : unit =
  generic_args_pretty x env fmt

and region_args_pretty : region_args -> fmt_ctx -> output -> unit =
 fun self c out ->
  if
    not
      (match (self : region_args).regions with
      | [] -> true
      | _ -> false)
  then (
    str_pretty "<" c out;
    (fmt_ctx_list region_pretty) c out ", " (self : region_args).regions;
    str_pretty ">" c out)

and pp_region_args (env : fmt_ctx) (fmt : Format.formatter) (x : region_args) :
    unit =
  region_args_pretty x env fmt

and gexpr_body_llbc_block_pretty :
    Generated_LlbcAst.block gexpr_body -> fmt_ctx -> output -> unit =
 fun self c out ->
  gexpr_body_pretty_with self c out (fun x1 x2 x3 ->
      str_pretty "\n" x1 x2;
      llbc_block_pretty x3 x1 x2)

and pp_gexpr_body_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block gexpr_body) : unit =
  gexpr_body_llbc_block_pretty x env fmt

and gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty :
    Generated_UllbcAst.block list gexpr_body -> fmt_ctx -> output -> unit =
 fun self c out ->
  gexpr_body_pretty_with self c out (fun x1 x2 x3 ->
      fmt_ctx_join_with x1 x2
        ((let module I = IdxPrims (Generated_UllbcAst.BlockId) in
         I.index_slice_slice_iter_enumerated)
           x3)
        ""
        (fun x7 x8 x9 ->
          let block = snd x9 in
          str_pretty "\n" x7 x8;
          fmt_ctx_newline x7 x8;
          str_pretty "bb" x7 x8;
          usize_pretty (ullbc_block_id_index (fst x9)) x7 x8;
          str_pretty
            (match (block : Generated_UllbcAst.block).kind with
            | Regular -> ""
            | Cleanup -> " (cleanup)"
            | Terminate -> " (terminate)")
            x7 x8;
          str_pretty ": {" x7 x8;
          ullbc_block_pretty block (fmt_ctx_increase_indent x7) x8;
          fmt_ctx_newline x7 x8;
          str_pretty "}" x7 x8))

and pp_gexpr_body_index_vec_ullbc_block_id_ullbc_block (env : fmt_ctx)
    (fmt : Format.formatter) (x : Generated_UllbcAst.block list gexpr_body) :
    unit =
  gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty x env fmt

and global_decl_pretty : global_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_meta_item_intro (self : global_decl).item_meta c out
    (fun x1 x2 ->
      match self.global_kind with
      | Static (is_mut, is_safe, is_thread_local) ->
          if not is_safe then str_pretty "unsafe " x1 x2;
          if is_thread_local then str_pretty "thread_local" x1 x2
          else str_pretty "static" x1 x2;
          if is_mut then str_pretty " mut" x1 x2
      | NamedConst -> str_pretty "const" x1 x2
      | AnonConst -> str_pretty "const" x1 x2
      | VTableGlobal -> str_pretty "vtable" x1 x2)
    (IdGlobal (self : global_decl).def_id);
  let c1 = fmt_ctx_set_generics c (self : global_decl).generics in
  generic_params_pretty_bracketed (self : global_decl).generics c1 out;
  str_pretty ": " c1 out;
  ty_pretty (self : global_decl).ty c1 out;
  generic_params_pretty_where (self : global_decl).generics c1 out;
  if generic_params_has_predicates (self : global_decl).generics then
    fmt_ctx_newline c1 out;
  str_pretty " = " c1 out;
  constant_expr_pretty (self : global_decl).value c1 out;
  if not (ty_is_unit (constant_expr_ty (self : global_decl).ptr_metadata)) then (
    str_pretty " with_metadata(" c1 out;
    constant_expr_pretty (self : global_decl).ptr_metadata c1 out;
    str_pretty ")" c1 out);
  if fmt_ctx_include_layouts c1 then (
    fmt_ctx_newline c1 out;
    str_pretty "// size: " c1 out;
    size_pretty (self : global_decl).size c1 out;
    str_pretty ", align: " c1 out;
    size_pretty (self : global_decl).align c1 out)

and pp_global_decl (env : fmt_ctx) (fmt : Format.formatter) (x : global_decl) :
    unit =
  global_decl_pretty x env fmt

and global_decl_id_pretty : global_decl_id -> fmt_ctx -> output -> unit =
 fun self c out -> item_id_pretty (IdGlobal self) c out

and pp_global_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_id) : unit =
  global_decl_id_pretty x env fmt

and global_decl_ref_pretty : global_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  global_decl_id_pretty (self : global_decl_ref).id c out;
  generic_args_pretty (self : global_decl_ref).generics c out

and pp_global_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_ref) : unit =
  global_decl_ref_pretty x env fmt

and impl_elem_pretty : impl_elem -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "{" c out;
  let x1 =
    match self with
    | ImplElemTy x ->
        ty_pretty (x : _ binder).binder_value
          (fmt_ctx_set_generics c x.binder_params)
          out
    | ImplElemTrait (impl_id, impl_trait, is_negative) -> (
        let c1 = fmt_ctx_set_generics c impl_trait.binder_params in
        let x4 =
          trait_decl_ref_split_self (impl_trait : _ binder).binder_value
        in
        let impl_trait1 = snd x4 in
        let negative = if is_negative then "!" else "" in
        match fst x4 with
        | None ->
            str_pretty "impl " c1 out;
            str_pretty negative c1 out;
            trait_decl_ref_pretty impl_trait1 c1 out
        | Some x5 ->
            str_pretty "impl " c1 out;
            str_pretty negative c1 out;
            trait_decl_ref_pretty impl_trait1 c1 out;
            str_pretty " for " c1 out;
            ty_pretty x5 c1 out)
  in
  str_pretty "}" c out

and pp_impl_elem (env : fmt_ctx) (fmt : Format.formatter) (x : impl_elem) : unit
    =
  impl_elem_pretty x env fmt

and int_ty_pretty : int_ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty
    (match self with
    | Isize -> "isize"
    | I8 -> "i8"
    | I16 -> "i16"
    | I32 -> "i32"
    | I64 -> "i64"
    | I128 -> "i128")
    c out

and pp_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : int_ty) : unit =
  int_ty_pretty x env fmt

and u_int_ty_pretty : u_int_ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty
    (match self with
    | Usize -> "usize"
    | U8 -> "u8"
    | U16 -> "u16"
    | U32 -> "u32"
    | U64 -> "u64"
    | U128 -> "u128")
    c out

and pp_u_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : u_int_ty) : unit =
  u_int_ty_pretty x env fmt

and integer_type_pretty : integer_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Signed x -> int_ty_pretty x c out
  | Unsigned x1 -> u_int_ty_pretty x1 c out

and pp_integer_type (env : fmt_ctx) (fmt : Format.formatter) (x : integer_type)
    : unit =
  integer_type_pretty x env fmt

and inhabited_predicate_pretty :
    inhabited_predicate -> fmt_ctx -> output -> unit =
 fun self c out ->
  match inhabited_predicate_kind self with
  | InhabitedPredicateTrue -> str_pretty "true" c out
  | InhabitedPredicateFalse -> str_pretty "false" c out
  | InhabitedPredicateConstIsZero x1 ->
      constant_expr_pretty x1 c out;
      str_pretty " == 0" c out
  | InhabitedPredicateGenericType x2 ->
      str_pretty "if_inhabited(" c out;
      ty_pretty x2 c out;
      str_pretty ")" c out
  | InhabitedPredicateAnd x3 ->
      str_pretty "(" c out;
      (fmt_ctx_list inhabited_predicate_pretty) c out " && " x3;
      str_pretty ")" c out
  | InhabitedPredicateOr x4 ->
      str_pretty "(" c out;
      (fmt_ctx_list inhabited_predicate_pretty) c out " || " x4;
      str_pretty ")" c out

and pp_inhabited_predicate (env : fmt_ctx) (fmt : Format.formatter)
    (x : inhabited_predicate) : unit =
  inhabited_predicate_pretty x env fmt

and layout_pretty : layout -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_newline c out;
  str_pretty "size: " c out;
  size_pretty (self : layout).size c out;
  str_pretty "," c out;
  fmt_ctx_newline c out;
  str_pretty "align: " c out;
  size_pretty (self : layout).align c out;
  str_pretty "," c out;
  fmt_ctx_newline c out;
  str_pretty "discriminator: " c out;
  let x2 =
    match self.discriminator with
    | None -> str_pretty "none" c out
    | Some x1 -> discriminator_pretty x1 c out
  in
  str_pretty "," c out;
  fmt_ctx_newline c out;
  str_pretty "inhabited: " c out;
  inhabited_predicate_pretty (self : layout).inhabited c out;
  str_pretty "," c out;
  fmt_ctx_newline c out;
  str_pretty "variants: [" c out;
  fmt_ctx_join_with
    (fmt_ctx_increase_indent c)
    out
    ((let module I = IdxPrims (VariantId) in
     I.index_slice_slice_iter_enumerated)
       self.variant_layouts)
    ""
    (fun x7 x8 x9 ->
      let variant_id = fst x9 in
      fmt_ctx_newline x7 x8;
      fmt_ctx_current_variant_name x7 x8 variant_id;
      str_pretty ": " x7 x8;
      let x12 =
        match snd x9 with
        | None -> str_pretty "none" x7 x8
        | Some x11 -> variant_layout_pretty_variant x11 x7 x8 variant_id
      in
      str_pretty "," x7 x8);
  fmt_ctx_newline c out;
  str_pretty "]," c out;
  (match self.union_chunks with
  | Some x15 ->
      fmt_ctx_newline c out;
      str_pretty "union chunks: [" c out;
      fmt_ctx_join_with c out x15 ", " (fun x17 x18 x19 ->
          let offset = fst x19 in
          u64_pretty offset x17 x18;
          str_pretty ".." x17 x18;
          u64_pretty (offset + snd x19) x17 x18);
      str_pretty "]," c out
  | _ -> ());
  fmt_ctx_newline c out;
  repr_options_pretty self.repr c out;
  str_pretty "," c out

and pp_layout (env : fmt_ctx) (fmt : Format.formatter) (x : layout) : unit =
  layout_pretty x env fmt

and scalar_type_pretty : scalar_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | TInteger x -> integer_type_pretty x c out
  | TFloat x1 -> float_type_pretty x1 c out
  | TBool -> str_pretty "bool" c out
  | TChar -> str_pretty "char" c out

and pp_scalar_type (env : fmt_ctx) (fmt : Format.formatter) (x : scalar_type) :
    unit =
  scalar_type_pretty x env fmt

and local_id_pretty : local_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  match fmt_ctx_local_name c self with
  | None ->
      str_pretty "_" c out;
      usize_pretty (local_id_index self) c out
  | Some x1 -> str_pretty x1 c out

and pp_local_id (env : fmt_ctx) (fmt : Format.formatter) (x : local_id) : unit =
  local_id_pretty x env fmt

and metadata_value_pretty : metadata_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty
    (match self with
    | LayoutValueDynSize -> "dyn_size"
    | LayoutValueDynAlign -> "dyn_align"
    | LayoutValueSliceLength -> "slice_length")
    c out

and pp_metadata_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : metadata_value) : unit =
  metadata_value_pretty x env fmt

and name_pretty : name -> fmt_ctx -> output -> unit =
 fun self c out ->
  (fmt_ctx_list path_elem_pretty) (fmt_ctx_no_generics c) out "::" self

and pp_name (env : fmt_ctx) (fmt : Format.formatter) (x : name) : unit =
  name_pretty x env fmt

and nullop_pretty : nullop -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty
    (match self with
    | UbChecks -> "ub_checks"
    | OverflowChecks -> "overflow_checks"
    | ContractChecks -> "contract_checks")
    c out

and pp_nullop (env : fmt_ctx) (fmt : Format.formatter) (x : nullop) : unit =
  nullop_pretty x env fmt

and operand_pretty : operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Copy (x, x1) ->
      str_pretty "copy " c out;
      place_pretty x c out
  | Read x2 ->
      str_pretty "read " c out;
      place_pretty x2 c out
  | Move x3 ->
      str_pretty "move " c out;
      place_pretty x3 c out
  | Constant x4 ->
      str_pretty "const " c out;
      constant_expr_pretty x4 c out

and pp_operand (env : fmt_ctx) (fmt : Format.formatter) (x : operand) : unit =
  operand_pretty x env fmt

and offset_expr_pretty : offset_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x1 =
    match (self : offset_expr).chosen with
    | None -> str_pretty "?" c out
    | Some x -> u64_pretty x c out
  in
  match (self : offset_expr).guarantee with
  | Some x4 ->
      str_pretty " (guaranteed: " c out;
      offset_guarantee_pretty x4 c out;
      str_pretty ")" c out
  | _ -> ()

and pp_offset_expr (env : fmt_ctx) (fmt : Format.formatter) (x : offset_expr) :
    unit =
  offset_expr_pretty x env fmt

and offset_guarantee_pretty : offset_guarantee -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | AtOffset x -> size_expr_pretty x c out
  | GuaranteedAlignment x1 ->
      str_pretty "aligned(" c out;
      size_expr_pretty x1 c out;
      str_pretty ")" c out
  | ReprCField x2 -> (
      match x2 with
      | PredecessorField x3 ->
          str_pretty "repr_c_after(" c out;
          field_id_pretty x3 c out;
          str_pretty ")" c out
      | PredecessorTag -> str_pretty "repr_c_after_tag" c out)

and pp_offset_guarantee (env : fmt_ctx) (fmt : Format.formatter)
    (x : offset_guarantee) : unit =
  offset_guarantee_pretty x env fmt

and outlives_pred_pretty : outlives_pred -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = fst self in
  let x2 =
    match x with
    | RLlo x1 -> ty_pretty x1 c out
    | _ -> region_pretty x c out
  in
  str_pretty ": " c out;
  region_pretty (snd self) c out

and pp_outlives_pred (env : fmt_ctx) (fmt : Format.formatter)
    (x : outlives_pred) : unit =
  outlives_pred_pretty x env fmt

and path_elem_pretty : path_elem -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | PeIdent (x, x1) ->
      ustr_pretty x c out;
      if not (disambiguator_is_zero x1) then (
        str_pretty "#" c out;
        disambiguator_pretty x1 c out)
  | PeImpl x2 -> (
      match x2 with
      | ImplElemTrait (impl_id, impl_trait, is_negative) -> (
          match trait_impl_short_name c impl_id with
          | Some x10 -> name_pretty x10 c out
          | _ -> impl_elem_pretty x2 c out)
      | _ -> impl_elem_pretty x2 c out)
  | PeInstantiated x3 ->
      let c1 = fmt_ctx_push_anonymized_params c x3.binder_params in
      str_pretty "<" c1 out;
      generic_args_pretty_explicits (x3 : _ binder).binder_value c1 out;
      str_pretty ">" c1 out
  | PeTarget x4 -> string_pretty x4 c out
  | PeBuiltin (x5, x6) -> (
      match x5 with
      | PeTuple x13 ->
          str_pretty "(" c out;
          (fmt_ctx_list str_pretty) c out ", " (List.init x13 (fun _ -> "_"));
          if x13 = 1 then str_pretty "," c out;
          str_pretty ")" c out
      | _ ->
          if not (builtin_path_elem_is_rust_name x5) then str_pretty "{" c out;
          str_pretty (builtin_path_elem_ident x5) c out;
          if not (disambiguator_is_zero x6) then (
            str_pretty "#" c out;
            disambiguator_pretty x6 c out);
          if not (builtin_path_elem_is_rust_name x5) then str_pretty "}" c out)

and pp_path_elem (env : fmt_ctx) (fmt : Format.formatter) (x : path_elem) : unit
    =
  path_elem_pretty x env fmt

and place_pretty : place -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : place).kind with
  | PlaceLocal x1 -> local_id_pretty x1 c out
  | PlaceProjection (x2, x3) -> (
      let x5 = (x2, x3) in
      let subplace = fst x5 in
      match snd x5 with
      | Deref ->
          str_pretty "(*" c out;
          place_pretty subplace c out;
          str_pretty ")" c out
      | Field (x6, x7) ->
          (field_projection place_pretty)
            c out subplace (place_ty subplace) x6 x7
      | PtrMetadata ->
          place_pretty subplace c out;
          str_pretty ".metadata" c out
      | ProjIndex (offset, from_end) ->
          if from_end then (
            place_pretty subplace c out;
            str_pretty "[-" c out;
            operand_pretty offset c out;
            str_pretty "]" c out)
          else (
            place_pretty subplace c out;
            str_pretty "[" c out;
            operand_pretty offset c out;
            str_pretty "]" c out)
      | Subslice (from, to1, from_end1) ->
          if from_end1 then (
            place_pretty subplace c out;
            str_pretty "[" c out;
            operand_pretty from c out;
            str_pretty "..-" c out;
            operand_pretty to1 c out;
            str_pretty "]" c out)
          else (
            place_pretty subplace c out;
            str_pretty "[" c out;
            operand_pretty from c out;
            str_pretty ".." c out;
            operand_pretty to1 c out;
            str_pretty "]" c out)
      | Offset (bytes, in_bounds, ty, ty_is_sized) ->
          place_pretty subplace c out;
          str_pretty "." c out;
          str_pretty (if in_bounds then "offset" else "wrapping_offset") c out;
          str_pretty "!(" c out;
          operand_pretty bytes c out;
          str_pretty ")" c out)
  | PlaceGlobal x4 -> global_decl_ref_pretty x4 c out

and pp_place (env : fmt_ctx) (fmt : Format.formatter) (x : place) : unit =
  place_pretty x env fmt

and global_place_pretty : global_place -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self.global_place_kind with
  | GlobalPlaceGlobal x1 -> global_provenance_pretty x1 c out
  | GlobalPlaceValue x2 -> constant_expr_pretty x2 c out
  | GlobalPlaceProjection (x3, x4) -> (
      match x4 with
      | CProjField (x5, x6) ->
          (field_projection global_place_pretty)
            c out x3 x3.global_place_ty x5 x6
      | CProjIndex x7 ->
          global_place_pretty x3 c out;
          str_pretty "[" c out;
          integer_value_pretty x7 c out;
          str_pretty "]" c out
      | CProjSubslice (from, to1) ->
          global_place_pretty x3 c out;
          str_pretty "[" c out;
          integer_value_pretty from c out;
          str_pretty ".." c out;
          integer_value_pretty to1 c out;
          str_pretty "]" c out
      | CProjOffset (count, ty, in_bounds, pointee_is_sized) -> (
          let method1 = if in_bounds then "offset" else "wrapping_offset" in
          match ty with
          | None ->
              global_place_pretty x3 c out;
              str_pretty "." c out;
              str_pretty method1 c out;
              str_pretty "!(" c out;
              integer_value_pretty count c out;
              str_pretty ")" c out
          | Some x9 ->
              global_place_pretty x3 c out;
              str_pretty "." c out;
              str_pretty method1 c out;
              str_pretty "!(" c out;
              integer_value_pretty count c out;
              str_pretty " * size_of::<" c out;
              ty_pretty x9 c out;
              str_pretty ">())" c out))

and pp_global_place (env : fmt_ctx) (fmt : Format.formatter) (x : global_place)
    : unit =
  global_place_pretty x env fmt

and poly_trait_ref_pretty : poly_trait_ref -> fmt_ctx -> output -> unit =
 fun self c out -> (region_binder_pretty_as_for trait_ref_pretty) self c out

and pp_poly_trait_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : poly_trait_ref) : unit =
  poly_trait_ref_pretty x env fmt

and attribute_pretty : attribute -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | AttrOpaque -> str_pretty "#[charon::opaque]" c out
  | AttrExclude -> str_pretty "#[charon::exclude]" c out
  | AttrRename x ->
      str_pretty "#[charon::rename(\"" c out;
      string_pretty x c out;
      str_pretty "\")]" c out
  | AttrVariantsPrefix x1 ->
      str_pretty "#[charon::variants_prefix(\"" c out;
      string_pretty x1 c out;
      str_pretty "\")]" c out
  | AttrVariantsSuffix x2 ->
      str_pretty "#[charon::variants_suffix(\"" c out;
      string_pretty x2 c out;
      str_pretty "\")]" c out
  | AttrTransparent -> str_pretty "#[charon::transparent]" c out
  | AttrIsContract (kind, target) ->
      str_pretty "#[charon::contract(kind = " c out;
      fmt_ctx_quoted c out (fun x7 x8 -> string_pretty kind x7 x8);
      str_pretty ", for = " c out;
      fmt_ctx_quoted c out (fun x11 x12 ->
          maybe_assoc_item_id_pretty target x11 x12);
      str_pretty ")]" c out
  | AttrHasContract (kind1, contract) ->
      str_pretty "#[charon::has_contract(kind = " c out;
      fmt_ctx_quoted c out (fun x15 x16 -> string_pretty kind1 x15 x16);
      str_pretty ", contract = " c out;
      item_id_pretty (IdFun contract) c out;
      str_pretty ")]" c out
  | AttrDocComment x3 ->
      fmt_ctx_join_with c out
        (List.mapi (fun i x19 -> (i, x19)) (str_lines x3))
        ""
        (fun x21 x22 x23 ->
          if fst x23 > 0 then fmt_ctx_newline x21 x22;
          str_pretty "///" x21 x22;
          str_pretty (snd x23) x21 x22)
  | AttrBuiltin x4 ->
      str_pretty "#[" c out;
      rustc_attribute_kind_pretty x4 c out;
      str_pretty "]" c out
  | AttrUnknown x5 ->
      str_pretty "#[" c out;
      raw_attribute_pretty x5 c out;
      str_pretty "]" c out

and pp_attribute (env : fmt_ctx) (fmt : Format.formatter) (x : attribute) : unit
    =
  attribute_pretty x env fmt

and rustc_attribute_kind_pretty :
    rustc_attribute_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | RustcAttributeKindAutomaticallyDerived ->
      str_pretty "automatically_derived" c out
  | RustcAttributeKindCold -> str_pretty "cold" c out
  | RustcAttributeKindDeprecated (deprecation, span, is_inner) ->
      let has_since =
        not
          (match deprecation.since with
          | RustcDeprecatedSinceUnspecified -> true
          | RustcDeprecatedSinceErr -> true
          | _ -> false)
      in
      let has_note =
        match deprecation.note with
        | Some _ -> true
        | _ -> false
      in
      str_pretty "deprecated" c out;
      if has_since then (
        str_pretty "(" c out;
        if has_since then str_pretty "since = \"" c out;
        let x28 =
          match deprecation.since with
          | RustcDeprecatedSinceRustcVersion x26 ->
              u16_pretty x26.major c out;
              str_pretty "." c out;
              u16_pretty x26.minor c out;
              str_pretty "." c out;
              u16_pretty x26.patch c out
          | RustcDeprecatedSinceFuture -> str_pretty "future" c out
          | RustcDeprecatedSinceNonStandard x27 -> ustr_pretty x27 c out
          | RustcDeprecatedSinceUnspecified -> ()
          | RustcDeprecatedSinceErr -> ()
        in
        if has_since then str_pretty "\"" c out;
        if has_since then if has_note then str_pretty ", " c out;
        (match deprecation.note with
        | Some x34 ->
            str_pretty "note = \"" c out;
            ustr_pretty (x34 : rustc_ident).name c out;
            str_pretty "\"" c out
        | _ -> ());
        str_pretty ")" c out)
      else if has_note then (
        str_pretty "(" c out;
        if has_since then str_pretty "since = \"" c out;
        let x17 =
          match deprecation.since with
          | RustcDeprecatedSinceRustcVersion x15 ->
              u16_pretty x15.major c out;
              str_pretty "." c out;
              u16_pretty x15.minor c out;
              str_pretty "." c out;
              u16_pretty x15.patch c out
          | RustcDeprecatedSinceFuture -> str_pretty "future" c out
          | RustcDeprecatedSinceNonStandard x16 -> ustr_pretty x16 c out
          | RustcDeprecatedSinceUnspecified -> ()
          | RustcDeprecatedSinceErr -> ()
        in
        if has_since then str_pretty "\"" c out;
        if has_since then if has_note then str_pretty ", " c out;
        (match deprecation.note with
        | Some x23 ->
            str_pretty "note = \"" c out;
            ustr_pretty (x23 : rustc_ident).name c out;
            str_pretty "\"" c out
        | _ -> ());
        str_pretty ")" c out)
  | RustcAttributeKindExportName (name, span1) ->
      str_pretty "export_name = \"" c out;
      ustr_pretty name c out;
      str_pretty "\"" c out
  | RustcAttributeKindFundamental -> str_pretty "fundamental" c out
  | RustcAttributeKindIgnore (span2, reason) -> (
      str_pretty "ignore" c out;
      match reason with
      | Some x36 ->
          str_pretty " = \"" c out;
          ustr_pretty x36 c out;
          str_pretty "\"" c out
      | _ -> ())
  | RustcAttributeKindInline (x, x1) ->
      str_pretty
        (match x with
        | RustcInlineAttrNone -> "inline"
        | RustcInlineAttrHint -> "inline(hint)"
        | RustcInlineAttrAlways -> "inline(always)"
        | RustcInlineAttrNever -> "inline(never)"
        | RustcInlineAttrForce (attr_span1, reason2) -> "rustc_force_inline")
        c out
  | RustcAttributeKindLinkSection name1 ->
      str_pretty "link_section = \"" c out;
      ustr_pretty name1 c out;
      str_pretty "\"" c out
  | RustcAttributeKindLinkage (x2, x3) ->
      str_pretty "linkage = \"" c out;
      str_pretty
        (match x2 with
        | RustcLinkageAvailableExternally -> "available_externally"
        | RustcLinkageExternalWeak -> "extern_weak"
        | RustcLinkageExternal -> "external"
        | RustcLinkageInternal -> "internal"
        | RustcLinkageLinkOnceAny -> "linkonce"
        | RustcLinkageLinkOnceODR -> "linkonce_odr"
        | RustcLinkageWeakAny -> "weak"
        | RustcLinkageWeakODR -> "weak_odr")
        c out;
      str_pretty "\"" c out
  | RustcAttributeKindMayDangle x4 -> str_pretty "may_dangle" c out
  | RustcAttributeKindNaked x5 -> str_pretty "naked" c out
  | RustcAttributeKindNoLink -> str_pretty "no_link" c out
  | RustcAttributeKindNoMangle x6 -> str_pretty "no_mangle" c out
  | RustcAttributeKindNonExhaustive x7 -> str_pretty "non_exhaustive" c out
  | RustcAttributeKindOptimize (x8, x9) ->
      str_pretty
        (match x8 with
        | RustcOptimizeAttrDefault -> "optimize(default)"
        | RustcOptimizeAttrDoNotOptimize -> "optimize(none)"
        | RustcOptimizeAttrSpeed -> "optimize(speed)"
        | RustcOptimizeAttrSize -> "optimize(size)")
        c out
  | RustcAttributeKindRustcAlign (align, span3) ->
      str_pretty "rustc_align(" c out;
      u64_pretty align c out;
      str_pretty ")" c out
  | RustcAttributeKindRustcAllocator -> str_pretty "rustc_allocator" c out
  | RustcAttributeKindRustcAllocatorZeroed ->
      str_pretty "rustc_allocator_zeroed" c out
  | RustcAttributeKindRustcAllocatorZeroedVariant name2 ->
      str_pretty "rustc_allocator_zeroed_variant = \"" c out;
      ustr_pretty name2 c out;
      str_pretty "\"" c out
  | RustcAttributeKindRustcDeallocator -> str_pretty "rustc_deallocator" c out
  | RustcAttributeKindRustcIntrinsic llvm -> (
      str_pretty "rustc_intrinsic" c out;
      match llvm with
      | Some x40 ->
          str_pretty "(llvm = \"" c out;
          ustr_pretty x40 c out;
          str_pretty "\")" c out
      | _ -> ())
  | RustcAttributeKindRustcNoWritable -> str_pretty "rustc_no_writable" c out
  | RustcAttributeKindRustcNonnullOptimizationGuaranteed ->
      str_pretty "rustc_nonnull_optimization_guaranteed" c out
  | RustcAttributeKindRustcReallocator -> str_pretty "rustc_reallocator" c out
  | RustcAttributeKindRustcTestEntrypointMarker -> str_pretty "test" c out
  | RustcAttributeKindShouldPanic reason1 -> (
      str_pretty "should_panic" c out;
      match reason1 with
      | Some x42 ->
          str_pretty "(expected = \"" c out;
          ustr_pretty x42 c out;
          str_pretty "\")" c out
      | _ -> ())
  | RustcAttributeKindTargetFeature (features, attr_span, was_forced) ->
      str_pretty "target_feature(" c out;
      str_pretty (if was_forced then "force" else "enable") c out;
      str_pretty " = \"" c out;
      fmt_ctx_join_with c out features "," (fun x45 x46 x47 ->
          ustr_pretty (fst x47) x45 x46);
      str_pretty "\")" c out
  | RustcAttributeKindTrackCaller x10 -> str_pretty "track_caller" c out

and pp_rustc_attribute_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_attribute_kind) : unit =
  rustc_attribute_kind_pretty x env fmt

and raw_attribute_pretty : raw_attribute -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.path c out;
  match (self : raw_attribute).args with
  | Some x1 ->
      str_pretty "(" c out;
      string_pretty x1 c out;
      str_pretty ")" c out
  | _ -> ()

and pp_raw_attribute (env : fmt_ctx) (fmt : Format.formatter)
    (x : raw_attribute) : unit =
  raw_attribute_pretty x env fmt

and byte_pretty : byte -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Uninit -> str_pretty "--" c out
  | Value x -> string_pretty (hex_byte x) c out
  | Provenance x1 ->
      let offset = integer_value_to_bits x1.offset in
      str_pretty "&" c out;
      global_provenance_pretty x1.provenance c out;
      if offset <> Z.of_string "0" then (
        str_pretty "+" c out;
        u128_pretty offset c out);
      str_pretty "[" c out;
      u8_pretty (x1 : pointer_fragment).index c out;
      str_pretty "]" c out

and pp_byte (env : fmt_ctx) (fmt : Format.formatter) (x : byte) : unit =
  byte_pretty x env fmt

and global_provenance_pretty : global_provenance -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ProvGlobal x -> global_decl_ref_pretty x c out
  | ProvFunction (x1, x2) -> fn_ptr_pretty x1 c out
  | ProvTypeId x3 ->
      str_pretty "TypeId(" c out;
      ty_pretty x3 c out;
      str_pretty ")" c out

and pp_global_provenance (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_provenance) : unit =
  global_provenance_pretty x env fmt

and constant_expr_pretty : constant_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  match constant_expr_kind self with
  | CBool x1 -> bool_pretty x1 c out
  | CInteger x2 -> integer_value_pretty x2 c out
  | CChar x3 ->
      str_pretty "'" c out;
      string_pretty (escape_char x3) c out;
      str_pretty "'" c out
  | CFloat x4 -> float_value_pretty x4 c out
  | CAdt (x5, x6) ->
      let ty_ref = option_unwrap (ty_as_adt (constant_expr_ty self)) in
      if type_decl_ref_is_tuple ty_ref then (
        str_pretty "(" c out;
        (fmt_ctx_list constant_expr_pretty) c out ", " x6;
        if List.length x6 = 1 then str_pretty "," c out;
        str_pretty ")" c out)
      else
        let x40 =
          match x5 with
          | None -> type_decl_id_pretty (ty_ref : type_decl_ref).id c out
          | Some x39 ->
              fmt_ctx_enum_variant c out (ty_ref : type_decl_ref).id x39
        in
        str_pretty " { " c out;
        fmt_ctx_join_with c out
          ((let module I = IdxPrims (FieldId) in
           I.index_slice_slice_iter_enumerated)
             x6)
          ", "
          (fun x45 x46 x47 ->
            fmt_ctx_field_name x45 x46 (ty_ref : type_decl_ref).id x5 (fst x47);
            str_pretty ": " x45 x46;
            constant_expr_pretty (snd x47) x45 x46);
        str_pretty " }" c out
  | CArray x7 ->
      str_pretty "[" c out;
      (fmt_ctx_list constant_expr_pretty) c out ", " x7;
      str_pretty "]" c out
  | CRef (x8, x9) -> (
      match x9 with
      | None ->
          str_pretty "&" c out;
          global_place_pretty x8 c out
      | Some x51 ->
          str_pretty "&" c out;
          global_place_pretty x8 c out;
          str_pretty " with_metadata(" c out;
          unsizing_metadata_pretty x51 c out;
          str_pretty ")" c out)
  | CPtr (x10, x11, x12) -> (
      let rk =
        match x10 with
        | RMut -> "&raw mut"
        | RShared -> "&raw const"
      in
      match x12 with
      | None ->
          str_pretty rk c out;
          str_pretty " " c out;
          global_place_pretty x11 c out
      | Some x53 ->
          str_pretty rk c out;
          str_pretty " " c out;
          global_place_pretty x11 c out;
          str_pretty " with_metadata(" c out;
          unsizing_metadata_pretty x53 c out;
          str_pretty ")" c out)
  | CStr x13 ->
      str_pretty "\"" c out;
      string_pretty (escape_str x13) c out;
      str_pretty "\"" c out
  | CByteStr x14 ->
      str_pretty "[" c out;
      (fmt_ctx_list u8_pretty) c out ", " x14;
      str_pretty "]" c out
  | CFnDef x15 -> fn_ptr_pretty x15 c out
  | CFnPtr x16 ->
      str_pretty "fnptr(" c out;
      fn_ptr_pretty x16 c out;
      str_pretty ")" c out
  | CCast (x17, x18) ->
      cast_kind_pretty x18 c out;
      str_pretty "(" c out;
      constant_expr_pretty x17 c out;
      str_pretty ")" c out
  | CPtrNoProvenance x19 ->
      str_pretty "no-provenance " c out;
      u128_pretty x19 c out
  | CExternSymbol x20 ->
      str_pretty "&raw const <extern:" c out;
      string_pretty x20 c out;
      str_pretty ">" c out
  | CTypeId x21 ->
      str_pretty "TypeId(" c out;
      ty_pretty x21 c out;
      str_pretty ")" c out
  | CRawMemory x22 ->
      str_pretty "RawMemory(" c out;
      (fmt_ctx_list byte_pretty) c out ", " x22;
      str_pretty ")" c out
  | CVar x23 -> de_bruijn_var_const_generic_var_id_pretty x23 c out
  | CGlobal x24 -> global_decl_ref_pretty x24 c out
  | CCall (x25, x26) ->
      fn_ptr_pretty x25 c out;
      str_pretty "(" c out;
      (fmt_ctx_list constant_expr_pretty) c out ", " x26;
      str_pretty ")" c out
  | CTraitConst (x27, x28) ->
      trait_ref_pretty x27 c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_const_name c out (trait_ref_trait_id x27) x28
  | CVTableRef x29 ->
      str_pretty "&vtable_of(" c out;
      poly_trait_ref_pretty x29 c out;
      str_pretty ")" c out
  | CDiscriminant (x30, x31) ->
      str_pretty "discriminant_of(" c out;
      fmt_ctx_enum_variant c out (x30 : type_decl_ref).id x31;
      str_pretty ")" c out
  | CRepeat (value, count, value_is_sized) ->
      str_pretty "[" c out;
      constant_expr_pretty value c out;
      str_pretty "; " c out;
      constant_expr_pretty count c out;
      str_pretty "]" c out
  | CSizeOf x32 ->
      str_pretty "size_of::<" c out;
      ty_pretty x32 c out;
      str_pretty ">()" c out
  | CAlignOf x33 ->
      str_pretty "align_of::<" c out;
      ty_pretty x33 c out;
      str_pretty ">()" c out
  | COffsetOf (x34, x35, x36) ->
      str_pretty "offset_of(" c out;
      type_decl_ref_pretty x34 c out;
      str_pretty "." c out;
      (match x35 with
      | Some x58 ->
          fmt_ctx_enum_variant_name c out (x34 : type_decl_ref).id x58;
          str_pretty "." c out
      | _ -> ());
      fmt_ctx_field_name c out (x34 : type_decl_ref).id x35 x36;
      str_pretty ")" c out
  | COpaque x37 ->
      str_pretty "Opaque(" c out;
      string_pretty x37 c out;
      str_pretty ")" c out

and pp_constant_expr (env : fmt_ctx) (fmt : Format.formatter)
    (x : constant_expr) : unit =
  constant_expr_pretty x env fmt

and repr_options_pretty : repr_options -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "repr(" c out;
  str_pretty
    (match self.repr_algo with
    | Rust -> "Rust"
    | C -> "C"
    | Simd -> "simd")
    c out;
  (match self.align_modif with
  | Some x1 ->
      let x4 =
        match x1 with
        | Align x2 ->
            str_pretty ", align(" c out;
            u64_pretty x2 c out;
            str_pretty ")" c out
        | Pack x3 ->
            str_pretty ", packed(" c out;
            u64_pretty x3 c out;
            str_pretty ")" c out
      in
      ()
  | _ -> ());
  if self.transparent then str_pretty ", transparent" c out;
  (match self.explicit_discr_type with
  | Some x6 ->
      str_pretty ", discriminant " c out;
      integer_type_pretty x6 c out
  | _ -> ());
  str_pretty ")" c out

and pp_repr_options (env : fmt_ctx) (fmt : Format.formatter) (x : repr_options)
    : unit =
  repr_options_pretty x env fmt

and size_pretty : size -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x2 =
    match (self : size).chosen with
    | None -> str_pretty "?" c out
    | Some x1 -> size_expr_pretty x1 c out
  in
  match (self : size).guarantee with
  | Some x5 ->
      str_pretty " (guaranteed: " c out;
      size_expr_pretty x5 c out;
      str_pretty ")" c out
  | _ -> ()

and pp_size (env : fmt_ctx) (fmt : Format.formatter) (x : size) : unit =
  size_pretty x env fmt

and size_expr_pretty : size_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  match size_expr_kind self with
  | SizeExprConstant x1 -> constant_expr_pretty x1 c out
  | SizeExprFromMetadata x2 -> metadata_value_pretty x2 c out
  | SizeExprMax x3 ->
      str_pretty "max(" c out;
      (fmt_ctx_list size_expr_pretty) c out ", " x3;
      str_pretty ")" c out
  | SizeExprMin x4 ->
      str_pretty "min(" c out;
      (fmt_ctx_list size_expr_pretty) c out ", " x4;
      str_pretty ")" c out
  | SizeExprPlus (x5, x6) ->
      str_pretty "(" c out;
      size_expr_pretty x5 c out;
      str_pretty " + " c out;
      size_expr_pretty x6 c out;
      str_pretty ")" c out
  | SizeExprScale (x7, x8) ->
      str_pretty "(" c out;
      size_expr_pretty x7 c out;
      str_pretty " * " c out;
      constant_expr_pretty x8 c out;
      str_pretty ")" c out
  | SizeExprAtLeast x9 ->
      str_pretty "at_least(" c out;
      size_expr_pretty x9 c out;
      str_pretty ")" c out
  | SizeExprAlignTo (base, target_align) ->
      str_pretty "align_to(" c out;
      size_expr_pretty base c out;
      str_pretty ", " c out;
      size_expr_pretty target_align c out;
      str_pretty ")" c out
  | SizeExprIfInhabited (ty, then_size, else_size) ->
      str_pretty "if_inhabited(" c out;
      ty_pretty ty c out;
      str_pretty ", " c out;
      size_expr_pretty then_size c out;
      str_pretty ", " c out;
      size_expr_pretty else_size c out;
      str_pretty ")" c out

and pp_size_expr (env : fmt_ctx) (fmt : Format.formatter) (x : size_expr) : unit
    =
  size_expr_pretty x env fmt

and region_pretty : region -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | RVar x -> de_bruijn_var_region_id_pretty x c out
  | RLlo x1 ->
      str_pretty "'llo<" c out;
      ty_pretty x1 c out;
      str_pretty ">" c out
  | RIntersection (x2, x3) ->
      let regions = (x2, x3) in
      str_pretty "(" c out;
      region_pretty (fst regions) c out;
      str_pretty " ∩ " c out;
      region_pretty (snd regions) c out;
      str_pretty ")" c out
  | RStatic -> str_pretty "'static" c out
  | RBody x4 ->
      str_pretty "'" c out;
      region_id_pretty x4 c out
  | RErased -> str_pretty "'_" c out

and pp_region (env : fmt_ctx) (fmt : Format.formatter) (x : region) : unit =
  region_pretty x env fmt

and region_param_pretty : region_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  let depth = fmt_ctx_binder_depth c in
  if lifetime_mutability_is_mutable self.mutability then str_pretty "mut " c out;
  let x2 =
    match (self : region_param).name with
    | None ->
        str_pretty "'_" c out;
        region_id_pretty (self : region_param).index c out;
        if depth >= 2 then (
          str_pretty "_" c out;
          usize_pretty (depth - 1) c out)
    | Some x1 -> string_pretty x1 c out
  in
  ()

and pp_region_param (env : fmt_ctx) (fmt : Format.formatter) (x : region_param)
    : unit =
  region_param_pretty x env fmt

and rvalue_pretty : rvalue -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Use (x, x1) ->
      (match x1 with
      | NoRetag -> str_pretty "noretag " c out
      | _ -> ());
      operand_pretty x c out
  | RvRef (place, kind, ptr_metadata) ->
      str_pretty
        (match kind with
        | BShared -> "&"
        | BMut -> "&mut "
        | BTwoPhaseMut -> "&two-phase-mut "
        | BShallow -> "&shallow "
        | BUniqueImmutable -> "&uniq ")
        c out;
      place_pretty place c out;
      if not (ty_is_unit (operand_ty ptr_metadata)) then (
        str_pretty " with_metadata(" c out;
        operand_pretty ptr_metadata c out;
        str_pretty ")" c out)
  | RawPtr (place1, kind1, ptr_metadata1) ->
      str_pretty
        (match kind1 with
        | RMut -> "&raw mut "
        | RShared -> "&raw const ")
        c out;
      place_pretty place1 c out;
      if not (ty_is_unit (operand_ty ptr_metadata1)) then (
        str_pretty " with_metadata(" c out;
        operand_pretty ptr_metadata1 c out;
        str_pretty ")" c out)
  | BinaryOp (x2, x3, x4) ->
      operand_pretty x3 c out;
      str_pretty " " c out;
      binop_pretty x2 c out;
      str_pretty " " c out;
      operand_pretty x4 c out
  | UnaryOp (x5, x6) ->
      unop_pretty x5 c out;
      str_pretty "(" c out;
      operand_pretty x6 c out;
      str_pretty ")" c out
  | NullaryOp x7 -> nullop_pretty x7 c out
  | Discriminant x8 ->
      str_pretty "@discriminant(" c out;
      place_pretty x8 c out;
      str_pretty ")" c out
  | Aggregate (x9, x10) -> (
      match x9 with
      | AggregatedAdt (x13, x14, x15) ->
          if type_decl_ref_is_tuple x13 then (
            str_pretty "(" c out;
            (fmt_ctx_list operand_pretty) c out ", " x10;
            if List.length x10 = 1 then str_pretty "," c out;
            str_pretty ")" c out)
          else
            let x24 =
              match x14 with
              | None -> type_decl_id_pretty (x13 : type_decl_ref).id c out
              | Some x23 ->
                  fmt_ctx_enum_variant c out (x13 : type_decl_ref).id x23
            in
            str_pretty " { " c out;
            fmt_ctx_join_with c out
              (List.mapi (fun i x28 -> (i, x28)) x10)
              ", "
              (fun x30 x31 x32 ->
                fmt_ctx_field_name x30 x31 (x13 : type_decl_ref).id x14
                  (option_unwrap_or x15 (field_id_new (fst x32)));
                str_pretty ": " x30 x31;
                operand_pretty (snd x32) x30 x31);
            str_pretty " }" c out
      | AggregatedArray (x16, x17, x18) ->
          str_pretty "[" c out;
          (fmt_ctx_list operand_pretty) c out ", " x10;
          str_pretty "]" c out
      | AggregatedRawPtr (x19, x20) ->
          str_pretty "*" c out;
          str_pretty
            (match x20 with
            | RMut -> "mut "
            | RShared -> "const")
            c out;
          str_pretty " (" c out;
          (fmt_ctx_list operand_pretty) c out ", " x10;
          str_pretty ")" c out)
  | Repeat (operand, count, elem_is_copy, elem_is_sized) ->
      str_pretty "[" c out;
      operand_pretty operand c out;
      str_pretty "; " c out;
      constant_expr_pretty count c out;
      str_pretty "]" c out

and pp_rvalue (env : fmt_ctx) (fmt : Format.formatter) (x : rvalue) : unit =
  rvalue_pretty x env fmt

and integer_value_pretty : integer_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | UnsignedInteger (x, x1) ->
      u128_pretty x1 c out;
      u_int_ty_pretty x c out
  | SignedInteger (x2, x3) ->
      i128_pretty x3 c out;
      int_ty_pretty x2 c out

and pp_integer_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : integer_value) : unit =
  integer_value_pretty x env fmt

and place_type_constraint_pretty :
    place_type_constraint -> fmt_ctx -> output -> unit =
 fun self c out ->
  place_pretty self.place c out;
  str_pretty " " c out;
  str_pretty
    (match (self : place_type_constraint).variance with
    | Covariant -> ":<"
    | Invariant -> ":="
    | Contravariant -> ":>"
    | Bivariant -> failwith "unreachable"
    | VaUnknown -> failwith "unreachable")
    c out;
  str_pretty " " c out;
  ty_pretty (self : place_type_constraint).ty c out

and pp_place_type_constraint (env : fmt_ctx) (fmt : Format.formatter)
    (x : place_type_constraint) : unit =
  place_type_constraint_pretty x env fmt

and borrowck_statement_pretty : borrowck_statement -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  match self with
  | FakeRead x ->
      str_pretty "fake_read(" c out;
      place_pretty x c out;
      str_pretty ")" c out
  | SetType x1 ->
      str_pretty "set " c out;
      place_type_constraint_pretty x1 c out
  | SetOutlives x2 ->
      str_pretty "set " c out;
      outlives_pred_pretty x2 c out

and pp_borrowck_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : borrowck_statement) : unit =
  borrowck_statement_pretty x env fmt

and ullbc_statement_pretty :
    Generated_UllbcAst.statement -> fmt_ctx -> output -> unit =
 fun self c out ->
  let k =
   fun () ->
    fmt_ctx_join_with c out
      (self : Generated_UllbcAst.statement).comments_before "" (fun x1 x2 x3 ->
        fmt_ctx_newline x1 x2;
        str_pretty "// " x1 x2;
        string_pretty x3 x1 x2);
    fmt_ctx_newline c out;
    safety_comment c out self;
    let x14 =
      match (self : Generated_UllbcAst.statement).kind with
      | Assign (x6, x7) ->
          place_pretty x6 c out;
          str_pretty " = " c out;
          rvalue_pretty x7 c out
      | SetDiscriminant (x8, x9) ->
          str_pretty "@discriminant(" c out;
          place_pretty x8 c out;
          str_pretty ") = " c out;
          variant_id_pretty x9 c out
      | StorageLive x10 ->
          str_pretty "storage_live(" c out;
          local_id_pretty x10 c out;
          str_pretty ")" c out
      | StorageDead x11 ->
          str_pretty "storage_dead(" c out;
          local_id_pretty x11 c out;
          str_pretty ")" c out
      | PlaceMention x12 ->
          str_pretty "_ = " c out;
          place_pretty x12 c out
      | Borrowck x13 -> borrowck_statement_pretty x13 c out
      | Assert (assert1, on_failure) ->
          assertion_pretty assert1 c out;
          str_pretty " else " c out;
          let x15 =
            match on_failure with
            | AbortPanic ->
                str_pretty "panic(" c out;
                call_pretty assert1.call c out;
                str_pretty ")" c out
            | _ -> abort_kind_pretty on_failure c out
          in
          ()
      | Nop -> str_pretty "nop" c out
    in
    str_pretty ";" c out
  in
  if fmt_ctx_hide_storage_statements c then (
    if
      ullbc_statement_kind_is_storage_live
        (self : Generated_UllbcAst.statement).kind
    then ()
    else if
      not
        (ullbc_statement_kind_is_storage_dead
           (self : Generated_UllbcAst.statement).kind)
    then k ())
  else k ()

and pp_ullbc_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.statement) : unit =
  ullbc_statement_pretty x env fmt

and llbc_statement_pretty :
    Generated_LlbcAst.statement -> fmt_ctx -> output -> unit =
 fun self c out ->
  if llbc_statement_kind_is_nop (self : Generated_LlbcAst.statement).kind then
    fmt_ctx_join_with c out
      (List.mapi
         (fun i x72 -> (i, x72))
         (self : Generated_LlbcAst.statement).comments_before)
      ""
      (fun x74 x75 x76 ->
        if fst x76 > 0 then fmt_ctx_newline x74 x75;
        str_pretty "// " x74 x75;
        string_pretty (snd x76) x74 x75)
  else (
    fmt_ctx_join_with c out (self : Generated_LlbcAst.statement).comments_before
      "" (fun x1 x2 x3 ->
        str_pretty "// " x1 x2;
        string_pretty x3 x1 x2;
        fmt_ctx_newline x1 x2);
    safety_comment c out self;
    let x19 =
      match (self : Generated_LlbcAst.statement).kind with
      | Assign (x6, x7) ->
          place_pretty x6 c out;
          str_pretty " = " c out;
          rvalue_pretty x7 c out
      | SetDiscriminant (x8, x9) ->
          str_pretty "@discriminant(" c out;
          place_pretty x8 c out;
          str_pretty ") = " c out;
          variant_id_pretty x9 c out
      | StorageLive x10 ->
          str_pretty "storage_live(" c out;
          local_id_pretty x10 c out;
          str_pretty ")" c out
      | StorageDead x11 ->
          str_pretty "storage_dead(" c out;
          local_id_pretty x11 c out;
          str_pretty ")" c out
      | PlaceMention x12 ->
          str_pretty "_ = " c out;
          place_pretty x12 c out
      | Borrowck x13 -> borrowck_statement_pretty x13 c out
      | Drop (place, fn_ptr, kind, on_unwind) ->
          str_pretty
            (match kind with
            | Precise -> "drop"
            | Conditional -> "conditional_drop")
            c out;
          str_pretty "[" c out;
          fn_ptr_pretty fn_ptr c out;
          str_pretty "] " c out;
          place_pretty place c out;
          unwind_block c out on_unwind
      | DropEmptyBox (place1, on_unwind1) ->
          str_pretty "drop_empty_box " c out;
          place_pretty place1 c out;
          unwind_block c out on_unwind1
      | Assert (assert1, on_failure, on_unwind2) ->
          assertion_pretty assert1 c out;
          str_pretty " else " c out;
          let x22 =
            match on_failure with
            | AbortPanic ->
                str_pretty "panic(" c out;
                call_pretty assert1.call c out;
                str_pretty ")" c out
            | _ -> abort_kind_pretty on_failure c out
          in
          unwind_block c out on_unwind2
      | InlineAsm (asm, fallthrough, labels, on_unwind3) ->
          inline_asm_pretty asm c out;
          if
            match fallthrough with
            | Some _ -> true
            | _ -> false
          then (
            str_pretty " {" c out;
            let x38 = fmt_ctx_increase_indent c in
            (match fallthrough with
            | Some x39 ->
                fmt_ctx_newline x38 out;
                str_pretty "fallthrough => {" x38 out;
                llbc_block_pretty x39 (fmt_ctx_increase_indent x38) out;
                fmt_ctx_newline x38 out;
                str_pretty "}" x38 out
            | _ -> ());
            fmt_ctx_join_with x38 out
              ((let module I = IdxPrims (BranchId) in
               I.index_slice_slice_iter_enumerated)
                 labels)
              ""
              (fun x45 x46 x47 ->
                fmt_ctx_newline x45 x46;
                str_pretty "label " x45 x46;
                usize_pretty (branch_id_index (fst x47)) x45 x46;
                str_pretty " => {" x45 x46;
                llbc_block_pretty (snd x47) (fmt_ctx_increase_indent x45) x46;
                fmt_ctx_newline x45 x46;
                str_pretty "}" x45 x46);
            fmt_ctx_newline c out;
            str_pretty "}" c out)
          else if
            not
              (match labels with
              | [] -> true
              | _ -> false)
          then (
            str_pretty " {" c out;
            let x27 = fmt_ctx_increase_indent c in
            (match fallthrough with
            | Some x28 ->
                fmt_ctx_newline x27 out;
                str_pretty "fallthrough => {" x27 out;
                llbc_block_pretty x28 (fmt_ctx_increase_indent x27) out;
                fmt_ctx_newline x27 out;
                str_pretty "}" x27 out
            | _ -> ());
            fmt_ctx_join_with x27 out
              ((let module I = IdxPrims (BranchId) in
               I.index_slice_slice_iter_enumerated)
                 labels)
              ""
              (fun x34 x35 x36 ->
                fmt_ctx_newline x34 x35;
                str_pretty "label " x34 x35;
                usize_pretty (branch_id_index (fst x36)) x34 x35;
                str_pretty " => {" x34 x35;
                llbc_block_pretty (snd x36) (fmt_ctx_increase_indent x34) x35;
                fmt_ctx_newline x34 x35;
                str_pretty "}" x34 x35);
            fmt_ctx_newline c out;
            str_pretty "}" c out);
          unwind_block c out on_unwind3
      | Call (call, dest, on_unwind4) ->
          place_pretty dest c out;
          str_pretty " = " c out;
          call_pretty call c out;
          unwind_block c out on_unwind4
      | Switch (data, branches) -> (
          match data.scrutinee with
          | SwitchValue x52 -> (
              match switch_data_as_if data with
              | Some x56 ->
                  str_pretty "if " c out;
                  operand_pretty x52 c out;
                  str_pretty " {" c out;
                  llbc_block_pretty
                    ((let module I = IdxPrims (BranchId) in
                     I.index_vec_index)
                       branches (fst x56))
                    (fmt_ctx_increase_indent c)
                    out;
                  fmt_ctx_newline c out;
                  str_pretty "} else {" c out;
                  llbc_block_pretty
                    ((let module I = IdxPrims (BranchId) in
                     I.index_vec_index)
                       branches (snd x56))
                    (fmt_ctx_increase_indent c)
                    out;
                  fmt_ctx_newline c out;
                  str_pretty "}" c out
              | _ ->
                  str_pretty "switch " c out;
                  operand_pretty x52 c out;
                  str_pretty " {" c out;
                  switch_arms (fmt_ctx_increase_indent c) out data branches
                    (fun x59 x60 x61 -> constant_expr_pretty x61 x59 x60);
                  fmt_ctx_newline c out;
                  str_pretty "}" c out)
          | SwitchDiscriminant x53 ->
              str_pretty "match " c out;
              place_pretty x53 c out;
              str_pretty " {" c out;
              switch_arms (fmt_ctx_increase_indent c) out data branches
                (fun x64 x65 x66 ->
                  constant_expr_format_as_match_pattern x66 x64 x65);
              fmt_ctx_newline c out;
              str_pretty "}" c out)
      | Loop x14 ->
          str_pretty "loop {" c out;
          llbc_block_pretty x14 (fmt_ctx_increase_indent c) out;
          fmt_ctx_newline c out;
          str_pretty "}" c out
      | Break x15 ->
          str_pretty "break " c out;
          usize_pretty x15 c out
      | Continue x16 ->
          str_pretty "continue " c out;
          usize_pretty x16 c out
      | Panic (call1, on_unwind5) ->
          str_pretty "panic(" c out;
          call_pretty call1 c out;
          str_pretty ")" c out;
          unwind_block c out on_unwind5
      | UnwindTerminate (x17, x18) ->
          abort_kind_pretty (AbortUnwindTerminate x17) c out
      | UnwindResume -> str_pretty "unwind_continue" c out
      | Return -> str_pretty "return" c out
      | UndefinedBehavior -> abort_kind_pretty AbortUndefinedBehavior c out
      | Nop -> failwith "unreachable"
    in
    ())

and pp_llbc_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.statement) : unit =
  llbc_statement_pretty x env fmt

and switch_scrutinee_pretty : switch_scrutinee -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | SwitchValue x -> operand_pretty x c out
  | SwitchDiscriminant x1 -> place_pretty x1 c out

and pp_switch_scrutinee (env : fmt_ctx) (fmt : Format.formatter)
    (x : switch_scrutinee) : unit =
  switch_scrutinee_pretty x env fmt

and terminator_pretty : terminator -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with c out (self : terminator).comments_before ""
    (fun x29 x30 x31 ->
      fmt_ctx_newline x29 x30;
      str_pretty "// " x29 x30;
      string_pretty x31 x29 x30);
  fmt_ctx_newline c out;
  safety_comment c out self;
  match (self : terminator).kind with
  | Goto target ->
      str_pretty "goto bb" c out;
      ullbc_block_id_pretty target c out
  | Switch (data, branches) -> (
      match switch_data_as_if data with
      | Some x7 ->
          str_pretty "if " c out;
          switch_scrutinee_pretty data.scrutinee c out;
          str_pretty " -> bb" c out;
          ullbc_block_id_pretty
            ((let module I = IdxPrims (BranchId) in
             I.index_vec_index)
               branches (fst x7))
            c out;
          str_pretty " else -> bb" c out;
          ullbc_block_id_pretty
            ((let module I = IdxPrims (BranchId) in
             I.index_vec_index)
               branches (snd x7))
            c out
      | _ -> (
          let x12 =
            match data.scrutinee with
            | SwitchValue x10 ->
                str_pretty "switch " c out;
                operand_pretty x10 c out
            | SwitchDiscriminant x11 ->
                str_pretty "match " c out;
                place_pretty x11 c out
          in
          str_pretty " -> " c out;
          fmt_ctx_join_with c out data.branches ", " (fun x15 x16 x17 ->
              constant_expr_format_as_match_pattern (fst x17) x15 x16;
              str_pretty ": bb" x15 x16;
              ullbc_block_id_pretty
                ((let module I = IdxPrims (BranchId) in
                 I.index_vec_index)
                   branches (snd x17))
                x15 x16);
          match data.fallback with
          | Some x19 ->
              if
                not
                  (match data.branches with
                  | [] -> true
                  | _ -> false)
              then str_pretty ", " c out;
              str_pretty "otherwise: bb" c out;
              ullbc_block_id_pretty
                ((let module I = IdxPrims (BranchId) in
                 I.index_vec_index)
                   branches x19)
                c out
          | _ -> ()))
  | Call (call, dest, target1, on_unwind) ->
      place_pretty dest c out;
      str_pretty " = " c out;
      call_pretty call c out;
      str_pretty " -> bb" c out;
      ullbc_block_id_pretty target1 c out;
      str_pretty " (unwind: bb" c out;
      ullbc_block_id_pretty on_unwind c out;
      str_pretty ")" c out
  | Drop (kind, place, fn_ptr, target2, on_unwind1) ->
      str_pretty
        (match kind with
        | Precise -> "drop"
        | Conditional -> "conditional_drop")
        c out;
      str_pretty "[" c out;
      fn_ptr_pretty fn_ptr c out;
      str_pretty "] " c out;
      place_pretty place c out;
      str_pretty " -> bb" c out;
      ullbc_block_id_pretty target2 c out;
      str_pretty " (unwind: bb" c out;
      ullbc_block_id_pretty on_unwind1 c out;
      str_pretty ")" c out
  | DropEmptyBox (place1, target3, on_unwind2) ->
      str_pretty "drop_empty_box " c out;
      place_pretty place1 c out;
      str_pretty " -> bb" c out;
      ullbc_block_id_pretty target3 c out;
      str_pretty " (unwind: bb" c out;
      ullbc_block_id_pretty on_unwind2 c out;
      str_pretty ")" c out
  | InlineAsm (asm, fallthrough, labels, on_unwind3) ->
      inline_asm_pretty asm c out;
      str_pretty " -> " c out;
      (match fallthrough with
      | Some x21 ->
          str_pretty "fallthrough: bb" c out;
          ullbc_block_id_pretty x21 c out;
          str_pretty ", " c out
      | _ -> ());
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (BranchId) in
         I.index_slice_slice_iter_enumerated)
           labels)
        ""
        (fun x25 x26 x27 ->
          str_pretty "label " x25 x26;
          usize_pretty (branch_id_index (fst x27)) x25 x26;
          str_pretty ": bb" x25 x26;
          ullbc_block_id_pretty (snd x27) x25 x26;
          str_pretty ", " x25 x26);
      str_pretty "unwind: bb" c out;
      ullbc_block_id_pretty on_unwind3 c out
  | TAssert (assert1, target4, on_unwind4) ->
      str_pretty "assert " c out;
      assertion_pretty assert1 c out;
      str_pretty " -> bb" c out;
      ullbc_block_id_pretty target4 c out;
      str_pretty " (unwind: bb" c out;
      ullbc_block_id_pretty on_unwind4 c out;
      str_pretty ")" c out
  | Panic (call1, on_unwind5) ->
      str_pretty "panic(" c out;
      call_pretty call1 c out;
      str_pretty ") -> (unwind: bb" c out;
      ullbc_block_id_pretty on_unwind5 c out;
      str_pretty ")" c out
  | UnwindTerminate (x4, x5) ->
      abort_kind_pretty (AbortUnwindTerminate x4) c out
  | UnwindResume -> str_pretty "unwind_continue" c out
  | Return -> str_pretty "return" c out
  | UndefinedBehavior -> abort_kind_pretty AbortUndefinedBehavior c out

and pp_terminator (env : fmt_ctx) (fmt : Format.formatter) (x : terminator) :
    unit =
  terminator_pretty x env fmt

and trait_param_pretty : trait_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  let depth = fmt_ctx_binder_depth c in
  trait_clause_id_format_as_required self.clause_id c out;
  if depth > 1 then (
    str_pretty "_" c out;
    usize_pretty (depth - 1) c out);
  str_pretty ": " c out;
  region_binder_trait_decl_ref_format_as_pred self.trait c out

and pp_trait_param (env : fmt_ctx) (fmt : Format.formatter) (x : trait_param) :
    unit =
  trait_param_pretty x env fmt

and trait_decl_pretty : trait_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  let c1 = fmt_ctx_set_generics c (self : trait_decl).generics in
  item_meta_item_intro (self : trait_decl).item_meta c1 out
    (fun x1 x2 ->
      let x5 =
        match self.impl_restriction with
        | Unrestricted -> ()
        | Restricted x4 ->
            str_pretty "impl(in " x1 x2;
            name_pretty x4 x1 x2;
            str_pretty ") " x1 x2
      in
      if (self : trait_decl).is_unsafe then str_pretty "unsafe " x1 x2;
      if self.is_auto then str_pretty "auto " x1 x2;
      str_pretty "trait" x1 x2)
    (IdTraitDecl (self : trait_decl).def_id);
  generic_params_pretty_bracketed (self : trait_decl).generics c1 out;
  generic_params_pretty_where (self : trait_decl).generics c1 out;
  if
    if
      match (self : trait_decl).implied_clauses with
      | [] -> true
      | _ -> false
    then
      if
        (let module I = IdxPrims (AssocConstId) in
        I.indexed_map_is_empty)
          (self : trait_decl).consts
      then
        if
          (let module I = IdxPrims (AssocTypeId) in
          I.indexed_map_is_empty)
            (self : trait_decl).types
        then
          not
            ((let module I = IdxPrims (TraitMethodId) in
             I.indexed_map_is_empty)
               (self : trait_decl).methods)
        else true
      else true
    else true
  then (
    fmt_ctx_newline c1 out;
    str_pretty "{" c1 out;
    let c5 = fmt_ctx_increase_indent c1 in
    fmt_ctx_join_with c5 out (self : trait_decl).implied_clauses ""
      (fun x16 x17 x18 ->
        fmt_ctx_newline x16 x17;
        str_pretty "proof " x16 x17;
        trait_clause_id_format_as_implied x18.clause_id x16 x17;
        str_pretty ": " x16 x17;
        region_binder_trait_decl_ref_format_as_pred x18.trait x16 x17);
    fmt_ctx_join_with c5 out
      ((let module I = IdxPrims (AssocConstId) in
       I.indexed_map_iter)
         (self : trait_decl).consts)
      ""
      (fun x22 x23 x24 ->
        fmt_ctx_newline x22 x23;
        str_pretty "const " x22 x23;
        trait_item_name_pretty (x24 : trait_assoc_const).name x22 x23;
        str_pretty " : " x22 x23;
        ty_pretty (x24 : trait_assoc_const).ty x22 x23);
    fmt_ctx_join_with c5 out
      ((let module I = IdxPrims (AssocTypeId) in
       I.indexed_map_iter)
         (self : trait_decl).types)
      ""
      (fun x26 x27 x28 ->
        let c8 = fmt_ctx_push_params x26 x28.binder_params in
        let implied_clauses =
          ((x28 : _ binder).binder_value : trait_assoc_ty).implied_clauses
        in
        let has_clauses = generic_params_has_predicates x28.binder_params in
        fmt_ctx_newline c8 x27;
        str_pretty "type " c8 x27;
        trait_item_name_pretty (binder_trait_assoc_ty_name x28) c8 x27;
        if generic_params_has_explicits x28.binder_params then (
          str_pretty "<" c8 x27;
          generic_params_pretty_params x28.binder_params c8 x27;
          str_pretty ">" c8 x27);
        (match ((x28 : _ binder).binder_value : trait_assoc_ty).default with
        | Some x31 ->
            str_pretty " = " c8 x27;
            ty_pretty (x31 : trait_assoc_ty_impl).value c8 x27
        | _ -> ());
        if has_clauses then (
          fmt_ctx_newline c8 x27;
          str_pretty "where" c8 x27;
          let x51 = fmt_ctx_increase_indent c8 in
          generic_params_pretty_clauses x28.binder_params x51 x27 true true;
          fmt_ctx_join_with x51 x27
            (List.mapi (fun i1 x57 -> (i1, x57)) implied_clauses)
            ""
            (fun x60 x61 x62 ->
              let clause1 = snd x62 in
              if has_clauses then str_pretty "," x60 x61
              else if fst x62 > 0 then str_pretty "," x60 x61;
              fmt_ctx_newline x60 x61;
              str_pretty "proof " x60 x61;
              trait_clause_id_format_as_implied clause1.clause_id x60 x61;
              str_pretty ": " x60 x61;
              region_binder_trait_decl_ref_format_as_pred clause1.trait x60 x61);
          str_pretty ";" c8 x27)
        else if
          not
            (match implied_clauses with
            | [] -> true
            | _ -> false)
        then (
          fmt_ctx_newline c8 x27;
          str_pretty "where" c8 x27;
          let x36 = fmt_ctx_increase_indent c8 in
          generic_params_pretty_clauses x28.binder_params x36 x27 true true;
          fmt_ctx_join_with x36 x27
            (List.mapi (fun i x42 -> (i, x42)) implied_clauses)
            ""
            (fun x45 x46 x47 ->
              let clause = snd x47 in
              if has_clauses then str_pretty "," x45 x46
              else if fst x47 > 0 then str_pretty "," x45 x46;
              fmt_ctx_newline x45 x46;
              str_pretty "proof " x45 x46;
              trait_clause_id_format_as_implied clause.clause_id x45 x46;
              str_pretty ": " x45 x46;
              region_binder_trait_decl_ref_format_as_pred clause.trait x45 x46);
          str_pretty ";" c8 x27));
    fmt_ctx_join_with c5 out
      ((let module I = IdxPrims (TraitMethodId) in
       I.indexed_map_iter)
         (self : trait_decl).methods)
      ""
      (fun x67 x68 x69 ->
        fmt_ctx_join_with x67 x68
          (((x69 : _ binder).binder_value : trait_method).item_meta : item_meta)
            .attr_info
            .attributes "" (fun x71 x72 x73 ->
            if not (attribute_is_doc_comment x73) then (
              fmt_ctx_newline x71 x72;
              attribute_pretty x73 x71 x72));
        fmt_ctx_newline x67 x68;
        str_pretty "fn " x67 x68;
        trait_item_name_pretty (binder_trait_method_name x69) x67 x68;
        binder_pretty_with x69 x67 x68 (fun x75 x76 x77 ->
            match (x77 : trait_method).default with
            | None -> str_pretty ";" x75 x76
            | Some x79 ->
                str_pretty " = " x75 x76;
                fun_decl_ref_pretty x79 x75 x76));
    let x83 =
      match (self : trait_decl).vtable with
      | None ->
          fmt_ctx_newline c5 out;
          str_pretty "non-dyn-compatible" c5 out
      | Some x82 ->
          fmt_ctx_newline c5 out;
          str_pretty "vtable: " c5 out;
          type_decl_ref_pretty x82 c5 out
    in
    fmt_ctx_newline c1 out;
    str_pretty "}" c1 out)

and pp_trait_decl (env : fmt_ctx) (fmt : Format.formatter) (x : trait_decl) :
    unit =
  trait_decl_pretty x env fmt

and trait_decl_id_pretty : trait_decl_id -> fmt_ctx -> output -> unit =
 fun self c out -> item_id_pretty (IdTraitDecl self) c out

and pp_trait_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_id) : unit =
  trait_decl_id_pretty x env fmt

and trait_decl_ref_pretty : trait_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  trait_decl_id_pretty (self : trait_decl_ref).id c out;
  generic_args_pretty (self : trait_decl_ref).generics c out

and pp_trait_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_ref) : unit =
  trait_decl_ref_pretty x env fmt

and trait_impl_pretty : trait_impl -> fmt_ctx -> output -> unit =
 fun self c out ->
  let trait_id = (self.impl_trait : trait_decl_ref).id in
  str_pretty "// Full name: " c out;
  name_full_name ((self : trait_impl).item_meta : item_meta).name c out;
  fmt_ctx_newline c out;
  unsafe_to_comments c out (IdTraitImpl (self : trait_impl).def_id);
  let c3 = fmt_ctx_set_generics c (self : trait_impl).generics in
  if (self : trait_impl).is_unsafe then str_pretty "unsafe " c3 out;
  str_pretty "impl" c3 out;
  generic_params_pretty_bracketed (self : trait_impl).generics c3 out;
  (match trait_impl_short_name c3 (self : trait_impl).def_id with
  | Some x6 ->
      str_pretty " \"" c3 out;
      name_pretty x6 c3 out;
      str_pretty "\"" c3 out
  | _ -> ());
  str_pretty " " c3 out;
  if self.is_negative then str_pretty "!" c3 out;
  trait_decl_ref_format_as_impl self.impl_trait c3 out;
  generic_params_pretty_where (self : trait_impl).generics c3 out;
  if generic_params_has_predicates (self : trait_impl).generics then
    fmt_ctx_newline c3 out
  else str_pretty " " c3 out;
  str_pretty "{" c3 out;
  let c7 = fmt_ctx_increase_indent c3 in
  if
    if
      match (self : trait_impl).implied_trait_refs with
      | [] -> true
      | _ -> false
    then
      if
        (let module I = IdxPrims (AssocConstId) in
        I.indexed_map_is_empty)
          (self : trait_impl).consts
      then
        if
          (let module I = IdxPrims (AssocTypeId) in
          I.indexed_map_is_empty)
            (self : trait_impl).types
        then
          not
            ((let module I = IdxPrims (TraitMethodId) in
             I.indexed_map_is_empty)
               (self : trait_impl).methods)
        else true
      else true
    else true
  then (
    fmt_ctx_join_with c7 out
      ((let module I = IdxPrims (TraitClauseId) in
       I.index_slice_slice_iter_enumerated)
         (self : trait_impl).implied_trait_refs)
      ""
      (fun x12 x13 x14 ->
        fmt_ctx_newline x12 x13;
        poly_trait_ref_trait_proof (snd x14) (fst x14) x12 x13);
    fmt_ctx_join_with c7 out
      ((let module I = IdxPrims (AssocConstId) in
       I.indexed_map_iter_enumerated)
         (self : trait_impl).consts)
      ""
      (fun x17 x18 x19 ->
        fmt_ctx_newline x17 x18;
        str_pretty "const " x17 x18;
        fmt_ctx_assoc_const_name x17 x18 trait_id (fst x19);
        str_pretty " = " x17 x18;
        global_decl_ref_pretty (snd x19) x17 x18);
    fmt_ctx_join_with c7 out
      ((let module I = IdxPrims (AssocTypeId) in
       I.indexed_map_iter_enumerated)
         (self : trait_impl).types)
      ""
      (fun x22 x23 x24 ->
        let assoc_ty = snd x24 in
        let c10 = fmt_ctx_push_params x22 assoc_ty.binder_params in
        let implied_trait_refs =
          ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl)
            .implied_trait_refs
        in
        let has_clauses =
          generic_params_has_predicates assoc_ty.binder_params
        in
        fmt_ctx_newline c10 x23;
        str_pretty "type " c10 x23;
        fmt_ctx_assoc_type_name c10 x23 trait_id (fst x24);
        if generic_params_has_explicits assoc_ty.binder_params then (
          str_pretty "<" c10 x23;
          generic_params_pretty_params assoc_ty.binder_params c10 x23;
          str_pretty ">" c10 x23);
        str_pretty " = " c10 x23;
        ty_pretty
          ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl).value c10
          x23;
        if has_clauses then (
          fmt_ctx_newline c10 x23;
          str_pretty "where" c10 x23;
          let x45 = fmt_ctx_increase_indent c10 in
          generic_params_pretty_clauses assoc_ty.binder_params x45 x23 true true;
          fmt_ctx_join_with x45 x23
            (List.mapi
               (fun i1 x51 -> (i1, x51))
               ((let module I = IdxPrims (TraitClauseId) in
                I.index_slice_slice_iter_enumerated)
                  implied_trait_refs))
            ""
            (fun x54 x55 x56 ->
              if has_clauses then str_pretty "," x54 x55
              else if fst x56 > 0 then str_pretty "," x54 x55;
              fmt_ctx_newline x54 x55;
              poly_trait_ref_trait_proof (snd (snd x56)) (fst (snd x56)) x54 x55);
          str_pretty ";" c10 x23)
        else if
          not
            (match implied_trait_refs with
            | [] -> true
            | _ -> false)
        then (
          fmt_ctx_newline c10 x23;
          str_pretty "where" c10 x23;
          let x31 = fmt_ctx_increase_indent c10 in
          generic_params_pretty_clauses assoc_ty.binder_params x31 x23 true true;
          fmt_ctx_join_with x31 x23
            (List.mapi
               (fun i x37 -> (i, x37))
               ((let module I = IdxPrims (TraitClauseId) in
                I.index_slice_slice_iter_enumerated)
                  implied_trait_refs))
            ""
            (fun x40 x41 x42 ->
              if has_clauses then str_pretty "," x40 x41
              else if fst x42 > 0 then str_pretty "," x40 x41;
              fmt_ctx_newline x40 x41;
              poly_trait_ref_trait_proof (snd (snd x42)) (fst (snd x42)) x40 x41);
          str_pretty ";" c10 x23));
    fmt_ctx_join_with c7 out
      ((let module I = IdxPrims (TraitMethodId) in
       I.indexed_map_iter_enumerated)
         (self : trait_impl).methods)
      ""
      (fun x60 x61 x62 ->
        fmt_ctx_newline x60 x61;
        str_pretty "fn " x60 x61;
        fmt_ctx_method_name x60 x61 trait_id (fst x62);
        binder_pretty_with (snd x62) x60 x61 (fun x65 x66 x67 ->
            str_pretty " = " x65 x66;
            fun_decl_ref_pretty x67 x65 x66)));
  let x72 =
    match (self : trait_impl).vtable with
    | NotDynCompatible ->
        fmt_ctx_newline c7 out;
        str_pretty "non-dyn-compatible" c7 out
    | Lazy ->
        fmt_ctx_newline c7 out;
        str_pretty "vtable: lazy" c7 out
    | VTableInstance x70 ->
        fmt_ctx_newline c7 out;
        str_pretty "vtable: " c7 out;
        global_decl_ref_pretty x70 c7 out
    | UnknownVTable x71 ->
        fmt_ctx_newline c7 out;
        str_pretty "vtable: unknown // " c7 out;
        string_pretty x71 c7 out
  in
  fmt_ctx_newline c3 out;
  str_pretty "}" c3 out

and pp_trait_impl (env : fmt_ctx) (fmt : Format.formatter) (x : trait_impl) :
    unit =
  trait_impl_pretty x env fmt

and trait_impl_id_pretty : trait_impl_id -> fmt_ctx -> output -> unit =
 fun self c out -> item_id_pretty (IdTraitImpl self) c out

and pp_trait_impl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_id) : unit =
  trait_impl_id_pretty x env fmt

and trait_impl_ref_pretty : trait_impl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  trait_impl_id_pretty (self : trait_impl_ref).id c out;
  generic_args_pretty (self : trait_impl_ref).generics c out

and pp_trait_impl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_ref) : unit =
  trait_impl_ref_pretty x env fmt

and trait_item_name_pretty : trait_item_name -> fmt_ctx -> output -> unit =
 fun self c out -> ustr_pretty self c out

and pp_trait_item_name (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_item_name) : unit =
  trait_item_name_pretty x env fmt

and trait_ref_pretty : trait_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : trait_ref_contents).kind with
  | TraitImpl x3 -> trait_impl_ref_pretty x3 c out
  | Clause (x4, x5) ->
      de_bruijn_var_trait_clause_id_pretty x4 c out;
      region_args_pretty x5 c out
  | ParentClause (x6, x7, x8) ->
      trait_ref_pretty x6 c out;
      str_pretty "::" c out;
      trait_clause_id_format_as_implied x7 c out;
      region_args_pretty x8 c out
  | ItemClause (trait_ref, type_id, generics, clause_id, clause_args) ->
      trait_ref_pretty trait_ref c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_type_name c out (trait_ref_trait_id trait_ref) type_id;
      generic_args_pretty generics c out;
      str_pretty "::" c out;
      trait_clause_id_format_as_implied clause_id c out;
      region_args_pretty clause_args c out
  | Self -> str_pretty "Self" c out
  | BuiltinOrAuto (builtin_data, parent_trait_refs, types, vtable) ->
      str_pretty "{built_in impl " c out;
      trait_decl_ref_format_as_impl self.trait_decl_ref c out;
      if
        not
          ((let module I = IdxPrims (AssocTypeId) in
           I.indexed_map_is_empty)
             types)
      then (
        str_pretty " where " c out;
        fmt_ctx_join_with c out
          ((let module I = IdxPrims (AssocTypeId) in
           I.indexed_map_iter_indexed)
             types)
          ", "
          (fun x19 x20 x21 ->
            fmt_ctx_assoc_type_name x19 x20
              (self.trait_decl_ref : trait_decl_ref).id (fst x21);
            str_pretty "  = " x19 x20;
            ty_pretty (snd x21 : trait_assoc_ty_impl).value x19 x20));
      str_pretty "}" c out
  | Dyn -> trait_decl_ref_pretty self.trait_decl_ref c out
  | UnknownTrait x9 ->
      str_pretty "UNKNOWN(" c out;
      string_pretty x9 c out;
      str_pretty ")" c out

and pp_trait_ref (env : fmt_ctx) (fmt : Format.formatter) (x : trait_ref) : unit
    =
  trait_ref_pretty x env fmt

and trait_type_constraint_pretty :
    trait_type_constraint -> fmt_ctx -> output -> unit =
 fun self c out ->
  trait_ref_pretty self.trait_ref c out;
  str_pretty "::" c out;
  fmt_ctx_assoc_type_name c out (trait_ref_trait_id self.trait_ref) self.type_id;
  str_pretty " = " c out;
  ty_pretty (self : trait_type_constraint).ty c out

and pp_trait_type_constraint (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint) : unit =
  trait_type_constraint_pretty x env fmt

and ty_pretty : ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  match ty_kind self with
  | TScalar x1 -> scalar_type_pretty x1 c out
  | TArray (x2, x3, x4) ->
      str_pretty "[" c out;
      ty_pretty x2 c out;
      str_pretty "; " c out;
      constant_expr_pretty x3 c out;
      str_pretty "]" c out
  | TSlice (x5, x6) ->
      str_pretty "[" c out;
      ty_pretty x5 c out;
      str_pretty "]" c out
  | TAdt x7 ->
      let k =
       fun () ->
        if type_decl_ref_is_str x7 then str_pretty "str" c out
        else type_decl_ref_pretty x7 c out
      in
      if type_decl_ref_is_tuple x7 then
        match fmt_ctx_get_crate c with
        | Some x25 ->
            let fields = ty_as_tuple_fields self x25 in
            str_pretty "(" c out;
            (fmt_ctx_list ty_pretty) c out ", " fields;
            if List.length fields = 1 then str_pretty "," c out;
            str_pretty ")" c out
        | _ -> k ()
      else k ()
  | TRef (x8, x9, x10) ->
      str_pretty "&" c out;
      region_pretty x8 c out;
      str_pretty " " c out;
      (match x10 with
      | RMut -> str_pretty "mut " c out
      | _ -> ());
      ty_pretty x9 c out
  | TRawPtr (x11, x12) ->
      str_pretty "*" c out;
      str_pretty
        (match x12 with
        | RMut -> "mut"
        | RShared -> "const")
        c out;
      str_pretty " " c out;
      ty_pretty x11 c out
  | TFnDef x13 -> (region_binder_pretty_as_for fn_ptr_pretty) x13 c out
  | TFnPtr x14 -> region_binder_fun_sig_pretty x14 c out
  | TDynTrait x15 ->
      str_pretty "(dyn " c out;
      dyn_predicate_pretty x15 c out;
      str_pretty ")" c out
  | TPattern (x16, x17) ->
      ty_pretty x16 c out;
      str_pretty " is " c out;
      type_pattern_pretty x17 c out
  | TNever -> str_pretty "!" c out
  | TVar x18 -> de_bruijn_var_type_var_id_pretty x18 c out
  | TTraitType (x19, x20, x21) ->
      trait_ref_pretty x19 c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_type_name c out (trait_ref_trait_id x19) x20;
      generic_args_pretty x21 c out
  | TPtrMetadata x22 ->
      str_pretty "PtrMetadata<" c out;
      ty_pretty x22 c out;
      str_pretty ">" c out
  | TError x23 ->
      str_pretty "type_error(\"" c out;
      string_pretty x23 c out;
      str_pretty "\")" c out

and pp_ty (env : fmt_ctx) (fmt : Format.formatter) (x : ty) : unit =
  ty_pretty x env fmt

and type_pattern_pretty : type_pattern -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Range (x, x1) ->
      constant_expr_pretty x c out;
      str_pretty "..=" c out;
      constant_expr_pretty x1 c out
  | OrPattern x2 ->
      str_pretty "(" c out;
      (fmt_ctx_list type_pattern_pretty) c out " | " x2;
      str_pretty ")" c out
  | NotNull -> str_pretty "!null" c out

and pp_type_pattern (env : fmt_ctx) (fmt : Format.formatter) (x : type_pattern)
    : unit =
  type_pattern_pretty x env fmt

and type_decl_pretty : type_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  let keyword =
    match (self : type_decl).kind with
    | Struct x -> "struct"
    | Enum x1 -> "enum"
    | Union x2 -> "union"
    | Opaque -> "opaque type"
    | Alias x3 -> "type"
    | TDeclError x4 -> "opaque type"
  in
  item_meta_item_intro (self : type_decl).item_meta c out
    (fun x6 x7 -> str_pretty keyword x6 x7)
    (IdType (self : type_decl).def_id);
  let c1 =
    fmt_ctx_set_current_type
      (fmt_ctx_set_generics c (self : type_decl).generics)
      (self : type_decl).def_id
  in
  let nl_or_space =
   fun x9 x10 ->
    if generic_params_has_predicates (self : type_decl).generics then
      fmt_ctx_newline x9 x10
    else str_pretty " " x9 x10
  in
  generic_params_pretty_bracketed (self : type_decl).generics c1 out;
  generic_params_pretty_where (self : type_decl).generics c1 out;
  let x61 =
    match (self : type_decl).kind with
    | Struct x56 ->
        nl_or_space c1 out;
        str_pretty "{" c1 out;
        if
          not
            (match x56 with
            | [] -> true
            | _ -> false)
        then (
          fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x56 ""
            (fun x66 x67 x68 ->
              fmt_ctx_newline x66 x67;
              field_pretty x68 x66 x67;
              str_pretty "," x66 x67);
          fmt_ctx_newline c1 out);
        str_pretty "}" c1 out
    | Enum x57 ->
        nl_or_space c1 out;
        str_pretty "{" c1 out;
        fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x57 ""
          (fun x71 x72 x73 ->
            fmt_ctx_newline x71 x72;
            variant_pretty x73 x71 x72;
            str_pretty "," x71 x72);
        fmt_ctx_newline c1 out;
        str_pretty "}" c1 out
    | Union x58 ->
        nl_or_space c1 out;
        str_pretty "{" c1 out;
        fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x58 ""
          (fun x76 x77 x78 ->
            fmt_ctx_newline x76 x77;
            field_pretty x78 x76 x77;
            str_pretty "," x76 x77);
        fmt_ctx_newline c1 out;
        str_pretty "}" c1 out
    | Opaque -> ()
    | Alias x59 ->
        str_pretty " = " c1 out;
        ty_pretty x59 c1 out
    | TDeclError x60 ->
        str_pretty " = ERROR(" c1 out;
        string_pretty x60 c1 out;
        str_pretty ")" c1 out
  in
  if fmt_ctx_include_layouts c1 then
    let c2 =
      fmt_ctx_set_current_type c1
        (match (self : type_decl).kind with
        | Alias x15 ->
            option_unwrap_or
              (option_map (ty_as_adt x15) (fun x17 -> (x17 : type_decl_ref).id))
              (self : type_decl).def_id
        | _ -> (self : type_decl).def_id)
    in
    let pretty_layout =
     fun x19 x20 x21 ->
      str_pretty ":" x19 x20;
      layout_pretty x21
        (fmt_ctx_increase_indent (fmt_ctx_set_line_prefix x19 "// "))
        x20
    in
    let x24 =
      match List.length self.layout with
      | 0 ->
          fmt_ctx_newline c2 out;
          str_pretty "// layout: none" c2 out
      | 1 ->
          fmt_ctx_join_with c2 out
            (List.map (fun p -> snd p) self.layout)
            ""
            (fun x27 x28 x29 ->
              fmt_ctx_newline x27 x28;
              str_pretty "// layout" x27 x28;
              pretty_layout x27 x28 x29)
      | _ ->
          fmt_ctx_join_with c2 out
            (List.mapi (fun i x33 -> (i, x33)) self.layout)
            ""
            (fun x35 x36 x37 ->
              if fst x37 > 0 then str_pretty "\n" x35 x36;
              fmt_ctx_newline x35 x36;
              str_pretty "// layout for target `" x35 x36;
              string_pretty (fst (snd x37)) x35 x36;
              str_pretty "`" x35 x36;
              pretty_layout x35 x36 (snd (snd x37)))
    in
    fmt_ctx_join_with c2 out self.monomorphic_layouts "" (fun x41 x42 x43 ->
        let layouts = snd x43 in
        fmt_ctx_join_with x41 x42 layouts "" (fun x48 x49 x50 ->
            fmt_ctx_newline x48 x49;
            str_pretty "// layout of `" x48 x49;
            ty_pretty
              (ty_kind_into_ty
                 (TAdt
                    (type_decl_ref_new (self : type_decl).def_id (fst x43)
                       (option_ref_copied
                          (type_source_as_builtin (self : type_decl).src)))))
              x48 x49;
            str_pretty "`" x48 x49;
            if List.length layouts <> 1 then (
              str_pretty " for target `" x48 x49;
              string_pretty (fst x50) x48 x49;
              str_pretty "`" x48 x49);
            pretty_layout x48 x49 (snd x50)))

and pp_type_decl (env : fmt_ctx) (fmt : Format.formatter) (x : type_decl) : unit
    =
  type_decl_pretty x env fmt

and type_decl_id_pretty : type_decl_id -> fmt_ctx -> output -> unit =
 fun self c out -> item_id_pretty (IdType self) c out

and pp_type_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : type_decl_id)
    : unit =
  type_decl_id_pretty x env fmt

and type_decl_ref_pretty : type_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  type_decl_id_pretty (self : type_decl_ref).id c out;
  generic_args_pretty (self : type_decl_ref).generics c out

and pp_type_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : type_decl_ref) : unit =
  type_decl_ref_pretty x env fmt

and type_param_pretty : type_param -> fmt_ctx -> output -> unit =
 fun self c out -> string_pretty (self : type_param).name c out

and pp_type_param (env : fmt_ctx) (fmt : Format.formatter) (x : type_param) :
    unit =
  type_param_pretty x env fmt

and unop_pretty : unop -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Not -> str_pretty "~" c out
  | Neg x ->
      overflow_mode_pretty x c out;
      str_pretty ".-" c out
  | Cast x1 -> cast_kind_pretty x1 c out
  | VTableLookup (x2, x3) ->
      str_pretty "vtable_lookup<" c out;
      let x6 =
        match vtable_field_name c x2 x3 with
        | None -> v_table_field_pretty x3 c out
        | Some x5 -> string_pretty x5 c out
      in
      str_pretty ">" c out

and pp_unop (env : fmt_ctx) (fmt : Format.formatter) (x : unop) : unit =
  unop_pretty x env fmt

and v_table_field_pretty : v_table_field -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | VTableSize -> str_pretty "size" c out
  | VTableAlign -> str_pretty "align" c out
  | VTableDrop -> str_pretty "drop" c out
  | VTableMethod (x, x1) ->
      str_pretty "method_" c out;
      trait_method_id_pretty x c out
  | VTableSuperTrait x2 ->
      str_pretty "super_trait_" c out;
      trait_clause_id_pretty x2 c out

and pp_v_table_field (env : fmt_ctx) (fmt : Format.formatter)
    (x : v_table_field) : unit =
  v_table_field_pretty x env fmt

and variant_pretty : variant -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.variant_name c out;
  if
    not
      (match self.fields with
      | [] -> true
      | _ -> false)
  then (
    str_pretty " { " c out;
    (fmt_ctx_list field_pretty) c out ", " self.fields;
    str_pretty " }" c out)

and pp_variant (env : fmt_ctx) (fmt : Format.formatter) (x : variant) : unit =
  variant_pretty x env fmt

and rustc_extern_abi_rust_name : rustc_extern_abi -> string =
 fun self ->
  match self with
  | RustcExternAbiC unwind -> if unwind then "C-unwind" else "C"
  | RustcExternAbiSystem unwind1 ->
      if unwind1 then "system-unwind" else "system"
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
  | RustcExternAbiAapcs unwind2 -> if unwind2 then "aapcs-unwind" else "aapcs"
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
  | RustcExternAbiCdecl unwind3 -> if unwind3 then "cdecl-unwind" else "cdecl"
  | RustcExternAbiStdcall unwind4 ->
      if unwind4 then "stdcall-unwind" else "stdcall"
  | RustcExternAbiFastcall unwind5 ->
      if unwind5 then "fastcall-unwind" else "fastcall"
  | RustcExternAbiThiscall unwind6 ->
      if unwind6 then "thiscall-unwind" else "thiscall"
  | RustcExternAbiVectorcall unwind7 ->
      if unwind7 then "vectorcall-unwind" else "vectorcall"
  | RustcExternAbiSysV64 unwind8 ->
      if unwind8 then "sysv64-unwind" else "sysv64"
  | RustcExternAbiWin64 unwind9 -> if unwind9 then "win64-unwind" else "win64"

and fmt_ctx_assoc_item_name :
    fmt_ctx -> output -> trait_decl_id -> assoc_item_id -> unit =
 fun self out trait_id item_id ->
  match item_id with
  | AssocIdType x -> fmt_ctx_assoc_type_name self out trait_id x
  | AssocIdMethod x1 -> fmt_ctx_method_name self out trait_id x1
  | AssocIdConst x2 -> fmt_ctx_assoc_const_name self out trait_id x2

and bound_var :
    'a0 'a1.
    ('a0 -> fmt_ctx -> Format.formatter -> unit) ->
    fmt_ctx ->
    output ->
    'a0 de_bruijn_var ->
    string ->
    (generic_params -> 'a0 -> 'a1 option) ->
    ('a1 -> string option) ->
    unit =
 fun pp c out var prefix find name ->
  let raw =
   fun x1 x2 ->
    match var with
    | Bound (x3, x4) ->
        str_pretty prefix x1 x2;
        str_pretty "Bound(" x1 x2;
        usize_pretty (de_bruijn_id_index x3) x1 x2;
        str_pretty ", " x1 x2;
        pp x4 x1 x2;
        str_pretty ")" x1 x2
    | Free x5 ->
        str_pretty prefix x1 x2;
        str_pretty "Free(" x1 x2;
        pp x5 x1 x2;
        str_pretty ")" x1 x2
  in
  if fmt_ctx_binder_depth c = 0 then raw c out
  else
    match fmt_ctx_bound_param c var find with
    | None ->
        str_pretty "missing(" c out;
        raw c out;
        str_pretty ")" c out
    | Some x8 -> (
        let depth =
          match x8 with
          | x0, x1, x2 -> x2
        in
        match
          name
            (match x8 with
            | x0, x1, x2 -> x0)
        with
        | None ->
            str_pretty prefix c out;
            pp
              (match x8 with
              | x0, x1, x2 -> x1)
              c out;
            if depth > 0 then (
              str_pretty "_" c out;
              usize_pretty depth c out)
        | Some x12 -> str_pretty x12 c out)

and trait_ref_trait_id : trait_ref -> trait_decl_id =
 fun self -> (self.trait_decl_ref : trait_decl_ref).id

and fmt_ctx_method_name :
    fmt_ctx -> output -> trait_decl_id -> trait_method_id -> unit =
 fun self out trait_id method_id ->
  let k =
   fun () ->
    str_pretty "@TraitMethod" self out;
    trait_method_id_pretty method_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x1 -> (
      let k1 = fun () -> k () in
      match
        (let module I = IdxPrims (TraitDeclId) in
        I.indexed_map_get)
          x1.assoc_item_names trait_id
      with
      | Some x3 -> (
          match
            (let module I = IdxPrims (TraitMethodId) in
            I.index_vec_get)
              (x3 : assoc_item_names).methods method_id
          with
          | Some x6 -> trait_item_name_pretty x6 self out
          | _ -> k1 ())
      | _ -> k1 ())
  | _ -> k ()

and item_meta_item_intro :
    item_meta ->
    fmt_ctx ->
    output ->
    (fmt_ctx -> output -> unit) ->
    item_id ->
    unit =
 fun self c out keyword id ->
  let short_name = fmt_ctx_short_name c id in
  if
    not
      (if
         match short_name with
         | None -> true
         | _ -> false
       then
         not
           (List.exists
              (fun x2 ->
                let k = fun () -> false in
                match x2 with
                | PeImpl x3 -> (
                    let k1 = fun () -> k () in
                    match x3 with
                    | ImplElemTrait (impl_id, impl_trait, is_negative) ->
                        if
                          match trait_impl_short_name c impl_id with
                          | Some _ -> true
                          | _ -> false
                        then true
                        else k1 ()
                    | _ -> k1 ())
                | _ -> k ())
              (self : item_meta).name)
       else false)
  then (
    str_pretty "// Full name: " c out;
    name_full_name (self : item_meta).name c out;
    fmt_ctx_newline c out);
  unsafe_to_comments c out id;
  fmt_ctx_join_with c out (self : item_meta).attr_info.attributes ""
    (fun x7 x8 x9 ->
      if not (attribute_is_doc_comment x9) then (
        attribute_pretty x9 x7 x8;
        fmt_ctx_newline x7 x8));
  (match self.lang_item with
  | Some x11 ->
      str_pretty "#[lang_item(" c out;
      rustc_lang_item_pretty x11 c out;
      str_pretty ")]" c out;
      fmt_ctx_newline c out
  | _ -> ());
  (match self.diagnostic_item with
  | Some x13 ->
      str_pretty "#[diagnostic_item(\"" c out;
      string_pretty x13 c out;
      str_pretty "\")]" c out;
      fmt_ctx_newline c out
  | _ -> ());
  if (self : item_meta).attr_info.public then str_pretty "pub " c out;
  if self.is_extern then str_pretty "extern " c out;
  keyword c out;
  str_pretty " " c out;
  name_pretty (option_unwrap_or short_name (self : item_meta).name) c out

and generic_params_pretty_bracketed :
    generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  if generic_params_has_explicits self then (
    str_pretty "<" c out;
    generic_params_pretty_params self c out;
    str_pretty ">" c out)

and generic_params_pretty_where : generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  if generic_params_has_predicates self then (
    fmt_ctx_newline c out;
    str_pretty "where" c out;
    generic_params_pretty_clauses self (fmt_ctx_increase_indent c) out true true;
    str_pretty "," c out)

and rustc_extern_abi_is_rust : rustc_extern_abi -> bool =
 fun self ->
  match self with
  | RustcExternAbiRust -> true
  | _ -> false

and region_binder_pretty_params :
    'a0. 'a0 region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  (fmt_ctx_list region_param_pretty) c out ", " self.binder_regions;
  if
    not
      (match (self : _ region_binder).outlives with
      | [] -> true
      | _ -> false)
  then (
    if
      not
        (match self.binder_regions with
        | [] -> true
        | _ -> false)
    then str_pretty " " c out;
    str_pretty "where " c out;
    fmt_ctx_join_with c out (self : _ region_binder).outlives ", "
      (fun x3 x4 x5 ->
        (region_binder_pretty_as_for outlives_pred_pretty) x5 x3 x4))

and region_binder_pretty_as_for :
    'a0.
    ('a0 -> fmt_ctx -> Format.formatter -> unit) ->
    'a0 region_binder ->
    fmt_ctx ->
    output ->
    unit =
 fun pp self c out ->
  region_binder_pretty_as_for_with self c out (fun x1 x2 x3 -> pp x3 x1 x2)

and generic_args_has_explicits : generic_args -> bool =
 fun self ->
  let k = fun () -> true in
  if
    match (self : generic_args).regions with
    | [] -> true
    | _ -> false
  then
    if
      match (self : generic_args).types with
      | [] -> true
      | _ -> false
    then
      not
        (match (self : generic_args).const_generics with
        | [] -> true
        | _ -> false)
    else k ()
  else k ()

and generic_args_pretty_explicits : generic_args -> fmt_ctx -> output -> unit =
 fun self c out ->
  let has_regions =
    not
      (match (self : generic_args).regions with
      | [] -> true
      | _ -> false)
  in
  let has_types =
    not
      (match (self : generic_args).types with
      | [] -> true
      | _ -> false)
  in
  (fmt_ctx_list region_pretty) c out ", " (self : generic_args).regions;
  if has_regions then if has_types then str_pretty ", " c out;
  (fmt_ctx_list ty_pretty) c out ", " (self : generic_args).types;
  if has_regions then (
    if
      not
        (match (self : generic_args).const_generics with
        | [] -> true
        | _ -> false)
    then str_pretty ", " c out)
  else if has_types then
    if
      not
        (match (self : generic_args).const_generics with
        | [] -> true
        | _ -> false)
    then str_pretty ", " c out;
  (fmt_ctx_list constant_expr_pretty)
    c out ", " (self : generic_args).const_generics

and generic_args_has_implicits : generic_args -> bool =
 fun self ->
  not
    (match self.trait_refs with
    | [] -> true
    | _ -> false)

and gexpr_body_pretty_with :
    'a0.
    'a0 gexpr_body ->
    fmt_ctx ->
    output ->
    (fmt_ctx -> output -> 'a0 -> unit) ->
    unit =
 fun self c out pretty_body ->
  let c1 = fmt_ctx_set_locals c (self : _ gexpr_body).locals in
  fmt_ctx_join_with c1 out ((self : _ gexpr_body).locals : locals).locals ""
    (fun x1 x2 x3 ->
      fmt_ctx_newline x1 x2;
      str_pretty "let " x1 x2;
      if x3.is_mutable then str_pretty "mut " x1 x2;
      local_id_pretty (x3 : local).index x1 x2;
      str_pretty ": " x1 x2;
      ty_pretty x3.local_ty x1 x2;
      str_pretty "; // " x1 x2;
      if local_id_is_zero (x3 : local).index then str_pretty "return" x1 x2
      else if
        locals_is_return_or_arg (self : _ gexpr_body).locals (x3 : local).index
      then (
        str_pretty "arg #" x1 x2;
        usize_pretty (local_id_index (x3 : local).index) x1 x2)
      else if
        match (x3 : local).name with
        | Some _ -> true
        | _ -> false
      then str_pretty "local" x1 x2
      else str_pretty "anonymous local" x1 x2;
      (match x3.drop_flag_for with
      | Some x5 ->
          str_pretty "; drop flag for " x1 x2;
          place_pretty x5 x1 x2
      | _ -> ());
      fmt_ctx_join_with (fmt_ctx_increase_indent x1)
        x2 x3.borrowck_constraints "" (fun x7 x8 x9 ->
          fmt_ctx_newline x7 x8;
          str_pretty "where " x7 x8;
          place_type_constraint_pretty x9 x7 x8;
          str_pretty ";" x7 x8));
  pretty_body c1 out (self : _ gexpr_body).body

and generic_params_has_predicates : generic_params -> bool =
 fun self ->
  let k = fun () -> true in
  if
    match self.trait_clauses with
    | [] -> true
    | _ -> false
  then
    if
      match (self : generic_params).outlives with
      | [] -> true
      | _ -> false
    then
      not
        (match self.trait_type_constraints with
        | [] -> true
        | _ -> false)
    else k ()
  else k ()

and builtin_path_elem_is_rust_name : builtin_path_elem -> bool =
 fun self ->
  match self with
  | PeTuple x -> true
  | PeStr -> true
  | PeDropGlue -> true
  | _ -> false

and trait_impl_short_name : fmt_ctx -> trait_impl_id -> name option =
 fun c impl_id ->
  match fmt_ctx_short_name c (IdTraitImpl impl_id) with
  | Some x1 ->
      bool_then_some
        (List.exists
           (fun x4 ->
             match x4 with
             | PeIdent (x5, x6) -> true
             | _ -> false)
           (List.filteri (fun i _ -> i < 1) x1))
        x1
  | _ -> None

and builtin_path_elem_ident : builtin_path_elem -> string =
 fun self ->
  match self with
  | PeTuple x -> (
      match x with
      | 0 -> "unit"
      | _ -> "tuple")
  | PeStr -> "str"
  | PeClosure -> "closure"
  | PeCoroutine x1 -> (
      match x1 with
      | Coroutine -> "coroutine"
      | Async -> "async"
      | Gen -> "gen"
      | AsyncGen -> "async_gen")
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
    output ->
    'a0 ->
    ty ->
    variant_id option ->
    field_id ->
    unit =
 fun pp c out sub sub_ty variant_id field_id ->
  match ty_as_adt sub_ty with
  | None ->
      pp sub c out;
      str_pretty "." c out;
      field_id_pretty field_id c out
  | Some x1 ->
      let x3 =
        match variant_id with
        | None ->
            pp sub c out;
            str_pretty "." c out
        | Some x2 ->
            str_pretty "(" c out;
            pp sub c out;
            str_pretty " as variant " c out;
            fmt_ctx_enum_variant c out (x1 : type_decl_ref).id x2;
            str_pretty ")." c out
      in
      fmt_ctx_field_name c out (x1 : type_decl_ref).id variant_id field_id

and ty_as_adt : ty -> type_decl_ref option =
 fun self -> ty_kind_as_adt (ty_kind self)

and fmt_ctx_enum_variant :
    fmt_ctx -> output -> type_decl_id -> variant_id -> unit =
 fun self out type_id variant_id ->
  type_decl_id_pretty type_id self out;
  str_pretty "::" self out;
  fmt_ctx_enum_variant_name self out type_id variant_id

and option_unwrap : 'a0. 'a0 option -> 'a0 =
 fun self ->
  match self with
  | None -> failwith "unreachable"
  | Some x -> x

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
    fmt_ctx -> output -> trait_decl_id -> assoc_const_id -> unit =
 fun self out trait_id const_id ->
  let k =
   fun () ->
    str_pretty "@AssocConst" self out;
    assoc_const_id_pretty const_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x1 -> (
      let k1 = fun () -> k () in
      match
        (let module I = IdxPrims (TraitDeclId) in
        I.indexed_map_get)
          x1.assoc_item_names trait_id
      with
      | Some x3 -> (
          match
            (let module I = IdxPrims (AssocConstId) in
            I.index_vec_get)
              (x3 : assoc_item_names).consts const_id
          with
          | Some x6 -> trait_item_name_pretty x6 self out
          | _ -> k1 ())
      | _ -> k1 ())
  | _ -> k ()

and fmt_ctx_enum_variant_name :
    fmt_ctx -> output -> type_decl_id -> variant_id -> unit =
 fun self out type_id variant_id ->
  let k =
   fun () ->
    str_pretty "@Variant" self out;
    variant_id_pretty variant_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x1 -> (
      match
        (let module I = IdxPrims (TypeDeclId) in
        I.indexed_map_get)
          x1.type_decls type_id
      with
      | Some x3 -> (
          match (x3 : type_decl).kind with
          | Struct x5 -> str_pretty "_" self out
          | Enum x6 ->
              string_pretty
                ((let module I = IdxPrims (VariantId) in
                 I.index_vec_index)
                   x6 variant_id)
                  .variant_name
                self out
          | Union x7 -> str_pretty "_" self out
          | _ ->
              str_pretty "@Variant" self out;
              variant_id_pretty variant_id self out)
      | _ -> k ())
  | _ -> k ()

and fmt_ctx_field_name :
    fmt_ctx -> output -> type_decl_id -> variant_id option -> field_id -> unit =
 fun self out type_id opt_variant_id field_id ->
  let k = fun () -> field_id_pretty field_id self out in
  match fmt_ctx_get_crate self with
  | Some x1 -> (
      match
        (let module I = IdxPrims (TypeDeclId) in
        I.indexed_map_get)
          x1.type_decls type_id
      with
      | Some x3 -> (
          match (x3 : type_decl).kind with
          | Struct x5 ->
              string_pretty
                ((let module I = IdxPrims (FieldId) in
                 I.index_vec_index)
                   x5 field_id)
                  .field_name
                self out
          | Enum x6 -> (
              match opt_variant_id with
              | Some x11 ->
                  string_pretty
                    ((let module I = IdxPrims (FieldId) in
                     I.index_vec_index)
                       ((let module I = IdxPrims (VariantId) in
                        I.index_vec_index)
                          x6 x11)
                         .fields
                       field_id)
                      .field_name
                    self out
              | _ -> field_id_pretty field_id self out)
          | Union x7 ->
              string_pretty
                ((let module I = IdxPrims (FieldId) in
                 I.index_vec_index)
                   x7 field_id)
                  .field_name
                self out
          | _ -> field_id_pretty field_id self out)
      | _ -> k ())
  | _ -> k ()

and lifetime_mutability_is_mutable : lifetime_mutability -> bool =
 fun self ->
  match self with
  | LtMutable -> true
  | _ -> false

and operand_ty : operand -> ty =
 fun self ->
  match self with
  | Copy (x, x1) -> place_ty x
  | Read x2 -> place_ty x2
  | Move x3 -> place_ty x3
  | Constant x4 -> constant_expr_ty x4

and ullbc_statement_kind_is_storage_live :
    Generated_UllbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageLive x -> true
  | _ -> false

and ullbc_statement_kind_is_storage_dead :
    Generated_UllbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageDead x -> true
  | _ -> false

and llbc_statement_kind_is_nop : Generated_LlbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | Nop -> true
  | _ -> false

and unwind_block : fmt_ctx -> output -> Generated_LlbcAst.block -> unit =
 fun c out on_unwind ->
  let statements =
    List.filter
      (fun x3 -> llbc_statement_is_printed x3 c)
      (on_unwind : Generated_LlbcAst.block).statements
  in
  if
    not
      (match statements with
      | [] -> true
      | _ -> false)
  then (
    fmt_ctx_newline c out;
    str_pretty "↳⚡ " c out;
    fmt_ctx_join_with
      (fmt_ctx_increase_indent c)
      out
      (List.mapi (fun i x8 -> (i, x8)) statements)
      ""
      (fun x10 x11 x12 ->
        if fst x12 > 0 then fmt_ctx_newline x10 x11;
        (ref_pretty llbc_statement_pretty) (snd x12) x10 x11))

and switch_data_as_if : switch_data -> (branch_id * branch_id) option =
 fun self ->
  match self.scrutinee with
  | SwitchValue x1 ->
      let k = fun x6 -> x6 in
      if
        match ty_kind (operand_ty x1) with
        | TScalar x3 -> (
            match x3 with
            | TBool -> true
            | _ -> false)
        | _ -> false
      then
        let branch_for =
         fun x8 ->
          option_or
            (List.find_map
               (fun x12 ->
                 let k1 = fun () -> None in
                 match constant_expr_kind (fst x12) with
                 | CBool x14 -> if x14 = x8 then Some (snd x12) else k1 ()
                 | _ -> k1 ())
               self.branches)
            self.fallback
        in
        let x15 = (branch_for true, branch_for false) in
        let k2 = fun () -> k None in
        match fst x15 with
        | Some x16 -> (
            match snd x15 with
            | Some x17 -> Some (x16, x17)
            | _ -> k2 ())
        | _ -> k2 ()
      else k None
  | _ -> None

and switch_arms :
    fmt_ctx ->
    output ->
    switch_data ->
    Generated_LlbcAst.block list ->
    (fmt_ctx -> output -> constant_expr -> unit) ->
    unit =
 fun c out data branches pretty_case ->
  fmt_ctx_join_with c out
    ((let module I = IdxPrims (BranchId) in
     I.index_slice_slice_iter_enumerated)
       branches)
    ""
    (fun x3 x4 x5 ->
      let branch_id = fst x5 in
      let cases = List.filter (fun x9 -> snd x9 = branch_id) data.branches in
      fmt_ctx_newline x3 x4;
      fmt_ctx_join_with x3 x4 cases " | " (fun x12 x13 x14 ->
          pretty_case x12 x13 (fst x14));
      if data.fallback = Some branch_id then (
        if
          not
            (match cases with
            | [] -> true
            | _ -> false)
        then str_pretty " | " x3 x4;
        str_pretty "_" x3 x4)
      else if
        match cases with
        | [] -> true
        | _ -> false
      then (
        if
          not
            (match cases with
            | [] -> true
            | _ -> false)
        then str_pretty " | " x3 x4;
        str_pretty "_" x3 x4);
      str_pretty " => {" x3 x4;
      llbc_block_pretty (snd x5) (fmt_ctx_increase_indent x3) x4;
      fmt_ctx_newline x3 x4;
      str_pretty "}," x3 x4)

and trait_clause_id_format_as_required :
    trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "TraitClause" c out;
  trait_clause_id_pretty self c out

and region_binder_trait_decl_ref_format_as_pred :
    trait_decl_ref region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  region_binder_pretty_as_for_with self c out (fun x1 x2 x3 ->
      str_pretty "(" x1 x2;
      trait_decl_ref_format_as_pred x3 x1 x2;
      str_pretty ")" x1 x2)

and name_full_name : name -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with (fmt_ctx_no_generics c) out self "::" (fun x2 x3 x4 ->
      let x6 =
        match x4 with
        | PeImpl x5 -> impl_elem_pretty x5 x2 x3
        | _ -> path_elem_pretty x4 x2 x3
      in
      ())

and unsafe_to_comments : fmt_ctx -> output -> item_id -> unit =
 fun c out id ->
  let k = fun () -> () in
  if fmt_ctx_include_safety c then
    let k1 = fun () -> k () in
    match fmt_ctx_get_crate c with
    | Some x1 -> (
        match translated_crate_get_item x1 id with
        | Some x3 ->
            fmt_ctx_join_with c out
              (List.filter
                 (fun x15 -> snd x15)
                 [
                   ("declare", item_ref_is_unsafe_to_declare x3 x1);
                   ( "call",
                     match x3 with
                     | ItemFun x4 ->
                         if fun_decl_is_unsafe_to_call x4 x1 then true
                         else false
                     | _ -> false );
                   ( "access",
                     match x3 with
                     | ItemGlobal x7 ->
                         if global_decl_is_unsafe_to_access x7 x1 then true
                         else false
                     | _ -> false );
                   ( "implement",
                     match x3 with
                     | ItemTraitDecl x10 ->
                         if trait_decl_is_unsafe_to_implement x10 x1 then true
                         else false
                     | _ -> false );
                 ])
              ""
              (fun x17 x18 x19 ->
                str_pretty "// unsafe to " x17 x18;
                (ref_pretty str_pretty) (fst x19) x17 x18;
                fmt_ctx_newline x17 x18)
        | _ -> k1 ())
    | _ -> k1 ()
  else k ()

and trait_decl_ref_format_as_impl : trait_decl_ref -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  let x = trait_decl_ref_split_self self in
  let pred = snd x in
  match fst x with
  | None -> trait_decl_ref_pretty pred c out
  | Some x1 ->
      trait_decl_ref_pretty pred c out;
      str_pretty " for " c out;
      ty_pretty x1 c out

and trait_clause_id_format_as_implied :
    trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "ImpliedClause" c out;
  trait_clause_id_pretty self c out

and fmt_ctx_assoc_type_name :
    fmt_ctx -> output -> trait_decl_id -> assoc_type_id -> unit =
 fun self out trait_id type_id ->
  let k =
   fun () ->
    str_pretty "@AssocType" self out;
    assoc_type_id_pretty type_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x1 -> (
      let k1 = fun () -> k () in
      match
        (let module I = IdxPrims (TraitDeclId) in
        I.indexed_map_get)
          x1.assoc_item_names trait_id
      with
      | Some x3 -> (
          match
            (let module I = IdxPrims (AssocTypeId) in
            I.index_vec_get)
              (x3 : assoc_item_names).types type_id
          with
          | Some x6 -> trait_item_name_pretty x6 self out
          | _ -> k1 ())
      | _ -> k1 ())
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
  match fmt_ctx_get_crate c with
  | Some x1 -> (
      let k = fun x4 -> x4 in
      match
        (let module I = IdxPrims (TypeDeclId) in
        I.indexed_map_get)
          x1.type_decls (vtable : type_decl_ref).id
      with
      | Some x3 -> (
          let k1 = fun x7 -> k x7 in
          match (x3 : type_decl).kind with
          | Struct x6 -> (
              let k2 = fun x9 -> k1 x9 in
              match (x3 : type_decl).src with
              | VTableType (dyn_predicate, field_map, supertrait_map) -> (
                  match
                    List.find_opt
                      (fun x13 -> snd x13 = field)
                      ((let module I = IdxPrims (FieldId) in
                       I.index_slice_slice_iter_enumerated)
                         field_map)
                  with
                  | Some x15 ->
                      option_map
                        ((let module I = IdxPrims (FieldId) in
                         I.index_vec_get)
                           x6 (fst x15))
                        (fun x18 -> x18.field_name)
                  | _ -> k2 None)
              | _ -> k2 None)
          | _ -> k1 None)
      | _ -> k None)
  | _ -> None

and fmt_ctx_short_name : fmt_ctx -> item_id -> name option =
 fun self id ->
  match fmt_ctx_get_crate self with
  | Some x1 -> index_map_get x1.short_names id
  | _ -> None

and option_unwrap_or : 'a0. 'a0 option -> 'a0 -> 'a0 =
 fun self default ->
  match self with
  | None -> default
  | Some x -> x

and generic_params_has_explicits : generic_params -> bool =
 fun self ->
  let k = fun () -> true in
  if
    match (self : generic_params).regions with
    | [] -> true
    | _ -> false
  then
    if
      match (self : generic_params).types with
      | [] -> true
      | _ -> false
    then
      not
        (match (self : generic_params).const_generics with
        | [] -> true
        | _ -> false)
    else k ()
  else k ()

and generic_params_pretty_params : generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  let has_regions =
    not
      (match (self : generic_params).regions with
      | [] -> true
      | _ -> false)
  in
  let has_types =
    not
      (match (self : generic_params).types with
      | [] -> true
      | _ -> false)
  in
  (fmt_ctx_list region_param_pretty) c out ", " (self : generic_params).regions;
  if has_regions then if has_types then str_pretty ", " c out;
  (fmt_ctx_list type_param_pretty) c out ", " (self : generic_params).types;
  if has_regions then (
    if
      not
        (match (self : generic_params).const_generics with
        | [] -> true
        | _ -> false)
    then str_pretty ", " c out)
  else if has_types then
    if
      not
        (match (self : generic_params).const_generics with
        | [] -> true
        | _ -> false)
    then str_pretty ", " c out;
  (fmt_ctx_list const_generic_param_pretty)
    c out ", " (self : generic_params).const_generics

and generic_params_pretty_clauses :
    generic_params -> fmt_ctx -> output -> bool -> bool -> unit =
 fun self c out first multiline ->
  let sep = if multiline then "," else ", " in
  let n_trait_clauses = List.length self.trait_clauses in
  fmt_ctx_join_with c out
    (List.mapi (fun i x5 -> (i, x5)) self.trait_clauses)
    ""
    (fun x7 x8 x9 ->
      if first then (if fst x9 > 0 then str_pretty sep x7 x8)
      else str_pretty sep x7 x8;
      if multiline then fmt_ctx_newline x7 x8;
      trait_param_pretty (snd x9) x7 x8);
  fmt_ctx_join_with c out
    (List.mapi (fun i1 x12 -> (i1, x12)) (self : generic_params).outlives)
    ""
    (fun x14 x15 x16 ->
      let i2 = fst x16 in
      if first then (if n_trait_clauses + i2 > 0 then str_pretty sep x14 x15)
      else str_pretty sep x14 x15;
      if multiline then fmt_ctx_newline x14 x15;
      str_pretty "Outlives" x14 x15;
      usize_pretty i2 x14 x15;
      str_pretty ": (" x14 x15;
      (region_binder_pretty_as_for outlives_pred_pretty) (snd x16) x14 x15;
      str_pretty ")" x14 x15);
  fmt_ctx_join_with c out
    (List.mapi (fun i3 x21 -> (i3, x21)) self.trait_type_constraints)
    ""
    (fun x23 x24 x25 ->
      let i4 = fst x25 in
      if first then (
        if
          n_trait_clauses + List.length (self : generic_params).outlives + i4
          > 0
        then str_pretty sep x23 x24)
      else str_pretty sep x23 x24;
      if multiline then fmt_ctx_newline x23 x24;
      str_pretty "TypeConstraint" x23 x24;
      usize_pretty i4 x23 x24;
      str_pretty ": " x23 x24;
      (region_binder_pretty_as_for trait_type_constraint_pretty)
        (snd x25) x23 x24)

and region_binder_pretty_as_for_with :
    'a0.
    'a0 region_binder ->
    fmt_ctx ->
    output ->
    (fmt_ctx -> output -> 'a0 -> unit) ->
    unit =
 fun self c out pretty_inner ->
  let c1 = fmt_ctx_push_bound_regions c self.binder_regions in
  region_binder_pretty_for self c1 out;
  pretty_inner c1 out (self : _ region_binder).binder_value

and bool_then_some : 'a0. bool -> 'a0 -> 'a0 option =
 fun self t -> if self then Some t else None

and ty_kind_as_adt : ty_kind -> type_decl_ref option =
 fun self ->
  match self with
  | TAdt x -> Some x
  | _ -> None

and item_ref_is_unsafe_to_declare : item_ref -> translated_crate -> bool =
 fun self krate ->
  match self with
  | ItemType x -> item_meta_is_unsafe_to_declare (item_ref_item_meta self)
  | ItemFun x1 -> fun_decl_is_unsafe_to_declare x1 krate
  | ItemGlobal x2 -> global_decl_is_unsafe_to_declare x2 krate
  | ItemTraitDecl x3 -> item_meta_is_unsafe_to_declare (item_ref_item_meta self)
  | ItemTraitImpl x4 -> trait_impl_is_unsafe_to_declare x4 krate

and fun_decl_is_unsafe_to_call : fun_decl -> translated_crate -> bool =
 fun self _krate -> ((self : fun_decl).signature : fun_sig).is_unsafe

and global_decl_is_unsafe_to_access : global_decl -> translated_crate -> bool =
 fun self _krate ->
  match self.global_kind with
  | Static (is_mut, is_safe, is_thread_local) ->
      if is_mut then true else not is_safe
  | NamedConst -> false
  | AnonConst -> false
  | VTableGlobal -> false

and trait_decl_is_unsafe_to_implement : trait_decl -> translated_crate -> bool =
 fun self _krate -> (self : trait_decl).is_unsafe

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

and option_ref_copied : 'a0. 'a0 option -> 'a0 option = fun self -> self

and llbc_statement_is_printed : Generated_LlbcAst.statement -> fmt_ctx -> bool =
 fun self c ->
  if
    if fmt_ctx_hide_storage_statements c then
      if
        llbc_statement_kind_is_storage_live
          (self : Generated_LlbcAst.statement).kind
      then true
      else
        llbc_statement_kind_is_storage_dead
          (self : Generated_LlbcAst.statement).kind
    else false
  then false
  else
    not
      (if llbc_statement_kind_is_nop (self : Generated_LlbcAst.statement).kind
       then
         match (self : Generated_LlbcAst.statement).comments_before with
         | [] -> true
         | _ -> false
       else false)

and de_bruijn_id_index : de_bruijn_id -> int = fun self -> self

and region_is_erased : region -> bool =
 fun self ->
  match self with
  | RErased -> true
  | _ -> false

and region_binder_pretty_for :
    'a0. 'a0 region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  if
    if
      match self.binder_regions with
      | [] -> true
      | _ -> false
    then
      not
        (match (self : _ region_binder).outlives with
        | [] -> true
        | _ -> false)
    else true
  then (
    str_pretty "for<" c out;
    region_binder_pretty_params self c out;
    str_pretty "> " c out)

and variant_layout_pretty_variant :
    variant_layout -> fmt_ctx -> output -> variant_id -> unit =
 fun self c out variant_id ->
  str_pretty "{" c out;
  let c1 = fmt_ctx_increase_indent c in
  fmt_ctx_join_with c1 out
    ((let module I = IdxPrims (FieldId) in
     I.index_slice_slice_iter_enumerated)
       self.field_offsets)
    ""
    (fun x3 x4 x5 ->
      fmt_ctx_newline x3 x4;
      str_pretty "offset of " x3 x4;
      fmt_ctx_current_field_name x3 x4 variant_id (fst x5);
      str_pretty ": " x3 x4;
      offset_expr_pretty (snd x5) x3 x4;
      str_pretty "," x3 x4);
  fmt_ctx_newline c1 out;
  str_pretty "inhabited: " c1 out;
  inhabited_predicate_pretty (self : variant_layout).inhabited c1 out;
  str_pretty "," c1 out;
  fmt_ctx_newline c1 out;
  str_pretty "tagger: [" c1 out;
  fmt_ctx_join_with c1 out self.tagger ", " (fun x8 x9 x10 ->
      u64_pretty (fst x10) x8 x9;
      str_pretty " := " x8 x9;
      integer_value_pretty (snd x10) x8 x9);
  str_pretty "]," c1 out;
  fmt_ctx_newline c out;
  str_pretty "}" c out

and constant_expr_format_as_match_pattern :
    constant_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  match constant_expr_kind self with
  | CDiscriminant (x1, x2) ->
      fmt_ctx_enum_variant c out (x1 : type_decl_ref).id x2
  | _ -> constant_expr_pretty self c out

and option_or : 'a0. 'a0 option -> 'a0 option -> 'a0 option =
 fun self optb ->
  match self with
  | None -> optb
  | Some x -> self

and binder_trait_assoc_ty_name : trait_assoc_ty binder -> trait_item_name =
 fun self -> ((self : _ binder).binder_value : trait_assoc_ty).name

and binder_trait_method_name : trait_method binder -> trait_item_name =
 fun self -> ((self : _ binder).binder_value : trait_method).name

and binder_pretty_with :
    'a0.
    'a0 binder ->
    fmt_ctx ->
    output ->
    (fmt_ctx -> output -> 'a0 -> unit) ->
    unit =
 fun self c out pretty_inner ->
  let c1 = fmt_ctx_push_params c self.binder_params in
  generic_params_pretty_single_line self.binder_params c1 out;
  pretty_inner c1 out (self : _ binder).binder_value

and poly_trait_ref_trait_proof :
    poly_trait_ref -> trait_clause_id -> fmt_ctx -> output -> unit =
 fun self id c out ->
  region_binder_pretty_as_for_with self c out (fun x1 x2 x3 ->
      str_pretty "proof " x1 x2;
      trait_clause_id_format_as_implied id x1 x2;
      str_pretty ": (" x1 x2;
      trait_decl_ref_format_as_pred x3.trait_decl_ref x1 x2;
      str_pretty ") = " x1 x2;
      trait_ref_pretty x3 x1 x2)

and item_ref_item_meta : item_ref -> item_meta =
 fun self ->
  match self with
  | ItemType x -> (x : type_decl).item_meta
  | ItemFun x1 -> (x1 : fun_decl).item_meta
  | ItemGlobal x2 -> (x2 : global_decl).item_meta
  | ItemTraitDecl x3 -> (x3 : trait_decl).item_meta
  | ItemTraitImpl x4 -> (x4 : trait_impl).item_meta

and item_meta_is_unsafe_to_declare : item_meta -> bool =
 fun self ->
  if self.is_extern then true
  else
    List.exists
      (fun x3 -> attribute_is_unsafe_to_apply x3)
      (self : item_meta).attr_info.attributes

and fun_decl_is_unsafe_to_declare : fun_decl -> translated_crate -> bool =
 fun self _krate ->
  if
    match (self : fun_decl).src with
    | GlobalInitializerFun x -> true
    | _ -> false
  then false
  else item_meta_is_unsafe_to_declare (self : fun_decl).item_meta

and global_decl_is_unsafe_to_declare : global_decl -> translated_crate -> bool =
 fun self _krate ->
  item_meta_is_unsafe_to_declare (self : global_decl).item_meta

and trait_impl_is_unsafe_to_declare : trait_impl -> translated_crate -> bool =
 fun self _krate ->
  if (self : trait_impl).is_unsafe then true
  else item_meta_is_unsafe_to_declare (self : trait_impl).item_meta

and llbc_statement_kind_is_storage_live :
    Generated_LlbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageLive x -> true
  | _ -> false

and llbc_statement_kind_is_storage_dead :
    Generated_LlbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageDead x -> true
  | _ -> false

and attribute_is_doc_comment : attribute -> bool =
 fun self ->
  match self with
  | AttrDocComment x -> true
  | _ -> false

and locals_is_return_or_arg : locals -> local_id -> bool =
 fun self lid -> local_id_index lid <= self.arg_count

and trait_decl_ref_format_as_pred : trait_decl_ref -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  let x = trait_decl_ref_split_self self in
  let pred = snd x in
  match fst x with
  | None -> trait_decl_ref_pretty pred c out
  | Some x1 ->
      ty_pretty x1 c out;
      str_pretty ": " c out;
      trait_decl_ref_pretty pred c out

and generic_params_pretty_single_line :
    generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  if not (generic_params_is_empty self) then (
    str_pretty "<" c out;
    generic_params_pretty_params self c out;
    generic_params_pretty_clauses self c out
      (not (generic_params_has_explicits self))
      false;
    str_pretty ">" c out)

and type_decl_ref_new :
    type_decl_id -> generic_args -> builtin_adt option -> type_decl_ref =
 fun id generics builtin -> ({ id; generics; builtin } : type_decl_ref)

and trait_ref_dyn_clause_id : trait_ref -> trait_clause_id =
 fun self ->
  let k = fun () -> failwith "unreachable" in
  match (self : trait_ref_contents).kind with
  | Clause (x3, x4) -> (
      match x3 with
      | Bound (x8, x9) -> x9
      | _ -> k ())
  | ParentClause (x5, x6, x7) -> trait_ref_dyn_clause_id x5
  | _ -> k ()

and trait_ref_dyn_clause_path : trait_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : trait_ref_contents).kind with
  | ParentClause (x3, x4, x5) ->
      trait_clause_id_format_as_implied x4 c out;
      str_pretty "::" c out;
      trait_ref_dyn_clause_path x3 c out
  | _ -> ()

and generic_params_is_empty : generic_params -> bool =
 fun self -> generic_params_len self = 0

and generic_params_len : generic_params -> int =
 fun self ->
  List.length (self : generic_params).regions
  + List.length (self : generic_params).types
  + List.length (self : generic_params).const_generics
  + List.length self.trait_clauses
  + List.length (self : generic_params).outlives
  + List.length self.trait_type_constraints

and attribute_is_unsafe_to_apply : attribute -> bool =
 fun self ->
  let k = fun () -> false in
  match self with
  | AttrBuiltin x -> (
      let k1 = fun () -> k () in
      match x with
      | RustcAttributeKindExportName (name, span) -> true
      | RustcAttributeKindLinkSection name1 -> true
      | RustcAttributeKindNaked x1 -> true
      | RustcAttributeKindNoMangle x2 -> true
      | RustcAttributeKindTargetFeature (features, attr_span, was_forced) ->
          if was_forced then true else k1 ()
      | _ -> k1 ())
  | _ -> k ()

and asm_operand_id_index (id : asm_operand_id) : int = AsmOperandId.to_int id
and assoc_const_id_index (id : assoc_const_id) : int = AssocConstId.to_int id
and assoc_type_id_index (id : assoc_type_id) : int = AssocTypeId.to_int id
and branch_id_index (id : branch_id) : int = BranchId.to_int id

and const_generic_var_id_index (id : const_generic_var_id) : int =
  ConstGenericVarId.to_int id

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
and type_var_id_index (id : type_var_id) : int = TypeVarId.to_int id

and ullbc_block_id_index (id : Generated_UllbcAst.block_id) : int =
  Generated_UllbcAst.BlockId.to_int id

and variant_id_index (id : variant_id) : int = VariantId.to_int id
