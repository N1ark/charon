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
  | Some x'1 ->
      pp_string out "// Entry point: ";
      fun_decl_ref_pretty x'1.main c out;
      pp_string out "\n";
      pp_string out "// Start function: ";
      fun_decl_ref_pretty x'1.start c out;
      pp_string out "\n\n"
  | _ -> ());
  fmt_ctx_join_with c out self.global_ctors "" (fun x'17 x'18 x'19 ->
      let ctors = snd x'19 in
      if
        not
          (match ctors with
          | [] -> true
          | _ -> false)
      then (
        pp_string x'18 "// Global ctors for ";
        pp_string x'18 (fst x'19);
        pp_string x'18 ": ";
        fmt_ctx_join_with x'17 x'18 ctors ", " (fun x'31 x'32 x'33 ->
            global_decl_id_pretty x'33 x'31 x'32);
        pp_string x'18 "\n\n"));
  match self.declarations with
  | None ->
      fmt_ctx_join_with c out
        (TypeDeclId.Map.values
           (TypeDeclId.Map.filter_map
              (fun x'40 x'41 -> Result.to_option x'41)
              self.type_decls))
        ""
        (fun x'43 x'44 x'45 ->
          type_decl_pretty x'45 x'43 x'44;
          pp_string x'44 "\n\n");
      fmt_ctx_join_with c out
        (GlobalDeclId.Map.values
           (GlobalDeclId.Map.filter_map
              (fun x'50 x'51 -> Result.to_option x'51)
              self.global_decls))
        ""
        (fun x'53 x'54 x'55 ->
          global_decl_pretty x'55 x'53 x'54;
          pp_string x'54 "\n\n");
      fmt_ctx_join_with c out
        (TraitDeclId.Map.values
           (TraitDeclId.Map.filter_map
              (fun x'60 x'61 -> Result.to_option x'61)
              self.trait_decls))
        ""
        (fun x'63 x'64 x'65 ->
          trait_decl_pretty x'65 x'63 x'64;
          pp_string x'64 "\n\n");
      fmt_ctx_join_with c out
        (TraitImplId.Map.values
           (TraitImplId.Map.filter_map
              (fun x'70 x'71 -> Result.to_option x'71)
              self.trait_impls))
        ""
        (fun x'73 x'74 x'75 ->
          trait_impl_pretty x'75 x'73 x'74;
          pp_string x'74 "\n\n");
      fmt_ctx_join_with c out
        (FunDeclId.Map.values
           (FunDeclId.Map.filter_map
              (fun x'80 x'81 -> Result.to_option x'81)
              self.fun_decls))
        ""
        (fun x'83 x'84 x'85 ->
          fun_decl_pretty x'85 x'83 x'84;
          pp_string x'84 "\n\n")
  | Some x'38 ->
      fmt_ctx_join_with c out x'38 "" (fun x'90 x'91 x'92 ->
          fmt_ctx_join_with x'90 x'91 (GAstUtils.declaration_group_to_list x'92)
            "" (fun x'94 x'95 x'96 ->
              let x'99 =
                match translated_crate_get_item self x'96 with
                | None ->
                    pp_string x'95 "Missing decl: ";
                    item_id_pretty x'96 x'94 x'95;
                    pp_string x'95 "\n\n"
                | Some x'98 ->
                    item_ref_pretty x'98 x'94 x'95;
                    pp_string x'95 "\n\n"
              in
              ()))

and pp_translated_crate (env : fmt_ctx) (fmt : Format.formatter)
    (x : translated_crate) : unit =
  translated_crate_pretty x env fmt

and assoc_const_id_pretty : assoc_const_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (AssocConstId.to_int self)

and pp_assoc_const_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_const_id) : unit =
  assoc_const_id_pretty x env fmt

and assoc_type_id_pretty : assoc_type_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (AssocTypeId.to_int self)

and pp_assoc_type_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_type_id) : unit =
  assoc_type_id_pretty x env fmt

and const_generic_var_id_pretty :
    const_generic_var_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (ConstGenericVarId.to_int self)

and pp_const_generic_var_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : const_generic_var_id) : unit =
  const_generic_var_id_pretty x env fmt

and disambiguator_pretty : disambiguator -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (Disambiguator.to_int self)

and pp_disambiguator (env : fmt_ctx) (fmt : Format.formatter)
    (x : disambiguator) : unit =
  disambiguator_pretty x env fmt

and field_id_pretty : field_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (FieldId.to_int self)

and pp_field_id (env : fmt_ctx) (fmt : Format.formatter) (x : field_id) : unit =
  field_id_pretty x env fmt

and region_id_pretty : region_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (RegionId.to_int self)

and pp_region_id (env : fmt_ctx) (fmt : Format.formatter) (x : region_id) : unit
    =
  region_id_pretty x env fmt

and trait_clause_id_pretty : trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (TraitClauseId.to_int self)

and pp_trait_clause_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_clause_id) : unit =
  trait_clause_id_pretty x env fmt

and trait_method_id_pretty : trait_method_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (TraitMethodId.to_int self)

and pp_trait_method_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_method_id) : unit =
  trait_method_id_pretty x env fmt

and trait_type_constraint_id_pretty :
    trait_type_constraint_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (TraitTypeConstraintId.to_int self)

and pp_trait_type_constraint_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint_id) : unit =
  trait_type_constraint_id_pretty x env fmt

and type_var_id_pretty : type_var_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (TypeVarId.to_int self)

and pp_type_var_id (env : fmt_ctx) (fmt : Format.formatter) (x : type_var_id) :
    unit =
  type_var_id_pretty x env fmt

and ullbc_block_id_pretty :
    Generated_UllbcAst.block_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  Format.pp_print_int out (Generated_UllbcAst.BlockId.to_int self)

and pp_ullbc_block_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.block_id) : unit =
  ullbc_block_id_pretty x env fmt

and variant_id_pretty : variant_id -> fmt_ctx -> output -> unit =
 fun self c out -> Format.pp_print_int out (VariantId.to_int self)

and pp_variant_id (env : fmt_ctx) (fmt : Format.formatter) (x : variant_id) :
    unit =
  variant_id_pretty x env fmt

and abort_kind_pretty : abort_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out
    (match self with
    | AbortPanic -> "panic"
    | AbortUndefinedBehavior -> "undefined_behavior"
    | AbortUnwindTerminate x'0 -> (
        match x'0 with
        | Abi -> "unwind_terminate(abi)"
        | InCleanup -> "unwind_terminate(in_cleanup)"))

and pp_abort_kind (env : fmt_ctx) (fmt : Format.formatter) (x : abort_kind) :
    unit =
  abort_kind_pretty x env fmt

and rustc_extern_abi_pretty : rustc_extern_abi -> fmt_ctx -> output -> unit =
 fun self c out -> pp_string out (rustc_extern_abi_rust_name self)

and pp_rustc_extern_abi (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_extern_abi) : unit =
  rustc_extern_abi_pretty x env fmt

and builtin_assert_kind_pretty :
    builtin_assert_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out
    (match self with
    | BoundsCheck (len, index) -> "bounds_check"
    | Overflow (x'0, x'1, x'2) -> "overflow"
    | OverflowNeg x'3 -> "overflow_neg"
    | DivisionByZero x'4 -> "division_by_zero"
    | RemainderByZero x'5 -> "remainder_by_zero"
    | MisalignedPointerDereference (required, found) ->
        "misaligned_pointer_dereference"
    | NullPointerDereference -> "null_pointer_dereference"
    | NullReferenceCreated -> "null_reference_created"
    | InvalidEnumConstruction x'6 -> "invalid_enum_construction"
    | ResumedAfterReturn -> "resumed_after_return"
    | ResumedAfterPanic -> "resumed_after_panic"
    | ResumedAfterDrop -> "resumed_after_drop")

and pp_builtin_assert_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : builtin_assert_kind) : unit =
  builtin_assert_kind_pretty x env fmt

and item_id_pretty : item_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  match fmt_ctx_get_crate c with
  | None -> (
      match self with
      | IdType x'2 ->
          pp_string out "@Adt";
          Format.pp_print_int out (TypeDeclId.to_int x'2)
      | IdTraitDecl x'3 ->
          pp_string out "@TraitDecl";
          Format.pp_print_int out (TraitDeclId.to_int x'3)
      | IdTraitImpl x'4 ->
          pp_string out "@TraitImpl";
          Format.pp_print_int out (TraitImplId.to_int x'4)
      | IdFun x'5 ->
          pp_string out "@Fun";
          Format.pp_print_int out (FunDeclId.to_int x'5)
      | IdGlobal x'6 ->
          pp_string out "@Global";
          Format.pp_print_int out (GlobalDeclId.to_int x'6))
  | Some x'1 -> name_pretty (translated_crate_item_short_name x'1 self) c out

and pp_item_id (env : fmt_ctx) (fmt : Format.formatter) (x : item_id) : unit =
  item_id_pretty x env fmt

and maybe_assoc_item_id_pretty :
    maybe_assoc_item_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ItemFree x'0 -> item_id_pretty x'0 c out
  | ItemAssoc (x'1, x'2) ->
      item_id_pretty (IdTraitDecl x'1) c out;
      pp_string out "::";
      fmt_ctx_assoc_item_name c out x'1 x'2

and pp_maybe_assoc_item_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : maybe_assoc_item_id) : unit =
  maybe_assoc_item_id_pretty x env fmt

and item_ref_pretty : item_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ItemType x'0 -> type_decl_pretty x'0 c out
  | ItemFun x'1 -> fun_decl_pretty x'1 c out
  | ItemGlobal x'2 -> global_decl_pretty x'2 c out
  | ItemTraitDecl x'3 -> trait_decl_pretty x'3 c out
  | ItemTraitImpl x'4 -> trait_impl_pretty x'4 c out

and pp_item_ref (env : fmt_ctx) (fmt : Format.formatter) (x : item_ref) : unit =
  item_ref_pretty x env fmt

and assertion_pretty : assertion -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out "assert(";
  operand_pretty self.cond c out;
  pp_string out " == ";
  pp_string out (Bool.to_string self.expected);
  pp_string out ")";
  (match self.check_kind with
  | Some x'13 ->
      pp_string out " (";
      builtin_assert_kind_pretty x'13 c out;
      pp_string out ")"
  | _ -> ());
  if self.mode = AssertIfOverflowChecks then pp_string out " if overflow_checks"

and pp_assertion (env : fmt_ctx) (fmt : Format.formatter) (x : assertion) : unit
    =
  assertion_pretty x env fmt

and overflow_mode_pretty : overflow_mode -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | OPanic -> pp_string out "panic"
  | OUB -> pp_string out "ub"
  | OWrap -> pp_string out "wrap"

and pp_overflow_mode (env : fmt_ctx) (fmt : Format.formatter)
    (x : overflow_mode) : unit =
  overflow_mode_pretty x env fmt

and binop_pretty : binop -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | BitXor -> pp_string out "^"
  | BitAnd -> pp_string out "&"
  | BitOr -> pp_string out "|"
  | Eq -> pp_string out "=="
  | Lt -> pp_string out "<"
  | Le -> pp_string out "<="
  | Ne -> pp_string out "!="
  | Ge -> pp_string out ">="
  | Gt -> pp_string out ">"
  | Add x'0 ->
      overflow_mode_pretty x'0 c out;
      pp_string out ".+"
  | Sub x'1 ->
      overflow_mode_pretty x'1 c out;
      pp_string out ".-"
  | Mul x'2 ->
      overflow_mode_pretty x'2 c out;
      pp_string out ".*"
  | Div x'3 ->
      overflow_mode_pretty x'3 c out;
      pp_string out "./"
  | Rem x'4 ->
      overflow_mode_pretty x'4 c out;
      pp_string out ".%"
  | Shl x'5 ->
      overflow_mode_pretty x'5 c out;
      pp_string out ".<<"
  | Shr x'6 ->
      overflow_mode_pretty x'6 c out;
      pp_string out ".>>"
  | Cmp -> pp_string out "cmp"

and pp_binop (env : fmt_ctx) (fmt : Format.formatter) (x : binop) : unit =
  binop_pretty x env fmt

and llbc_block_pretty : Generated_LlbcAst.block -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with c out (self : Generated_LlbcAst.block).statements ""
    (fun x'1 x'2 x'3 ->
      if llbc_statement_is_printed x'3 x'1 then (
        fmt_ctx_newline x'1 x'2;
        llbc_statement_pretty x'3 x'1 x'2))

and pp_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block) : unit =
  llbc_block_pretty x env fmt

and ullbc_block_pretty : Generated_UllbcAst.block -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_list ullbc_statement_pretty c out ""
    (self : Generated_UllbcAst.block).statements;
  terminator_pretty self.terminator c out;
  pp_string out ";"

and pp_ullbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.block) : unit =
  ullbc_block_pretty x env fmt

and body_pretty : body -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_newline c out;
  let x'4 =
    match self with
    | UnstructuredBody x'0 ->
        pp_string out "{";
        gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty x'0
          (fmt_ctx_increase_indent c)
          out;
        fmt_ctx_newline c out;
        pp_string out "}"
    | StructuredBody x'1 ->
        pp_string out "{";
        gexpr_body_llbc_block_pretty x'1 (fmt_ctx_increase_indent c) out;
        fmt_ctx_newline c out;
        pp_string out "}"
    | TargetDispatchBody x'2 ->
        pp_string out "= target_dispatch {";
        fmt_ctx_join_with (fmt_ctx_increase_indent c) out x'2 ""
          (fun x'23 x'24 x'25 ->
            fmt_ctx_newline x'23 x'24;
            pp_string x'24 (fst x'25);
            pp_string x'24 " => ";
            fun_decl_ref_pretty (snd x'25) x'23 x'24;
            pp_string x'24 ",");
        fmt_ctx_newline c out;
        pp_string out "}"
    | ExternBody (symbol, definition) ->
        pp_string out "= <extern:";
        pp_string out symbol;
        pp_string out ">";
        let x'50 =
          match definition with
          | StronglyLinked x'47 ->
              pp_string out " linked(strong) to ";
              fun_decl_ref_pretty x'47 c out
          | WeaklyLinked x'48 ->
              pp_string out " linked(weak) to ";
              fmt_ctx_list fun_decl_ref_pretty c out ", " x'48
          | AllocatorShim x'49 ->
              pp_string out " linked(alloc) to ";
              fun_decl_ref_pretty x'49 c out
          | Unlinked -> ()
        in
        ()
    | IntrinsicBody (name, arg_names, fallback, fallback_is_spec) -> (
        pp_string out "= <intrinsic:";
        pp_string out name;
        pp_string out ">";
        match fallback with
        | Some x'72 ->
            pp_string out " with fallback";
            if fallback_is_spec then pp_string out " (spec)";
            pp_string out " ";
            fun_decl_ref_pretty x'72 c out
        | _ -> ())
    | OpaqueBody -> pp_string out "= <opaque>"
    | MissingBody -> pp_string out "= <missing>"
    | ErrorBody x'3 ->
        pp_string out "= error(\"";
        pp_string out x'3.msg;
        pp_string out "\")"
  in
  ()

and pp_body (env : fmt_ctx) (fmt : Format.formatter) (x : body) : unit =
  body_pretty x env fmt

and call_pretty : call -> fmt_ctx -> output -> unit =
 fun self c out ->
  fn_operand_pretty self.func c out;
  pp_string out "(";
  fmt_ctx_list operand_pretty c out ", " (self : call).args;
  pp_string out ")"

and pp_call (env : fmt_ctx) (fmt : Format.formatter) (x : call) : unit =
  call_pretty x env fmt

and asm_register_pretty : asm_register -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Explicit x'0 -> fmt_ctx_quoted c out (fun x'3 x'4 -> pp_string x'4 x'0)
  | Class x'1 -> pp_string out x'1

and pp_asm_register (env : fmt_ctx) (fmt : Format.formatter) (x : asm_register)
    : unit =
  asm_register_pretty x env fmt

and asm_operand_pretty : asm_operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | In (reg, value) ->
      pp_string out "in(";
      asm_register_pretty reg c out;
      pp_string out ") ";
      operand_pretty value c out
  | Out (reg1, late, place) ->
      pp_string out (if late then "lateout" else "out");
      pp_string out "(";
      asm_register_pretty reg1 c out;
      pp_string out ") ";
      let x'20 =
        match place with
        | None -> pp_string out "_"
        | Some x'19 -> place_pretty x'19 c out
      in
      ()
  | InOut (reg2, late1, in_value, out_place) ->
      pp_string out (if late1 then "inlateout" else "inout");
      pp_string out "(";
      asm_register_pretty reg2 c out;
      pp_string out ") ";
      operand_pretty in_value c out;
      pp_string out " => ";
      let x'40 =
        match out_place with
        | None -> pp_string out "_"
        | Some x'39 -> place_pretty x'39 c out
      in
      ()
  | Const x'0 ->
      pp_string out "const ";
      constant_expr_pretty x'0 c out
  | SymFn x'1 ->
      pp_string out "sym ";
      fn_ptr_pretty x'1 c out
  | SymStatic x'2 ->
      pp_string out "sym ";
      global_decl_ref_pretty x'2 c out
  | Label x'3 ->
      pp_string out "label(branch ";
      Format.pp_print_int out (BranchId.to_int x'3);
      pp_string out ")"

and pp_asm_operand (env : fmt_ctx) (fmt : Format.formatter) (x : asm_operand) :
    unit =
  asm_operand_pretty x env fmt

and inline_asm_pretty : inline_asm -> fmt_ctx -> output -> unit =
 fun self c out ->
  let options = self.options in
  let flags =
    List.filter
      (fun x'2 -> fst x'2)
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
  pp_string out
    (match (self : inline_asm).kind with
    | Asm -> "asm"
    | NakedAsm -> "naked_asm");
  pp_string out "!(";
  fmt_ctx_quoted c out (fun x'13 x'14 ->
      fmt_ctx_join_with x'13 x'14 self.template "" (fun x'16 x'17 x'18 ->
          asm_template_piece_pretty x'18 x'16 x'17));
  fmt_ctx_join_with c out self.operands "" (fun x'23 x'24 x'25 ->
      pp_string x'24 ", ";
      asm_operand_pretty x'25 x'23 x'24);
  if
    not
      (match flags with
      | [] -> true
      | _ -> false)
  then (
    pp_string out ", options(";
    fmt_ctx_join_with c out flags ", " (fun x'34 x'35 x'36 ->
        pp_string x'35 (snd x'36));
    pp_string out ")");
  pp_string out ")"

and pp_inline_asm (env : fmt_ctx) (fmt : Format.formatter) (x : inline_asm) :
    unit =
  inline_asm_pretty x env fmt

and asm_template_piece_pretty : asm_template_piece -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  match self with
  | AsmTemplateText x'0 ->
      fmt_ctx_join_with c out (str_chars x'0) "" (fun x'3 x'4 x'5 ->
          if x'5 = Uchar.of_int 123 then pp_string x'4 (uchar_to_utf8 x'5)
          else if x'5 = Uchar.of_int 125 then pp_string x'4 (uchar_to_utf8 x'5);
          pp_string x'4 (uchar_to_utf8 x'5))
  | AsmTemplatePlaceholder (operand_id, modifier, span) ->
      pp_string out "{";
      Format.pp_print_int out (AsmOperandId.to_int operand_id);
      (match modifier with
      | Some x'21 ->
          pp_string out ":";
          pp_string out (uchar_to_utf8 x'21)
      | _ -> ());
      pp_string out "}"

and pp_asm_template_piece (env : fmt_ctx) (fmt : Format.formatter)
    (x : asm_template_piece) : unit =
  asm_template_piece_pretty x env fmt

and unsizing_metadata_pretty : unsizing_metadata -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x'6 = fun tref -> trait_ref_pretty tref c out in
  match self with
  | MetaLength x'0 -> constant_expr_pretty x'0 c out
  | MetaVTable (x'1, x'2) -> constant_expr_pretty x'2 c out
  | MetaVTableUpcast x'3 -> (
      match x'3 with
      | None -> pp_string out " at <unknown>"
      | Some x'7 ->
          pp_string out " at [";
          fmt_ctx_list field_id_pretty c out ", " x'7;
          pp_string out "]")
  | MetaUnsizeClause x'4 -> x'6 x'4
  | MetaCoerceUnsizedClause x'5 -> x'6 x'5

and pp_unsizing_metadata (env : fmt_ctx) (fmt : Format.formatter)
    (x : unsizing_metadata) : unit =
  unsizing_metadata_pretty x env fmt

and cast_kind_pretty : cast_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | CastScalar x'0 ->
      pp_string out "cast<";
      scalar_type_pretty x'0 c out;
      pp_string out ">"
  | CastRawPtr x'1 ->
      pp_string out "cast<";
      ty_pretty x'1 c out;
      pp_string out ">"
  | CastPtrExposeProvenance x'2 ->
      pp_string out "cast_expose<";
      integer_type_pretty x'2 c out;
      pp_string out ">"
  | CastPtrWithExposedProvenance x'3 ->
      pp_string out "cast_with_exposed<";
      ty_pretty x'3 c out;
      pp_string out ">"
  | CastFnDefToFnPtr -> pp_string out "fn_def_to_fn_ptr"
  | CastFnPtrToUnsafe -> pp_string out "fn_ptr_to_unsafe"
  | CastSubtype x'4 ->
      pp_string out "subtype<";
      ty_pretty x'4 c out;
      pp_string out ">"
  | CastUnsize (x'5, x'6, x'7) ->
      pp_string out "unsize_cast<";
      ty_pretty x'5 c out;
      pp_string out ", ";
      unsizing_metadata_pretty x'6 c out;
      pp_string out ">"
  | CastTransmute x'8 ->
      pp_string out "transmute<";
      ty_pretty x'8 c out;
      pp_string out ">"
  | CastBoxDerefTransmute x'9 ->
      pp_string out "box_deref_transmute<";
      ty_pretty x'9 c out;
      pp_string out ">"
  | CastConcretize (x'10, x'11) ->
      pp_string out "concretize<";
      ty_pretty x'10 c out;
      pp_string out ">"

and pp_cast_kind (env : fmt_ctx) (fmt : Format.formatter) (x : cast_kind) : unit
    =
  cast_kind_pretty x env fmt

and de_bruijn_var_trait_clause_id_pretty :
    trait_clause_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  bound_var trait_clause_id_pretty c out self "TraitClause"
    (fun x'1 x'2 -> List.nth_opt x'1.trait_clauses (TraitClauseId.to_int x'2))
    (fun x'7 -> None)

and pp_de_bruijn_var_trait_clause_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_clause_id de_bruijn_var) : unit =
  de_bruijn_var_trait_clause_id_pretty x env fmt

and de_bruijn_var_const_generic_var_id_pretty :
    const_generic_var_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  bound_var const_generic_var_id_pretty c out self "@ConstGeneric"
    (fun x'1 x'2 ->
      List.nth_opt (x'1 : generic_params).const_generics
        (ConstGenericVarId.to_int x'2))
    (fun x'7 -> Some (x'7 : const_generic_param).name)

and pp_de_bruijn_var_const_generic_var_id (env : fmt_ctx)
    (fmt : Format.formatter) (x : const_generic_var_id de_bruijn_var) : unit =
  de_bruijn_var_const_generic_var_id_pretty x env fmt

and de_bruijn_var_region_id_pretty :
    region_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  bound_var region_id_pretty c out self "'_"
    (fun x'1 x'2 ->
      List.nth_opt (x'1 : generic_params).regions (RegionId.to_int x'2))
    (fun x'7 -> (x'7 : region_param).name)

and pp_de_bruijn_var_region_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : region_id de_bruijn_var) : unit =
  de_bruijn_var_region_id_pretty x env fmt

and de_bruijn_var_type_var_id_pretty :
    type_var_id de_bruijn_var -> fmt_ctx -> output -> unit =
 fun self c out ->
  bound_var type_var_id_pretty c out self "@Type"
    (fun x'1 x'2 ->
      List.nth_opt (x'1 : generic_params).types (TypeVarId.to_int x'2))
    (fun x'7 -> Some (x'7 : type_param).name)

and pp_de_bruijn_var_type_var_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : type_var_id de_bruijn_var) : unit =
  de_bruijn_var_type_var_id_pretty x env fmt

and const_generic_param_pretty :
    const_generic_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out "const ";
  pp_string out (self : const_generic_param).name;
  pp_string out " : ";
  ty_pretty (self : const_generic_param).ty c out

and pp_const_generic_param (env : fmt_ctx) (fmt : Format.formatter)
    (x : const_generic_param) : unit =
  const_generic_param_pretty x env fmt

and declaration_group_pretty : declaration_group -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | TypeGroup x'0 ->
      pp_string out "Type decls group: ";
      g_declaration_group_pretty type_decl_id_pretty x'0 c out
  | FunGroup x'1 ->
      pp_string out "Fun decls group: ";
      g_declaration_group_pretty fun_decl_id_pretty x'1 c out
  | GlobalGroup x'2 ->
      pp_string out "Global decls group: ";
      g_declaration_group_pretty global_decl_id_pretty x'2 c out
  | TraitDeclGroup x'3 ->
      pp_string out "Trait decls group: ";
      g_declaration_group_pretty trait_decl_id_pretty x'3 c out
  | TraitImplGroup x'4 ->
      pp_string out "Trait impls group: ";
      g_declaration_group_pretty trait_impl_id_pretty x'4 c out
  | MixedGroup x'5 ->
      pp_string out "Mixed group: ";
      g_declaration_group_pretty item_id_pretty x'5 c out

and pp_declaration_group (env : fmt_ctx) (fmt : Format.formatter)
    (x : declaration_group) : unit =
  declaration_group_pretty x env fmt

and discriminator_pretty : discriminator -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Known x'0 -> fmt_ctx_current_variant_name c out x'0
  | Invalid -> pp_string out "invalid"
  | Branch (offset, int_ty, children, fallback) ->
      pp_string out "read at offset ";
      offset_expr_pretty offset c out;
      pp_string out " { ";
      fmt_ctx_join_with c out children "" (fun x'11 x'12 x'13 ->
          let range = fst x'13 in
          if range.range_start = range.range_end then
            integer_value_pretty range.range_start x'11 x'12
          else (
            integer_value_pretty range.range_start x'11 x'12;
            pp_string x'12 "..=";
            integer_value_pretty range.range_end x'11 x'12);
          pp_string x'12 " => ";
          discriminator_pretty (snd x'13) x'11 x'12;
          pp_string x'12 ", ");
      pp_string out "_ => ";
      discriminator_pretty fallback c out;
      pp_string out " }"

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
    pp_string out "exists<";
    fmt_ctx_list type_param_pretty c1 out ", "
      (List.filteri (fun x'16 x'17 -> x'16 >= 1) types);
    pp_string out "> ");
  fmt_ctx_join_with c1 out trait_clauses " + " (fun x'22 x'23 x'24 ->
      let cstrs =
        List.filter
          (fun x'29 ->
            trait_ref_dyn_clause_id
              (x'29 : _ region_binder).binder_value.trait_ref
            = x'24.clause_id)
          params.trait_type_constraints
      in
      let pred =
        snd
          (trait_decl_ref_split_self (x'24.trait : _ region_binder).binder_value)
      in
      let has_generics =
        if generic_args_has_explicits (pred : trait_decl_ref).generics then true
        else
          not
            (match cstrs with
            | [] -> true
            | _ -> false)
      in
      let c2 = fmt_ctx_push_bound_regions x'22 x'24.trait.binder_regions in
      region_binder_pretty_for x'24.trait c2 x'23;
      trait_decl_id_pretty (pred : trait_decl_ref).id c2 x'23;
      let x'39 =
        if has_generics then (
          pp_string x'23 "<";
          generic_args_pretty_explicits (pred : trait_decl_ref).generics c2 x'23)
      in
      if generic_args_has_explicits (pred : trait_decl_ref).generics then
        if
          not
            (match cstrs with
            | [] -> true
            | _ -> false)
        then pp_string x'23 ", ";
      fmt_ctx_join_with x'22 x'23 cstrs ", " (fun x'54 x'55 x'56 ->
          let c3 = fmt_ctx_push_bound_regions x'54 x'56.binder_regions in
          let cstr = (x'56 : _ region_binder).binder_value in
          trait_ref_dyn_clause_path cstr.trait_ref c3 x'55;
          fmt_ctx_assoc_type_name c3 x'55
            (trait_ref_trait_id cstr.trait_ref)
            cstr.type_id;
          pp_string x'55 " = ";
          ty_pretty (cstr : trait_type_constraint).ty c3 x'55);
      if has_generics then pp_string x'23 ">");
  if
    match trait_clauses with
    | [] -> true
    | _ -> false
  then ()
  else if
    List.exists
      (fun x'3 ->
        not (region_is_erased (snd (x'3 : _ region_binder).binder_value)))
      outlives
  then pp_string out " + ";
  fmt_ctx_join_with c1 out
    (List.filter
       (fun x'79 ->
         not (region_is_erased (snd (x'79 : _ region_binder).binder_value)))
       outlives)
    " + "
    (fun x'83 x'84 x'85 ->
      region_binder_pretty_as_for_with x'85 x'83 x'84 (fun x'87 x'88 x'89 ->
          region_pretty (snd x'89) x'87 x'88))

and pp_dyn_predicate (env : fmt_ctx) (fmt : Format.formatter)
    (x : dyn_predicate) : unit =
  dyn_predicate_pretty x env fmt

and field_pretty : field -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out self.field_name;
  pp_string out ": ";
  ty_pretty self.field_ty c out

and pp_field (env : fmt_ctx) (fmt : Format.formatter) (x : field) : unit =
  field_pretty x env fmt

and float_type_pretty : float_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out
    (match self with
    | F16 -> "f16"
    | F32 -> "f32"
    | F64 -> "f64"
    | F128 -> "f128")

and pp_float_type (env : fmt_ctx) (fmt : Format.formatter) (x : float_type) :
    unit =
  float_type_pretty x env fmt

and float_value_pretty : float_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out self.float_value;
  float_type_pretty self.float_ty c out

and pp_float_value (env : fmt_ctx) (fmt : Format.formatter) (x : float_value) :
    unit =
  float_value_pretty x env fmt

and fn_operand_pretty : fn_operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | FnOpRegular x'0 -> fn_ptr_pretty x'0 c out
  | FnOpDynamic (x'1, x'2) ->
      pp_string out "(";
      operand_pretty x'1 c out;
      pp_string out ")";
      region_args_pretty x'2 c out

and pp_fn_operand (env : fmt_ctx) (fmt : Format.formatter) (x : fn_operand) :
    unit =
  fn_operand_pretty x env fmt

and fn_ptr_pretty : fn_ptr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x'4 =
    match (self : fn_ptr).kind with
    | Fun x'1 -> fun_decl_id_pretty x'1 c out
    | TraitMethod (x'2, x'3) ->
        trait_ref_pretty x'2 c out;
        pp_string out "::";
        fmt_ctx_method_name c out (trait_ref_trait_id x'2) x'3
  in
  generic_args_pretty (self : fn_ptr).generics c out

and pp_fn_ptr (env : fmt_ctx) (fmt : Format.formatter) (x : fn_ptr) : unit =
  fn_ptr_pretty x env fmt

and fun_decl_pretty : fun_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_meta_item_intro (self : fun_decl).item_meta c out
    (fun x'1 x'2 ->
      if ((self : fun_decl).signature : fun_sig).is_unsafe then
        pp_string x'2 "unsafe ";
      if not (rustc_extern_abi_is_rust (self : fun_decl).signature.abi) then (
        pp_string x'2 "extern \"";
        rustc_extern_abi_pretty (self : fun_decl).signature.abi x'1 x'2;
        pp_string x'2 "\" ");
      pp_string x'2 "fn")
    (IdFun (self : fun_decl).def_id);
  let c1 = fmt_ctx_set_generics c (self : fun_decl).generics in
  let inputs = (self : fun_decl).signature.inputs in
  let args_of_locals =
   fun x'16 x'17 x'18 ->
    fmt_ctx_join_with
      (fmt_ctx_set_locals x'16 x'18)
      x'17
      (List.of_seq
         (Seq.zip (List.to_seq inputs)
            (List.to_seq
               (List.filteri
                  (fun x'26 x'27 -> x'26 >= 1)
                  (x'18 : locals).locals))))
      ", "
      (fun x'31 x'32 x'33 ->
        local_id_pretty (snd x'33 : local).index x'31 x'32;
        pp_string x'32 ": ";
        ty_pretty (fst x'33) x'31 x'32)
  in
  generic_params_pretty_bracketed (self : fun_decl).generics c1 out;
  pp_string out "(";
  let x'48 =
    match (self : fun_decl).body with
    | UnstructuredBody x'44 ->
        args_of_locals c1 out (x'44 : _ gexpr_body).locals
    | StructuredBody x'45 -> args_of_locals c1 out (x'45 : _ gexpr_body).locals
    | TargetDispatchBody x'46 ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun x'51 x'52 -> (x'51, x'52)) inputs)
          ", "
          (fun x'54 x'55 x'56 ->
            local_id_pretty (LocalId.of_int (fst x'56 + 1)) x'54 x'55;
            pp_string x'55 ": ";
            ty_pretty (snd x'56) x'54 x'55)
    | ExternBody (symbol, definition) ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun x'62 x'63 -> (x'62, x'63)) inputs)
          ", "
          (fun x'65 x'66 x'67 ->
            local_id_pretty (LocalId.of_int (fst x'67 + 1)) x'65 x'66;
            pp_string x'66 ": ";
            ty_pretty (snd x'67) x'65 x'66)
    | IntrinsicBody (name, arg_names, fallback, fallback_is_spec) ->
        fmt_ctx_join_with c1 out
          (List.mapi
             (fun x'75 x'76 -> (x'75, x'76))
             (List.of_seq
                (Seq.zip (List.to_seq inputs) (List.to_seq arg_names))))
          ", "
          (fun x'78 x'79 x'80 ->
            (match snd (snd x'80) with
            | Some x'81 -> pp_string x'79 x'81
            | _ -> ());
            pp_string x'79 "_";
            Format.pp_print_int x'79 (fst x'80 + 1);
            pp_string x'79 ": ";
            ty_pretty (fst (snd x'80)) x'78 x'79)
    | OpaqueBody ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun x'96 x'97 -> (x'96, x'97)) inputs)
          ", "
          (fun x'99 x'100 x'101 ->
            local_id_pretty (LocalId.of_int (fst x'101 + 1)) x'99 x'100;
            pp_string x'100 ": ";
            ty_pretty (snd x'101) x'99 x'100)
    | MissingBody ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun x'107 x'108 -> (x'107, x'108)) inputs)
          ", "
          (fun x'110 x'111 x'112 ->
            local_id_pretty (LocalId.of_int (fst x'112 + 1)) x'110 x'111;
            pp_string x'111 ": ";
            ty_pretty (snd x'112) x'110 x'111)
    | ErrorBody x'47 ->
        fmt_ctx_join_with c1 out
          (List.mapi (fun x'118 x'119 -> (x'118, x'119)) inputs)
          ", "
          (fun x'121 x'122 x'123 ->
            local_id_pretty (LocalId.of_int (fst x'123 + 1)) x'121 x'122;
            pp_string x'122 ": ";
            ty_pretty (snd x'123) x'121 x'122)
  in
  if (self : fun_decl).signature.is_variadic then (
    if
      not
        (match inputs with
        | [] -> true
        | _ -> false)
    then pp_string out ", ";
    pp_string out "...");
  pp_string out ")";
  if not ((self : fun_decl).signature.output = mk_unit_ty) then (
    pp_string out " -> ";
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
  let x'0 = (self : _ region_binder).binder_value in
  let abi = x'0.abi in
  let inputs = x'0.inputs in
  let output = x'0.output in
  if (x'0 : fun_sig).is_unsafe then pp_string out "unsafe ";
  if not (rustc_extern_abi_is_rust abi) then (
    pp_string out "extern \"";
    rustc_extern_abi_pretty abi c1 out;
    pp_string out "\" ");
  pp_string out "fn";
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
    pp_string out "<";
    region_binder_pretty_params self c1 out;
    pp_string out ">");
  pp_string out "(";
  fmt_ctx_list ty_pretty c1 out ", " inputs;
  if x'0.is_variadic then (
    if
      not
        (match inputs with
        | [] -> true
        | _ -> false)
    then pp_string out ", ";
    pp_string out "...");
  pp_string out ")";
  if not (output = mk_unit_ty) then (
    pp_string out " -> ";
    ty_pretty output c1 out)

and pp_region_binder_fun_sig (env : fmt_ctx) (fmt : Format.formatter)
    (x : fun_sig region_binder) : unit =
  region_binder_fun_sig_pretty x env fmt

and region_binder_trait_decl_ref_pretty :
    trait_decl_ref region_binder -> fmt_ctx -> output -> unit =
 fun self c out -> region_binder_pretty_as_for trait_decl_ref_pretty self c out

and pp_region_binder_trait_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_ref region_binder) : unit =
  region_binder_trait_decl_ref_pretty x env fmt

and g_declaration_group_pretty :
    'a0.
    ('a0 -> fmt_ctx -> output -> unit) ->
    'a0 g_declaration_group ->
    fmt_ctx ->
    output ->
    unit =
 fun x'0 self c out ->
  match self with
  | NonRecGroup x'1 ->
      pp_string out "Non rec: ";
      x'0 x'1 c out
  | RecGroup x'2 ->
      pp_string out "Rec: ";
      fmt_ctx_list x'0 c out ", " x'2

and generic_args_pretty : generic_args -> fmt_ctx -> output -> unit =
 fun self c out ->
  if generic_args_has_explicits self then (
    pp_string out "<";
    generic_args_pretty_explicits self c out;
    pp_string out ">");
  if generic_args_has_implicits self then (
    pp_string out "[";
    fmt_ctx_list poly_trait_ref_pretty c out ", " self.trait_refs;
    pp_string out "]")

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
    pp_string out "<";
    fmt_ctx_list region_pretty c out ", " (self : region_args).regions;
    pp_string out ">")

and pp_region_args (env : fmt_ctx) (fmt : Format.formatter) (x : region_args) :
    unit =
  region_args_pretty x env fmt

and gexpr_body_llbc_block_pretty :
    Generated_LlbcAst.block gexpr_body -> fmt_ctx -> output -> unit =
 fun self c out ->
  gexpr_body_pretty_with self c out (fun x'1 x'2 x'3 ->
      pp_string x'2 "\n";
      llbc_block_pretty x'3 x'1 x'2)

and pp_gexpr_body_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block gexpr_body) : unit =
  gexpr_body_llbc_block_pretty x env fmt

and gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty :
    Generated_UllbcAst.block list gexpr_body -> fmt_ctx -> output -> unit =
 fun self c out ->
  gexpr_body_pretty_with self c out (fun x'1 x'2 x'3 ->
      fmt_ctx_join_with x'1 x'2
        (List.map
           (fun x'10 ->
             (Generated_UllbcAst.BlockId.of_int (fst x'10), snd x'10))
           (List.mapi (fun x'8 x'9 -> (x'8, x'9)) x'3))
        ""
        (fun x'13 x'14 x'15 ->
          let block = snd x'15 in
          pp_string x'14 "\n";
          fmt_ctx_newline x'13 x'14;
          pp_string x'14 "bb";
          Format.pp_print_int x'14
            (Generated_UllbcAst.BlockId.to_int (fst x'15));
          pp_string x'14
            (match (block : Generated_UllbcAst.block).kind with
            | Regular -> ""
            | Cleanup -> " (cleanup)"
            | Terminate -> " (terminate)");
          pp_string x'14 ": {";
          ullbc_block_pretty block (fmt_ctx_increase_indent x'13) x'14;
          fmt_ctx_newline x'13 x'14;
          pp_string x'14 "}"))

and pp_gexpr_body_index_vec_ullbc_block_id_ullbc_block (env : fmt_ctx)
    (fmt : Format.formatter) (x : Generated_UllbcAst.block list gexpr_body) :
    unit =
  gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty x env fmt

and global_decl_pretty : global_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_meta_item_intro (self : global_decl).item_meta c out
    (fun x'1 x'2 ->
      match self.global_kind with
      | Static (is_mut, is_safe, is_thread_local) ->
          if not is_safe then pp_string x'2 "unsafe ";
          if is_thread_local then pp_string x'2 "thread_local"
          else pp_string x'2 "static";
          if is_mut then pp_string x'2 " mut"
      | NamedConst -> pp_string x'2 "const"
      | AnonConst -> pp_string x'2 "const"
      | VTableGlobal -> pp_string x'2 "vtable")
    (IdGlobal (self : global_decl).def_id);
  let c1 = fmt_ctx_set_generics c (self : global_decl).generics in
  generic_params_pretty_bracketed (self : global_decl).generics c1 out;
  pp_string out ": ";
  ty_pretty (self : global_decl).ty c1 out;
  generic_params_pretty_where (self : global_decl).generics c1 out;
  if generic_params_has_predicates (self : global_decl).generics then
    fmt_ctx_newline c1 out;
  pp_string out " = ";
  constant_expr_pretty (self : global_decl).value c1 out;
  if
    not
      (((self : global_decl).ptr_metadata : constant_expr_contents).ty
     = mk_unit_ty)
  then (
    pp_string out " with_metadata(";
    constant_expr_pretty (self : global_decl).ptr_metadata c1 out;
    pp_string out ")")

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
  pp_string out "{";
  let x'4 =
    match self with
    | ImplElemTy x'3 ->
        ty_pretty (x'3 : _ binder).binder_value
          (fmt_ctx_set_generics c x'3.binder_params)
          out
    | ImplElemTrait (impl_id, impl_trait, is_negative) -> (
        let c1 = fmt_ctx_set_generics c impl_trait.binder_params in
        let x'7 =
          trait_decl_ref_split_self (impl_trait : _ binder).binder_value
        in
        let impl_trait1 = snd x'7 in
        let negative = if is_negative then "!" else "" in
        match fst x'7 with
        | None ->
            pp_string out "impl ";
            pp_string out negative;
            trait_decl_ref_pretty impl_trait1 c1 out
        | Some x'8 ->
            pp_string out "impl ";
            pp_string out negative;
            trait_decl_ref_pretty impl_trait1 c1 out;
            pp_string out " for ";
            ty_pretty x'8 c1 out)
  in
  pp_string out "}"

and pp_impl_elem (env : fmt_ctx) (fmt : Format.formatter) (x : impl_elem) : unit
    =
  impl_elem_pretty x env fmt

and int_ty_pretty : int_ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out
    (match self with
    | Isize -> "isize"
    | I8 -> "i8"
    | I16 -> "i16"
    | I32 -> "i32"
    | I64 -> "i64"
    | I128 -> "i128")

and pp_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : int_ty) : unit =
  int_ty_pretty x env fmt

and u_int_ty_pretty : u_int_ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out
    (match self with
    | Usize -> "usize"
    | U8 -> "u8"
    | U16 -> "u16"
    | U32 -> "u32"
    | U64 -> "u64"
    | U128 -> "u128")

and pp_u_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : u_int_ty) : unit =
  u_int_ty_pretty x env fmt

and integer_type_pretty : integer_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Signed x'0 -> int_ty_pretty x'0 c out
  | Unsigned x'1 -> u_int_ty_pretty x'1 c out

and pp_integer_type (env : fmt_ctx) (fmt : Format.formatter) (x : integer_type)
    : unit =
  integer_type_pretty x env fmt

and inhabited_predicate_pretty :
    inhabited_predicate -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | InhabitedPredicateTrue -> pp_string out "true"
  | InhabitedPredicateFalse -> pp_string out "false"
  | InhabitedPredicateConstIsZero x'1 ->
      constant_expr_pretty x'1 c out;
      pp_string out " == 0"
  | InhabitedPredicateGenericType (x'2, x'3) -> (
      match x'3 with
      | Layout ->
          pp_string out "if_inhabited(";
          ty_pretty x'2 c out;
          pp_string out ")"
      | Opsem ->
          pp_string out "if_opsem_inhabited(";
          ty_pretty x'2 c out;
          pp_string out ")")
  | InhabitedPredicateAnd x'4 ->
      pp_string out "(";
      fmt_ctx_list inhabited_predicate_pretty c out " && " x'4;
      pp_string out ")"
  | InhabitedPredicateOr x'5 ->
      pp_string out "(";
      fmt_ctx_list inhabited_predicate_pretty c out " || " x'5;
      pp_string out ")"

and pp_inhabited_predicate (env : fmt_ctx) (fmt : Format.formatter)
    (x : inhabited_predicate) : unit =
  inhabited_predicate_pretty x env fmt

and layout_pretty : layout -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_newline c out;
  pp_string out "size: ";
  size_pretty (self : layout).size c out;
  pp_string out ",";
  fmt_ctx_newline c out;
  pp_string out "align: ";
  size_pretty (self : layout).align c out;
  pp_string out ",";
  fmt_ctx_newline c out;
  pp_string out "discriminator: ";
  let x'17 =
    match self.discriminator with
    | None -> pp_string out "none"
    | Some x'16 -> discriminator_pretty x'16 c out
  in
  pp_string out ",";
  fmt_ctx_newline c out;
  pp_string out "layout_inhabited: ";
  inhabited_predicate_pretty self.layout_inhabited c out;
  pp_string out ",";
  fmt_ctx_newline c out;
  pp_string out "opsem_inhabited: ";
  inhabited_predicate_pretty self.opsem_inhabited c out;
  pp_string out ",";
  fmt_ctx_newline c out;
  pp_string out "variants: [";
  fmt_ctx_join_with
    (fmt_ctx_increase_indent c)
    out
    (List.map
       (fun x'48 -> (VariantId.of_int (fst x'48), snd x'48))
       (List.mapi (fun x'46 x'47 -> (x'46, x'47)) self.variant_layouts))
    ""
    (fun x'51 x'52 x'53 ->
      let variant_id = fst x'53 in
      fmt_ctx_newline x'51 x'52;
      fmt_ctx_current_variant_name x'51 x'52 variant_id;
      pp_string x'52 ": ";
      let x'61 =
        match snd x'53 with
        | None -> pp_string x'52 "none"
        | Some x'60 -> variant_layout_pretty_variant x'60 x'51 x'52 variant_id
      in
      pp_string x'52 ",");
  fmt_ctx_newline c out;
  pp_string out "],";
  (match self.unsafe_cells with
  | Some x'75 ->
      if
        not
          (match x'75 with
          | [] -> true
          | _ -> false)
      then (
        fmt_ctx_newline c out;
        pp_string out "unsafe cells: [";
        fmt_ctx_list byte_chunk_pretty c out ", " x'75;
        pp_string out "],")
  | _ -> ());
  (match self.union_chunks with
  | Some x'84 ->
      fmt_ctx_newline c out;
      pp_string out "union chunks: [";
      fmt_ctx_list byte_chunk_pretty c out ", " x'84;
      pp_string out "],"
  | _ -> ());
  fmt_ctx_newline c out;
  repr_options_pretty self.repr c out;
  pp_string out ","

and pp_layout (env : fmt_ctx) (fmt : Format.formatter) (x : layout) : unit =
  layout_pretty x env fmt

and scalar_type_pretty : scalar_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | TInteger x'0 -> integer_type_pretty x'0 c out
  | TFloat x'1 -> float_type_pretty x'1 c out
  | TBool -> pp_string out "bool"
  | TChar -> pp_string out "char"

and pp_scalar_type (env : fmt_ctx) (fmt : Format.formatter) (x : scalar_type) :
    unit =
  scalar_type_pretty x env fmt

and local_id_pretty : local_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  match fmt_ctx_local_name c self with
  | None ->
      pp_string out "_";
      Format.pp_print_int out (LocalId.to_int self)
  | Some x'1 -> pp_string out x'1

and pp_local_id (env : fmt_ctx) (fmt : Format.formatter) (x : local_id) : unit =
  local_id_pretty x env fmt

and metadata_value_pretty : metadata_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out
    (match self with
    | LayoutValueDynSize -> "dyn_size"
    | LayoutValueDynAlign -> "dyn_align"
    | LayoutValueSliceLength -> "slice_length")

and pp_metadata_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : metadata_value) : unit =
  metadata_value_pretty x env fmt

and name_pretty : name -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_list path_elem_pretty (fmt_ctx_no_generics c) out "::" self

and pp_name (env : fmt_ctx) (fmt : Format.formatter) (x : name) : unit =
  name_pretty x env fmt

and nullop_pretty : nullop -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out
    (match self with
    | UbChecks -> "ub_checks"
    | OverflowChecks -> "overflow_checks"
    | ContractChecks -> "contract_checks")

and pp_nullop (env : fmt_ctx) (fmt : Format.formatter) (x : nullop) : unit =
  nullop_pretty x env fmt

and operand_pretty : operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Copy (x'0, x'1) ->
      pp_string out "copy ";
      place_pretty x'0 c out
  | Read x'2 ->
      pp_string out "read ";
      place_pretty x'2 c out
  | Move x'3 ->
      pp_string out "move ";
      place_pretty x'3 c out
  | Constant x'4 ->
      pp_string out "const ";
      constant_expr_pretty x'4 c out

and pp_operand (env : fmt_ctx) (fmt : Format.formatter) (x : operand) : unit =
  operand_pretty x env fmt

and offset_expr_pretty : offset_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x'1 =
    match (self : offset_expr).chosen with
    | None -> pp_string out "?"
    | Some x'0 -> Format.pp_print_int out x'0
  in
  match (self : offset_expr).guarantee with
  | Some x'12 ->
      pp_string out " (guaranteed: ";
      offset_guarantee_pretty x'12 c out;
      pp_string out ")"
  | _ -> ()

and pp_offset_expr (env : fmt_ctx) (fmt : Format.formatter) (x : offset_expr) :
    unit =
  offset_expr_pretty x env fmt

and offset_guarantee_pretty : offset_guarantee -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | AtOffset x'0 -> size_expr_pretty x'0 c out
  | GuaranteedAlignment x'1 ->
      pp_string out "aligned(";
      size_expr_pretty x'1 c out;
      pp_string out ")"
  | ReprCField x'2 -> (
      match x'2 with
      | PredecessorField x'9 ->
          pp_string out "repr_c_after(";
          field_id_pretty x'9 c out;
          pp_string out ")"
      | PredecessorTag -> pp_string out "repr_c_after_tag")

and pp_offset_guarantee (env : fmt_ctx) (fmt : Format.formatter)
    (x : offset_guarantee) : unit =
  offset_guarantee_pretty x env fmt

and outlives_pred_pretty : outlives_pred -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x'0 = fst self in
  let x'2 =
    match x'0 with
    | RLlo x'1 -> ty_pretty x'1 c out
    | _ -> region_pretty x'0 c out
  in
  pp_string out ": ";
  region_pretty (snd self) c out

and pp_outlives_pred (env : fmt_ctx) (fmt : Format.formatter)
    (x : outlives_pred) : unit =
  outlives_pred_pretty x env fmt

and path_elem_pretty : path_elem -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | PeIdent (x'0, x'1) ->
      pp_string out x'0;
      if not (Disambiguator.to_int x'1 = 0) then (
        pp_string out "#";
        disambiguator_pretty x'1 c out)
  | PeImpl x'2 -> (
      match x'2 with
      | ImplElemTrait (impl_id, impl_trait, is_negative) -> (
          match trait_impl_short_name c impl_id with
          | Some x'18 -> name_pretty x'18 c out
          | _ -> impl_elem_pretty x'2 c out)
      | _ -> impl_elem_pretty x'2 c out)
  | PeInstantiated x'3 ->
      pp_string out "<";
      generic_args_pretty_explicits (x'3 : _ binder).binder_value
        (fmt_ctx_push_anonymized_params c x'3.binder_params)
        out;
      pp_string out ">"
  | PeTarget x'4 -> pp_string out x'4
  | PeBuiltin (x'5, x'6) -> (
      match x'5 with
      | PeTuple x'32 ->
          pp_string out "(";
          fmt_ctx_list
            (fun x'39 x'40 x'41 -> pp_string x'41 x'39)
            c out ", "
            (List.init x'32 (fun x'38 -> "_"));
          if x'32 = 1 then pp_string out ",";
          pp_string out ")"
      | _ ->
          if not (builtin_path_elem_is_rust_name x'5) then pp_string out "{";
          pp_string out (builtin_path_elem_ident x'5);
          if not (Disambiguator.to_int x'6 = 0) then (
            pp_string out "#";
            disambiguator_pretty x'6 c out);
          if not (builtin_path_elem_is_rust_name x'5) then pp_string out "}")
  | PeError x'7 ->
      pp_string out "{error(\"";
      pp_string out x'7.msg;
      pp_string out "\")}"

and pp_path_elem (env : fmt_ctx) (fmt : Format.formatter) (x : path_elem) : unit
    =
  path_elem_pretty x env fmt

and place_pretty : place -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : place).kind with
  | PlaceLocal x'1 -> local_id_pretty x'1 c out
  | PlaceProjection (x'2, x'3) -> (
      let x'5 = (x'2, x'3) in
      let subplace = fst x'5 in
      match snd x'5 with
      | Deref ->
          pp_string out "(*";
          place_pretty subplace c out;
          pp_string out ")"
      | Field (x'6, x'7) ->
          field_projection place_pretty c out subplace (place_ty subplace) x'6
            x'7
      | PtrMetadata ->
          place_pretty subplace c out;
          pp_string out ".metadata"
      | ProjIndex (offset, from_end) ->
          if from_end then (
            place_pretty subplace c out;
            pp_string out "[-";
            operand_pretty offset c out;
            pp_string out "]")
          else (
            place_pretty subplace c out;
            pp_string out "[";
            operand_pretty offset c out;
            pp_string out "]")
      | Subslice (from, to1, from_end1) ->
          if from_end1 then (
            place_pretty subplace c out;
            pp_string out "[";
            operand_pretty from c out;
            pp_string out "..-";
            operand_pretty to1 c out;
            pp_string out "]")
          else (
            place_pretty subplace c out;
            pp_string out "[";
            operand_pretty from c out;
            pp_string out "..";
            operand_pretty to1 c out;
            pp_string out "]")
      | Offset (bytes, in_bounds, ty, ty_is_sized) ->
          place_pretty subplace c out;
          pp_string out ".";
          pp_string out (if in_bounds then "offset" else "wrapping_offset");
          pp_string out "!(";
          operand_pretty bytes c out;
          pp_string out ")")
  | PlaceGlobal x'4 -> global_decl_ref_pretty x'4 c out

and pp_place (env : fmt_ctx) (fmt : Format.formatter) (x : place) : unit =
  place_pretty x env fmt

and global_place_pretty : global_place -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self.global_place_kind with
  | GlobalPlaceGlobal x'1 -> global_provenance_pretty x'1 c out
  | GlobalPlaceValue x'2 -> constant_expr_pretty x'2 c out
  | GlobalPlaceProjection (x'3, x'4) -> (
      match x'4 with
      | CProjField (x'5, x'6) ->
          field_projection global_place_pretty c out x'3 x'3.global_place_ty x'5
            x'6
      | CProjIndex x'7 ->
          global_place_pretty x'3 c out;
          pp_string out "[";
          integer_value_pretty x'7 c out;
          pp_string out "]"
      | CProjSubslice (from, to1) ->
          global_place_pretty x'3 c out;
          pp_string out "[";
          integer_value_pretty from c out;
          pp_string out "..";
          integer_value_pretty to1 c out;
          pp_string out "]"
      | CProjOffset (count, ty, in_bounds, pointee_is_sized) -> (
          let method1 = if in_bounds then "offset" else "wrapping_offset" in
          match ty with
          | None ->
              global_place_pretty x'3 c out;
              pp_string out ".";
              pp_string out method1;
              pp_string out "!(";
              integer_value_pretty count c out;
              pp_string out ")"
          | Some x'24 ->
              global_place_pretty x'3 c out;
              pp_string out ".";
              pp_string out method1;
              pp_string out "!(";
              integer_value_pretty count c out;
              pp_string out " * size_of::<";
              ty_pretty x'24 c out;
              pp_string out ">())"))

and pp_global_place (env : fmt_ctx) (fmt : Format.formatter) (x : global_place)
    : unit =
  global_place_pretty x env fmt

and poly_trait_ref_pretty : poly_trait_ref -> fmt_ctx -> output -> unit =
 fun self c out -> region_binder_pretty_as_for trait_ref_pretty self c out

and pp_poly_trait_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : poly_trait_ref) : unit =
  poly_trait_ref_pretty x env fmt

and attribute_pretty : attribute -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | AttrOpaque -> pp_string out "#[charon::opaque]"
  | AttrExclude -> pp_string out "#[charon::exclude]"
  | AttrRename x'0 ->
      pp_string out "#[charon::rename(\"";
      pp_string out x'0;
      pp_string out "\")]"
  | AttrVariantsPrefix x'1 ->
      pp_string out "#[charon::variants_prefix(\"";
      pp_string out x'1;
      pp_string out "\")]"
  | AttrVariantsSuffix x'2 ->
      pp_string out "#[charon::variants_suffix(\"";
      pp_string out x'2;
      pp_string out "\")]"
  | AttrTransparent -> pp_string out "#[charon::transparent]"
  | AttrIsContract (kind, target) ->
      pp_string out "#[charon::contract(kind = ";
      fmt_ctx_quoted c out (fun x'46 x'47 -> pp_string x'47 kind);
      pp_string out ", for = ";
      fmt_ctx_quoted c out (fun x'58 x'59 ->
          maybe_assoc_item_id_pretty target x'58 x'59);
      pp_string out ")]"
  | AttrHasContract (kind1, contract) ->
      pp_string out "#[charon::has_contract(kind = ";
      fmt_ctx_quoted c out (fun x'70 x'71 -> pp_string x'71 kind1);
      pp_string out ", contract = ";
      item_id_pretty (IdFun contract) c out;
      pp_string out ")]"
  | AttrDocComment x'3 ->
      fmt_ctx_join_with c out
        (List.mapi (fun x'85 x'86 -> (x'85, x'86)) (str_lines x'3))
        ""
        (fun x'88 x'89 x'90 ->
          if fst x'90 > 0 then fmt_ctx_newline x'88 x'89;
          pp_string x'89 "///";
          pp_string x'89 (snd x'90))
  | AttrBuiltin x'4 ->
      pp_string out "#[";
      rustc_attribute_kind_pretty x'4 c out;
      pp_string out "]"
  | AttrUnknown x'5 ->
      pp_string out "#[";
      raw_attribute_pretty x'5 c out;
      pp_string out "]"

and pp_attribute (env : fmt_ctx) (fmt : Format.formatter) (x : attribute) : unit
    =
  attribute_pretty x env fmt

and rustc_attribute_kind_pretty :
    rustc_attribute_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | RustcAttributeKindAutomaticallyDerived ->
      pp_string out "automatically_derived"
  | RustcAttributeKindCold -> pp_string out "cold"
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
      pp_string out "deprecated";
      if has_since then (
        pp_string out "(";
        if has_since then pp_string out "since = \"";
        let x'91 =
          match deprecation.since with
          | RustcDeprecatedSinceRustcVersion x'89 ->
              Format.pp_print_int out x'89.major;
              pp_string out ".";
              Format.pp_print_int out x'89.minor;
              pp_string out ".";
              Format.pp_print_int out x'89.patch
          | RustcDeprecatedSinceFuture -> pp_string out "future"
          | RustcDeprecatedSinceNonStandard x'90 -> pp_string out x'90
          | RustcDeprecatedSinceUnspecified -> ()
          | RustcDeprecatedSinceErr -> ()
        in
        if has_since then pp_string out "\"";
        if has_since then if has_note then pp_string out ", ";
        (match deprecation.note with
        | Some x'126 ->
            pp_string out "note = \"";
            pp_string out (x'126 : rustc_ident).name;
            pp_string out "\""
        | _ -> ());
        pp_string out ")")
      else if has_note then (
        pp_string out "(";
        if has_since then pp_string out "since = \"";
        let x'33 =
          match deprecation.since with
          | RustcDeprecatedSinceRustcVersion x'31 ->
              Format.pp_print_int out x'31.major;
              pp_string out ".";
              Format.pp_print_int out x'31.minor;
              pp_string out ".";
              Format.pp_print_int out x'31.patch
          | RustcDeprecatedSinceFuture -> pp_string out "future"
          | RustcDeprecatedSinceNonStandard x'32 -> pp_string out x'32
          | RustcDeprecatedSinceUnspecified -> ()
          | RustcDeprecatedSinceErr -> ()
        in
        if has_since then pp_string out "\"";
        if has_since then if has_note then pp_string out ", ";
        (match deprecation.note with
        | Some x'68 ->
            pp_string out "note = \"";
            pp_string out (x'68 : rustc_ident).name;
            pp_string out "\""
        | _ -> ());
        pp_string out ")")
  | RustcAttributeKindExportName (name, span1) ->
      pp_string out "export_name = \"";
      pp_string out name;
      pp_string out "\""
  | RustcAttributeKindFundamental -> pp_string out "fundamental"
  | RustcAttributeKindIgnore (span2, reason) -> (
      pp_string out "ignore";
      match reason with
      | Some x'155 ->
          pp_string out " = \"";
          pp_string out x'155;
          pp_string out "\""
      | _ -> ())
  | RustcAttributeKindInline (x'0, x'1) ->
      pp_string out
        (match x'0 with
        | RustcInlineAttrNone -> "inline"
        | RustcInlineAttrHint -> "inline(hint)"
        | RustcInlineAttrAlways -> "inline(always)"
        | RustcInlineAttrNever -> "inline(never)"
        | RustcInlineAttrForce (attr_span1, reason2) -> "rustc_force_inline")
  | RustcAttributeKindLinkSection name1 ->
      pp_string out "link_section = \"";
      pp_string out name1;
      pp_string out "\""
  | RustcAttributeKindLinkage (x'2, x'3) ->
      pp_string out "linkage = \"";
      pp_string out
        (match x'2 with
        | RustcLinkageAvailableExternally -> "available_externally"
        | RustcLinkageExternalWeak -> "extern_weak"
        | RustcLinkageExternal -> "external"
        | RustcLinkageInternal -> "internal"
        | RustcLinkageLinkOnceAny -> "linkonce"
        | RustcLinkageLinkOnceODR -> "linkonce_odr"
        | RustcLinkageWeakAny -> "weak"
        | RustcLinkageWeakODR -> "weak_odr");
      pp_string out "\""
  | RustcAttributeKindMayDangle x'4 -> pp_string out "may_dangle"
  | RustcAttributeKindNaked x'5 -> pp_string out "naked"
  | RustcAttributeKindNoLink -> pp_string out "no_link"
  | RustcAttributeKindNoMangle x'6 -> pp_string out "no_mangle"
  | RustcAttributeKindNonExhaustive x'7 -> pp_string out "non_exhaustive"
  | RustcAttributeKindOptimize (x'8, x'9) ->
      pp_string out
        (match x'8 with
        | RustcOptimizeAttrDefault -> "optimize(default)"
        | RustcOptimizeAttrDoNotOptimize -> "optimize(none)"
        | RustcOptimizeAttrSpeed -> "optimize(speed)"
        | RustcOptimizeAttrSize -> "optimize(size)")
  | RustcAttributeKindRustcAlign (align, span3) ->
      pp_string out "rustc_align(";
      Format.pp_print_int out align;
      pp_string out ")"
  | RustcAttributeKindRustcAllocator -> pp_string out "rustc_allocator"
  | RustcAttributeKindRustcAllocatorZeroed ->
      pp_string out "rustc_allocator_zeroed"
  | RustcAttributeKindRustcAllocatorZeroedVariant name2 ->
      pp_string out "rustc_allocator_zeroed_variant = \"";
      pp_string out name2;
      pp_string out "\""
  | RustcAttributeKindRustcDeallocator -> pp_string out "rustc_deallocator"
  | RustcAttributeKindRustcIntrinsic llvm -> (
      pp_string out "rustc_intrinsic";
      match llvm with
      | Some x'237 ->
          pp_string out "(llvm = \"";
          pp_string out x'237;
          pp_string out "\")"
      | _ -> ())
  | RustcAttributeKindRustcNoWritable -> pp_string out "rustc_no_writable"
  | RustcAttributeKindRustcNonnullOptimizationGuaranteed ->
      pp_string out "rustc_nonnull_optimization_guaranteed"
  | RustcAttributeKindRustcReallocator -> pp_string out "rustc_reallocator"
  | RustcAttributeKindRustcTestEntrypointMarker -> pp_string out "test"
  | RustcAttributeKindShouldPanic reason1 -> (
      pp_string out "should_panic";
      match reason1 with
      | Some x'263 ->
          pp_string out "(expected = \"";
          pp_string out x'263;
          pp_string out "\")"
      | _ -> ())
  | RustcAttributeKindTargetFeature (features, attr_span, was_forced) ->
      pp_string out "target_feature(";
      pp_string out (if was_forced then "force" else "enable");
      pp_string out " = \"";
      fmt_ctx_join_with c out features "," (fun x'284 x'285 x'286 ->
          pp_string x'285 (fst x'286));
      pp_string out "\")"
  | RustcAttributeKindTrackCaller x'10 -> pp_string out "track_caller"

and pp_rustc_attribute_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_attribute_kind) : unit =
  rustc_attribute_kind_pretty x env fmt

and raw_attribute_pretty : raw_attribute -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out self.path;
  match (self : raw_attribute).args with
  | Some x'4 ->
      pp_string out "(";
      pp_string out x'4;
      pp_string out ")"
  | _ -> ()

and pp_raw_attribute (env : fmt_ctx) (fmt : Format.formatter)
    (x : raw_attribute) : unit =
  raw_attribute_pretty x env fmt

and byte_pretty : byte -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Uninit -> pp_string out "--"
  | Value x'0 -> pp_string out (Printf.sprintf "0x%02x" x'0)
  | Provenance x'1 ->
      pp_string out "&";
      global_provenance_pretty x'1.provenance c out;
      (match x'1.offset with
      | UnsignedInteger (x'12, x'13) ->
          if x'13 <> Z.of_string "0" then (
            pp_string out "+";
            BigInt.pp_big_int out x'13)
      | SignedInteger (x'14, x'15) ->
          if x'15 <> Z.of_string "0" then (
            pp_string out "+";
            BigInt.pp_big_int out x'15));
      pp_string out "[";
      Format.pp_print_int out (x'1 : pointer_fragment).index;
      pp_string out "]"

and pp_byte (env : fmt_ctx) (fmt : Format.formatter) (x : byte) : unit =
  byte_pretty x env fmt

and global_provenance_pretty : global_provenance -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ProvGlobal x'0 -> global_decl_ref_pretty x'0 c out
  | ProvFunction (x'1, x'2) -> fn_ptr_pretty x'1 c out
  | ProvTypeId x'3 ->
      pp_string out "TypeId(";
      ty_pretty x'3 c out;
      pp_string out ")"

and pp_global_provenance (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_provenance) : unit =
  global_provenance_pretty x env fmt

and constant_expr_pretty : constant_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : constant_expr_contents).kind with
  | CBool x'2 -> pp_string out (Bool.to_string x'2)
  | CInteger x'3 -> integer_value_pretty x'3 c out
  | CChar x'4 ->
      pp_string out "'";
      pp_string out (escape_char_debug x'4);
      pp_string out "'"
  | CFloat x'5 -> float_value_pretty x'5 c out
  | CAdt (x'6, x'7) ->
      let ty_ref =
        option_unwrap (ty_as_adt (self : constant_expr_contents).ty)
      in
      if type_decl_ref_is_tuple ty_ref then (
        pp_string out "(";
        fmt_ctx_list constant_expr_pretty c out ", " x'7;
        if List.length x'7 = 1 then pp_string out ",";
        pp_string out ")")
      else
        let x'54 =
          match x'6 with
          | None -> type_decl_id_pretty (ty_ref : type_decl_ref).id c out
          | Some x'53 ->
              fmt_ctx_enum_variant c out (ty_ref : type_decl_ref).id x'53
        in
        pp_string out " { ";
        fmt_ctx_join_with c out
          (List.map
             (fun x'67 -> (FieldId.of_int (fst x'67), snd x'67))
             (List.mapi (fun x'65 x'66 -> (x'65, x'66)) x'7))
          ", "
          (fun x'70 x'71 x'72 ->
            fmt_ctx_field_name x'70 x'71 (ty_ref : type_decl_ref).id x'6
              (fst x'72);
            pp_string x'71 ": ";
            constant_expr_pretty (snd x'72) x'70 x'71);
        pp_string out " }"
  | CArray x'8 ->
      pp_string out "[";
      fmt_ctx_list constant_expr_pretty c out ", " x'8;
      pp_string out "]"
  | CRef (x'9, x'10) -> (
      match x'10 with
      | None ->
          pp_string out "&";
          global_place_pretty x'9 c out
      | Some x'99 ->
          pp_string out "&";
          global_place_pretty x'9 c out;
          pp_string out " with_metadata(";
          unsizing_metadata_pretty x'99 c out;
          pp_string out ")")
  | CPtr (x'11, x'12, x'13) -> (
      let rk =
        match x'11 with
        | RMut -> "&raw mut"
        | RShared -> "&raw const"
      in
      match x'13 with
      | None ->
          pp_string out rk;
          pp_string out " ";
          global_place_pretty x'12 c out
      | Some x'113 ->
          pp_string out rk;
          pp_string out " ";
          global_place_pretty x'12 c out;
          pp_string out " with_metadata(";
          unsizing_metadata_pretty x'113 c out;
          pp_string out ")")
  | CStr x'14 ->
      pp_string out "\"";
      pp_string out (escape_string x'14);
      pp_string out "\""
  | CByteStr x'15 ->
      pp_string out "[";
      fmt_ctx_list
        (fun x'146 x'147 x'148 -> Format.pp_print_int x'148 x'146)
        c out ", " x'15;
      pp_string out "]"
  | CFnDef x'16 -> fn_ptr_pretty x'16 c out
  | CFnPtr x'17 ->
      pp_string out "fnptr(";
      fn_ptr_pretty x'17 c out;
      pp_string out ")"
  | CCast (x'18, x'19) ->
      cast_kind_pretty x'19 c out;
      pp_string out "(";
      constant_expr_pretty x'18 c out;
      pp_string out ")"
  | CPtrNoProvenance x'20 ->
      pp_string out "no-provenance ";
      BigInt.pp_big_int out x'20
  | CExternSymbol x'21 ->
      pp_string out "&raw const <extern:";
      pp_string out x'21;
      pp_string out ">"
  | CTypeId x'22 ->
      pp_string out "TypeId(";
      ty_pretty x'22 c out;
      pp_string out ")"
  | CRawMemory x'23 ->
      pp_string out "RawMemory(";
      fmt_ctx_list byte_pretty c out ", " x'23;
      pp_string out ")"
  | CVar x'24 -> de_bruijn_var_const_generic_var_id_pretty x'24 c out
  | CGlobal x'25 -> global_decl_ref_pretty x'25 c out
  | CCall (x'26, x'27) ->
      fn_ptr_pretty x'26 c out;
      pp_string out "(";
      fmt_ctx_list constant_expr_pretty c out ", " x'27;
      pp_string out ")"
  | CTraitConst (x'28, x'29) ->
      trait_ref_pretty x'28 c out;
      pp_string out "::";
      fmt_ctx_assoc_const_name c out (trait_ref_trait_id x'28) x'29
  | CVTableRef x'30 ->
      pp_string out "&vtable_of(";
      poly_trait_ref_pretty x'30 c out;
      pp_string out ")"
  | CDiscriminant (x'31, x'32) ->
      pp_string out "discriminant_of(";
      fmt_ctx_enum_variant c out (x'31 : type_decl_ref).id x'32;
      pp_string out ")"
  | CRepeat (value, count, value_is_sized) ->
      pp_string out "[";
      constant_expr_pretty value c out;
      pp_string out "; ";
      constant_expr_pretty count c out;
      pp_string out "]"
  | CSizeOf x'33 ->
      pp_string out "size_of::<";
      ty_pretty x'33 c out;
      pp_string out ">()"
  | CAlignOf x'34 ->
      pp_string out "align_of::<";
      ty_pretty x'34 c out;
      pp_string out ">()"
  | COffsetOf (x'35, x'36, x'37) ->
      pp_string out "offset_of(";
      type_decl_ref_pretty x'35 c out;
      pp_string out ".";
      (match x'36 with
      | Some x'245 ->
          fmt_ctx_enum_variant_name c out (x'35 : type_decl_ref).id x'245;
          pp_string out "."
      | _ -> ());
      fmt_ctx_field_name c out (x'35 : type_decl_ref).id x'36 x'37;
      pp_string out ")"
  | COpaque x'38 ->
      pp_string out "Opaque(";
      pp_string out x'38;
      pp_string out ")"

and pp_constant_expr (env : fmt_ctx) (fmt : Format.formatter)
    (x : constant_expr) : unit =
  constant_expr_pretty x env fmt

and byte_chunk_pretty : byte_chunk -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ChunkRange (offset, size) ->
      Format.pp_print_int out offset;
      pp_string out "..";
      Format.pp_print_int out (offset + size)
  | ChunkRepeat (offset1, stride, count, chunks) ->
      if offset1 <> 0 then (
        Format.pp_print_int out offset1;
        pp_string out " + ");
      pp_string out "[";
      fmt_ctx_list byte_chunk_pretty c out ", " chunks;
      pp_string out "] * ";
      Format.pp_print_int out count;
      pp_string out " by ";
      Format.pp_print_int out stride

and pp_byte_chunk (env : fmt_ctx) (fmt : Format.formatter) (x : byte_chunk) :
    unit =
  byte_chunk_pretty x env fmt

and repr_options_pretty : repr_options -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out "repr(";
  pp_string out
    (match self.repr_algo with
    | Rust -> "Rust"
    | C -> "C"
    | Simd -> "simd");
  (match self.align_modif with
  | Some x'7 ->
      let x'10 =
        match x'7 with
        | Align x'8 ->
            pp_string out ", align(";
            Format.pp_print_int out x'8;
            pp_string out ")"
        | Pack x'9 ->
            pp_string out ", packed(";
            Format.pp_print_int out x'9;
            pp_string out ")"
      in
      ()
  | _ -> ());
  if self.transparent then pp_string out ", transparent";
  (match self.explicit_discr_type with
  | Some x'35 ->
      pp_string out ", discriminant ";
      integer_type_pretty x'35 c out
  | _ -> ());
  pp_string out ")"

and pp_repr_options (env : fmt_ctx) (fmt : Format.formatter) (x : repr_options)
    : unit =
  repr_options_pretty x env fmt

and size_pretty : size -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x'2 =
    match (self : size).chosen with
    | None -> pp_string out "?"
    | Some x'1 -> size_expr_pretty x'1 c out
  in
  match (self : size).guarantee with
  | Some x'10 ->
      pp_string out " (guaranteed: ";
      size_expr_pretty x'10 c out;
      pp_string out ")"
  | _ -> ()

and pp_size (env : fmt_ctx) (fmt : Format.formatter) (x : size) : unit =
  size_pretty x env fmt

and size_expr_pretty : size_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | SizeExprConstant x'1 -> constant_expr_pretty x'1 c out
  | SizeExprFromMetadata x'2 -> metadata_value_pretty x'2 c out
  | SizeExprMax x'3 ->
      pp_string out "max(";
      fmt_ctx_list size_expr_pretty c out ", " x'3;
      pp_string out ")"
  | SizeExprMin x'4 ->
      pp_string out "min(";
      fmt_ctx_list size_expr_pretty c out ", " x'4;
      pp_string out ")"
  | SizeExprPlus (x'5, x'6) ->
      pp_string out "(";
      size_expr_pretty x'5 c out;
      pp_string out " + ";
      size_expr_pretty x'6 c out;
      pp_string out ")"
  | SizeExprScale (x'7, x'8) ->
      pp_string out "(";
      size_expr_pretty x'7 c out;
      pp_string out " * ";
      constant_expr_pretty x'8 c out;
      pp_string out ")"
  | SizeExprAtLeast x'9 ->
      pp_string out "at_least(";
      size_expr_pretty x'9 c out;
      pp_string out ")"
  | SizeExprAlignTo (base, target_align) ->
      pp_string out "align_to(";
      size_expr_pretty base c out;
      pp_string out ", ";
      size_expr_pretty target_align c out;
      pp_string out ")"
  | SizeExprIfInhabited (ty, then_size, else_size) ->
      pp_string out "if_inhabited(";
      ty_pretty ty c out;
      pp_string out ", ";
      size_expr_pretty then_size c out;
      pp_string out ", ";
      size_expr_pretty else_size c out;
      pp_string out ")"

and pp_size_expr (env : fmt_ctx) (fmt : Format.formatter) (x : size_expr) : unit
    =
  size_expr_pretty x env fmt

and region_pretty : region -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | RVar x'0 -> de_bruijn_var_region_id_pretty x'0 c out
  | RLlo x'1 ->
      pp_string out "'llo<";
      ty_pretty x'1 c out;
      pp_string out ">"
  | RIntersection (x'2, x'3) ->
      let regions = (x'2, x'3) in
      pp_string out "(";
      region_pretty (fst regions) c out;
      pp_string out " ∩ ";
      region_pretty (snd regions) c out;
      pp_string out ")"
  | RStatic -> pp_string out "'static"
  | RBody x'4 ->
      pp_string out "'";
      region_id_pretty x'4 c out
  | RErased -> pp_string out "'_"

and pp_region (env : fmt_ctx) (fmt : Format.formatter) (x : region) : unit =
  region_pretty x env fmt

and region_param_pretty : region_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  let depth = fmt_ctx_binder_depth c in
  if lifetime_mutability_is_mutable self.mutability then pp_string out "mut ";
  let x'5 =
    match (self : region_param).name with
    | None ->
        pp_string out "'_";
        region_id_pretty (self : region_param).index c out;
        if depth >= 2 then (
          pp_string out "_";
          Format.pp_print_int out (depth - 1))
    | Some x'4 -> pp_string out x'4
  in
  ()

and pp_region_param (env : fmt_ctx) (fmt : Format.formatter) (x : region_param)
    : unit =
  region_param_pretty x env fmt

and rvalue_pretty : rvalue -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Use (x'0, x'1) ->
      (match x'1 with
      | NoRetag -> pp_string out "noretag "
      | _ -> ());
      operand_pretty x'0 c out
  | RvRef (place, kind, ptr_metadata) ->
      pp_string out
        (match kind with
        | BShared -> "&"
        | BMut -> "&mut "
        | BTwoPhaseMut -> "&two-phase-mut "
        | BShallow -> "&shallow "
        | BUniqueImmutable -> "&uniq ");
      place_pretty place c out;
      if not (operand_ty ptr_metadata = mk_unit_ty) then (
        pp_string out " with_metadata(";
        operand_pretty ptr_metadata c out;
        pp_string out ")")
  | RawPtr (place1, kind1, ptr_metadata1) ->
      pp_string out
        (match kind1 with
        | RMut -> "&raw mut "
        | RShared -> "&raw const ");
      place_pretty place1 c out;
      if not (operand_ty ptr_metadata1 = mk_unit_ty) then (
        pp_string out " with_metadata(";
        operand_pretty ptr_metadata1 c out;
        pp_string out ")")
  | BinaryOp (x'2, x'3, x'4) ->
      operand_pretty x'3 c out;
      pp_string out " ";
      binop_pretty x'2 c out;
      pp_string out " ";
      operand_pretty x'4 c out
  | UnaryOp (x'5, x'6) ->
      unop_pretty x'5 c out;
      pp_string out "(";
      operand_pretty x'6 c out;
      pp_string out ")"
  | NullaryOp x'7 -> nullop_pretty x'7 c out
  | Discriminant x'8 ->
      pp_string out "@discriminant(";
      place_pretty x'8 c out;
      pp_string out ")"
  | Aggregate (x'9, x'10) -> (
      match x'9 with
      | AggregatedAdt (x'54, x'55, x'56) ->
          if type_decl_ref_is_tuple x'54 then (
            pp_string out "(";
            fmt_ctx_list operand_pretty c out ", " x'10;
            if List.length x'10 = 1 then pp_string out ",";
            pp_string out ")")
          else
            let x'65 =
              match x'55 with
              | None -> type_decl_id_pretty (x'54 : type_decl_ref).id c out
              | Some x'64 ->
                  fmt_ctx_enum_variant c out (x'54 : type_decl_ref).id x'64
            in
            pp_string out " { ";
            fmt_ctx_join_with c out
              (List.mapi (fun x'74 x'75 -> (x'74, x'75)) x'10)
              ", "
              (fun x'77 x'78 x'79 ->
                fmt_ctx_field_name x'77 x'78 (x'54 : type_decl_ref).id x'55
                  (option_unwrap_or x'56 (FieldId.of_int (fst x'79)));
                pp_string x'78 ": ";
                operand_pretty (snd x'79) x'77 x'78);
            pp_string out " }"
      | AggregatedArray (x'57, x'58, x'59) ->
          pp_string out "[";
          fmt_ctx_list operand_pretty c out ", " x'10;
          pp_string out "]"
      | AggregatedRawPtr (x'60, x'61) ->
          pp_string out "*";
          pp_string out
            (match x'61 with
            | RMut -> "mut "
            | RShared -> "const");
          pp_string out " (";
          fmt_ctx_list operand_pretty c out ", " x'10;
          pp_string out ")")
  | Repeat (operand, count, elem_is_copy, elem_is_sized) ->
      pp_string out "[";
      operand_pretty operand c out;
      pp_string out "; ";
      constant_expr_pretty count c out;
      pp_string out "]"

and pp_rvalue (env : fmt_ctx) (fmt : Format.formatter) (x : rvalue) : unit =
  rvalue_pretty x env fmt

and integer_value_pretty : integer_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | UnsignedInteger (x'0, x'1) ->
      BigInt.pp_big_int out x'1;
      u_int_ty_pretty x'0 c out
  | SignedInteger (x'2, x'3) ->
      BigInt.pp_big_int out x'3;
      int_ty_pretty x'2 c out

and pp_integer_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : integer_value) : unit =
  integer_value_pretty x env fmt

and place_type_constraint_pretty :
    place_type_constraint -> fmt_ctx -> output -> unit =
 fun self c out ->
  place_pretty self.place c out;
  pp_string out " ";
  pp_string out
    (match (self : place_type_constraint).variance with
    | Covariant -> ":<"
    | Invariant -> ":="
    | Contravariant -> ":>"
    | Bivariant -> failwith "unreachable"
    | VaUnknown -> failwith "unreachable");
  pp_string out " ";
  ty_pretty (self : place_type_constraint).ty c out

and pp_place_type_constraint (env : fmt_ctx) (fmt : Format.formatter)
    (x : place_type_constraint) : unit =
  place_type_constraint_pretty x env fmt

and borrowck_statement_pretty : borrowck_statement -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  match self with
  | FakeRead x'0 ->
      pp_string out "fake_read(";
      place_pretty x'0 c out;
      pp_string out ")"
  | SetType x'1 ->
      pp_string out "set ";
      place_type_constraint_pretty x'1 c out
  | SetOutlives x'2 ->
      pp_string out "set ";
      outlives_pred_pretty x'2 c out

and pp_borrowck_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : borrowck_statement) : unit =
  borrowck_statement_pretty x env fmt

and ullbc_statement_pretty :
    Generated_UllbcAst.statement -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with c out (self : Generated_UllbcAst.statement).comments_before
    "" (fun x'3 x'4 x'5 ->
      fmt_ctx_newline x'3 x'4;
      pp_string x'4 "// ";
      pp_string x'4 x'5);
  fmt_ctx_newline c out;
  let x'27 =
    match (self : Generated_UllbcAst.statement).kind with
    | Assign (x'19, x'20) ->
        place_pretty x'19 c out;
        pp_string out " = ";
        rvalue_pretty x'20 c out
    | SetDiscriminant (x'21, x'22) ->
        pp_string out "@discriminant(";
        place_pretty x'21 c out;
        pp_string out ") = ";
        variant_id_pretty x'22 c out
    | StorageLive x'23 ->
        pp_string out "storage_live(";
        local_id_pretty x'23 c out;
        pp_string out ")"
    | StorageDead x'24 ->
        pp_string out "storage_dead(";
        local_id_pretty x'24 c out;
        pp_string out ")"
    | PlaceMention x'25 ->
        pp_string out "_ = ";
        place_pretty x'25 c out
    | Borrowck x'26 -> borrowck_statement_pretty x'26 c out
    | Assert (assert1, on_failure) ->
        assertion_pretty assert1 c out;
        pp_string out " else ";
        let x'55 =
          match on_failure with
          | AbortPanic ->
              pp_string out "panic(";
              call_pretty assert1.call c out;
              pp_string out ")"
          | _ -> abort_kind_pretty on_failure c out
        in
        ()
    | Nop -> pp_string out "nop"
  in
  pp_string out ";"

and pp_ullbc_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.statement) : unit =
  ullbc_statement_pretty x env fmt

and llbc_statement_pretty :
    Generated_LlbcAst.statement -> fmt_ctx -> output -> unit =
 fun self c out ->
  if llbc_statement_kind_is_nop (self : Generated_LlbcAst.statement).kind then
    fmt_ctx_join_with c out
      (List.mapi
         (fun x'283 x'284 -> (x'283, x'284))
         (self : Generated_LlbcAst.statement).comments_before)
      ""
      (fun x'286 x'287 x'288 ->
        if fst x'288 > 0 then fmt_ctx_newline x'286 x'287;
        pp_string x'287 "// ";
        pp_string x'287 (snd x'288))
  else (
    fmt_ctx_join_with c out (self : Generated_LlbcAst.statement).comments_before
      "" (fun x'1 x'2 x'3 ->
        pp_string x'2 "// ";
        pp_string x'2 x'3;
        fmt_ctx_newline x'1 x'2);
    let x'30 =
      match (self : Generated_LlbcAst.statement).kind with
      | Assign (x'17, x'18) ->
          place_pretty x'17 c out;
          pp_string out " = ";
          rvalue_pretty x'18 c out
      | SetDiscriminant (x'19, x'20) ->
          pp_string out "@discriminant(";
          place_pretty x'19 c out;
          pp_string out ") = ";
          variant_id_pretty x'20 c out
      | StorageLive x'21 ->
          pp_string out "storage_live(";
          local_id_pretty x'21 c out;
          pp_string out ")"
      | StorageDead x'22 ->
          pp_string out "storage_dead(";
          local_id_pretty x'22 c out;
          pp_string out ")"
      | PlaceMention x'23 ->
          pp_string out "_ = ";
          place_pretty x'23 c out
      | Borrowck x'24 -> borrowck_statement_pretty x'24 c out
      | Drop (place, fn_ptr, kind, on_unwind) ->
          pp_string out
            (match kind with
            | Precise -> "drop"
            | Conditional -> "conditional_drop");
          pp_string out "[";
          fn_ptr_pretty fn_ptr c out;
          pp_string out "] ";
          place_pretty place c out;
          unwind_block c out on_unwind
      | DropEmptyBox (place1, on_unwind1) ->
          pp_string out "drop_empty_box ";
          place_pretty place1 c out;
          unwind_block c out on_unwind1
      | Assert (assert1, on_failure, on_unwind2) ->
          assertion_pretty assert1 c out;
          pp_string out " else ";
          let x'76 =
            match on_failure with
            | AbortPanic ->
                pp_string out "panic(";
                call_pretty assert1.call c out;
                pp_string out ")"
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
            pp_string out " {";
            let x'137 = fmt_ctx_increase_indent c in
            (match fallthrough with
            | Some x'138 ->
                fmt_ctx_newline x'137 out;
                pp_string out "fallthrough => {";
                llbc_block_pretty x'138 (fmt_ctx_increase_indent x'137) out;
                fmt_ctx_newline x'137 out;
                pp_string out "}"
            | _ -> ());
            fmt_ctx_join_with x'137 out
              (List.map
                 (fun x'152 -> (BranchId.of_int (fst x'152), snd x'152))
                 (List.mapi (fun x'150 x'151 -> (x'150, x'151)) labels))
              ""
              (fun x'156 x'157 x'158 ->
                fmt_ctx_newline x'156 x'157;
                pp_string x'157 "label ";
                Format.pp_print_int x'157 (BranchId.to_int (fst x'158));
                pp_string x'157 " => {";
                llbc_block_pretty (snd x'158)
                  (fmt_ctx_increase_indent x'156)
                  x'157;
                fmt_ctx_newline x'156 x'157;
                pp_string x'157 "}");
            fmt_ctx_newline c out;
            pp_string out "}")
          else if
            not
              (match labels with
              | [] -> true
              | _ -> false)
          then (
            pp_string out " {";
            let x'96 = fmt_ctx_increase_indent c in
            (match fallthrough with
            | Some x'97 ->
                fmt_ctx_newline x'96 out;
                pp_string out "fallthrough => {";
                llbc_block_pretty x'97 (fmt_ctx_increase_indent x'96) out;
                fmt_ctx_newline x'96 out;
                pp_string out "}"
            | _ -> ());
            fmt_ctx_join_with x'96 out
              (List.map
                 (fun x'111 -> (BranchId.of_int (fst x'111), snd x'111))
                 (List.mapi (fun x'109 x'110 -> (x'109, x'110)) labels))
              ""
              (fun x'115 x'116 x'117 ->
                fmt_ctx_newline x'115 x'116;
                pp_string x'116 "label ";
                Format.pp_print_int x'116 (BranchId.to_int (fst x'117));
                pp_string x'116 " => {";
                llbc_block_pretty (snd x'117)
                  (fmt_ctx_increase_indent x'115)
                  x'116;
                fmt_ctx_newline x'115 x'116;
                pp_string x'116 "}");
            fmt_ctx_newline c out;
            pp_string out "}");
          unwind_block c out on_unwind3
      | Call (call, dest, on_unwind4) ->
          place_pretty dest c out;
          pp_string out " = ";
          call_pretty call c out;
          unwind_block c out on_unwind4
      | Switch (data, branches) -> (
          match data.scrutinee with
          | SwitchValue x'185 -> (
              match switch_data_as_if data with
              | Some x'189 ->
                  pp_string out "if ";
                  operand_pretty x'185 c out;
                  pp_string out " {";
                  llbc_block_pretty
                    (match
                       List.nth_opt branches (BranchId.to_int (fst x'189))
                     with
                    | Some x'199 -> x'199
                    | None -> failwith "unreachable")
                    (fmt_ctx_increase_indent c)
                    out;
                  fmt_ctx_newline c out;
                  pp_string out "} else {";
                  llbc_block_pretty
                    (match
                       List.nth_opt branches (BranchId.to_int (snd x'189))
                     with
                    | Some x'207 -> x'207
                    | None -> failwith "unreachable")
                    (fmt_ctx_increase_indent c)
                    out;
                  fmt_ctx_newline c out;
                  pp_string out "}"
              | _ ->
                  pp_string out "switch ";
                  operand_pretty x'185 c out;
                  pp_string out " {";
                  switch_arms (fmt_ctx_increase_indent c) out data branches
                    (fun x'220 x'221 x'222 ->
                      constant_expr_pretty x'222 x'220 x'221);
                  fmt_ctx_newline c out;
                  pp_string out "}")
          | SwitchDiscriminant x'186 ->
              pp_string out "match ";
              place_pretty x'186 c out;
              pp_string out " {";
              switch_arms (fmt_ctx_increase_indent c) out data branches
                (fun x'236 x'237 x'238 ->
                  constant_expr_format_as_match_pattern x'238 x'236 x'237);
              fmt_ctx_newline c out;
              pp_string out "}")
      | Loop x'25 ->
          pp_string out "loop {";
          llbc_block_pretty x'25 (fmt_ctx_increase_indent c) out;
          fmt_ctx_newline c out;
          pp_string out "}"
      | Break x'26 ->
          pp_string out "break ";
          Format.pp_print_int out x'26
      | Continue x'27 ->
          pp_string out "continue ";
          Format.pp_print_int out x'27
      | Panic (call1, on_unwind5) ->
          pp_string out "panic(";
          call_pretty call1 c out;
          pp_string out ")";
          unwind_block c out on_unwind5
      | UnwindTerminate (x'28, x'29) ->
          abort_kind_pretty (AbortUnwindTerminate x'28) c out
      | UnwindResume -> pp_string out "unwind_continue"
      | Return -> pp_string out "return"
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
  | SwitchValue x'0 -> operand_pretty x'0 c out
  | SwitchDiscriminant x'1 -> place_pretty x'1 c out

and pp_switch_scrutinee (env : fmt_ctx) (fmt : Format.formatter)
    (x : switch_scrutinee) : unit =
  switch_scrutinee_pretty x env fmt

and terminator_pretty : terminator -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with c out (self : terminator).comments_before ""
    (fun x'183 x'184 x'185 ->
      fmt_ctx_newline x'183 x'184;
      pp_string x'184 "// ";
      pp_string x'184 x'185);
  fmt_ctx_newline c out;
  match (self : terminator).kind with
  | Goto target ->
      pp_string out "goto bb";
      ullbc_block_id_pretty target c out
  | Switch (data, branches) -> (
      match switch_data_as_if data with
      | Some x'10 ->
          pp_string out "if ";
          switch_scrutinee_pretty data.scrutinee c out;
          pp_string out " -> bb";
          ullbc_block_id_pretty
            (match List.nth_opt branches (BranchId.to_int (fst x'10)) with
            | Some x'14 -> x'14
            | None -> failwith "unreachable")
            c out;
          pp_string out " else -> bb";
          ullbc_block_id_pretty
            (match List.nth_opt branches (BranchId.to_int (snd x'10)) with
            | Some x'19 -> x'19
            | None -> failwith "unreachable")
            c out
      | _ -> (
          let x'34 =
            match data.scrutinee with
            | SwitchValue x'32 ->
                pp_string out "switch ";
                operand_pretty x'32 c out
            | SwitchDiscriminant x'33 ->
                pp_string out "match ";
                place_pretty x'33 c out
          in
          pp_string out " -> ";
          fmt_ctx_join_with c out data.branches ", " (fun x'48 x'49 x'50 ->
              constant_expr_format_as_match_pattern (fst x'50) x'48 x'49;
              pp_string x'49 ": bb";
              ullbc_block_id_pretty
                (match List.nth_opt branches (BranchId.to_int (snd x'50)) with
                | Some x'59 -> x'59
                | None -> failwith "unreachable")
                x'48 x'49);
          match data.fallback with
          | Some x'62 ->
              if
                not
                  (match data.branches with
                  | [] -> true
                  | _ -> false)
              then pp_string out ", ";
              pp_string out "otherwise: bb";
              ullbc_block_id_pretty
                (match List.nth_opt branches (BranchId.to_int x'62) with
                | Some x'73 -> x'73
                | None -> failwith "unreachable")
                c out
          | _ -> ()))
  | Call (call, dest, target1, on_unwind) ->
      place_pretty dest c out;
      pp_string out " = ";
      call_pretty call c out;
      pp_string out " -> bb";
      ullbc_block_id_pretty target1 c out;
      pp_string out " (unwind: bb";
      ullbc_block_id_pretty on_unwind c out;
      pp_string out ")"
  | Drop (kind, place, fn_ptr, target2, on_unwind1) ->
      pp_string out
        (match kind with
        | Precise -> "drop"
        | Conditional -> "conditional_drop");
      pp_string out "[";
      fn_ptr_pretty fn_ptr c out;
      pp_string out "] ";
      place_pretty place c out;
      pp_string out " -> bb";
      ullbc_block_id_pretty target2 c out;
      pp_string out " (unwind: bb";
      ullbc_block_id_pretty on_unwind1 c out;
      pp_string out ")"
  | DropEmptyBox (place1, target3, on_unwind2) ->
      pp_string out "drop_empty_box ";
      place_pretty place1 c out;
      pp_string out " -> bb";
      ullbc_block_id_pretty target3 c out;
      pp_string out " (unwind: bb";
      ullbc_block_id_pretty on_unwind2 c out;
      pp_string out ")"
  | InlineAsm (asm, fallthrough, labels, on_unwind3) ->
      inline_asm_pretty asm c out;
      pp_string out " -> ";
      (match fallthrough with
      | Some x'121 ->
          pp_string out "fallthrough: bb";
          ullbc_block_id_pretty x'121 c out;
          pp_string out ", "
      | _ -> ());
      fmt_ctx_join_with c out
        (List.map
           (fun x'134 -> (BranchId.of_int (fst x'134), snd x'134))
           (List.mapi (fun x'132 x'133 -> (x'132, x'133)) labels))
        ""
        (fun x'137 x'138 x'139 ->
          pp_string x'138 "label ";
          Format.pp_print_int x'138 (BranchId.to_int (fst x'139));
          pp_string x'138 ": bb";
          ullbc_block_id_pretty (snd x'139) x'137 x'138;
          pp_string x'138 ", ");
      pp_string out "unwind: bb";
      ullbc_block_id_pretty on_unwind3 c out
  | TAssert (assert1, target4, on_unwind4) ->
      pp_string out "assert ";
      assertion_pretty assert1 c out;
      pp_string out " -> bb";
      ullbc_block_id_pretty target4 c out;
      pp_string out " (unwind: bb";
      ullbc_block_id_pretty on_unwind4 c out;
      pp_string out ")"
  | Panic (call1, on_unwind5) ->
      pp_string out "panic(";
      call_pretty call1 c out;
      pp_string out ") -> (unwind: bb";
      ullbc_block_id_pretty on_unwind5 c out;
      pp_string out ")"
  | UnwindTerminate (x'4, x'5) ->
      abort_kind_pretty (AbortUnwindTerminate x'4) c out
  | UnwindResume -> pp_string out "unwind_continue"
  | Return -> pp_string out "return"
  | UndefinedBehavior -> abort_kind_pretty AbortUndefinedBehavior c out

and pp_terminator (env : fmt_ctx) (fmt : Format.formatter) (x : terminator) :
    unit =
  terminator_pretty x env fmt

and trait_param_pretty : trait_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  let depth = fmt_ctx_binder_depth c in
  trait_clause_id_format_as_required self.clause_id c out;
  if depth > 1 then (
    pp_string out "_";
    Format.pp_print_int out (depth - 1));
  pp_string out ": ";
  region_binder_trait_decl_ref_format_as_pred self.trait c out

and pp_trait_param (env : fmt_ctx) (fmt : Format.formatter) (x : trait_param) :
    unit =
  trait_param_pretty x env fmt

and trait_decl_pretty : trait_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  let c1 = fmt_ctx_set_generics c (self : trait_decl).generics in
  item_meta_item_intro (self : trait_decl).item_meta c1 out
    (fun x'1 x'2 ->
      let x'5 =
        match self.impl_restriction with
        | Unrestricted -> ()
        | Restricted x'4 ->
            pp_string x'2 "impl(in ";
            name_pretty x'4 x'1 x'2;
            pp_string x'2 ") "
      in
      if (self : trait_decl).is_unsafe then pp_string x'2 "unsafe ";
      if self.is_auto then pp_string x'2 "auto ";
      pp_string x'2 "trait")
    (IdTraitDecl (self : trait_decl).def_id);
  generic_params_pretty_bracketed (self : trait_decl).generics c1 out;
  generic_params_pretty_where (self : trait_decl).generics c1 out;
  if
    if
      match (self : trait_decl).implied_clauses with
      | [] -> true
      | _ -> false
    then
      if AssocConstId.Map.is_empty (self : trait_decl).consts then
        if AssocTypeId.Map.is_empty (self : trait_decl).types then
          not (TraitMethodId.Map.is_empty (self : trait_decl).methods)
        else true
      else true
    else true
  then (
    fmt_ctx_newline c1 out;
    pp_string out "{";
    let c2 = fmt_ctx_increase_indent c1 in
    fmt_ctx_join_with c2 out (self : trait_decl).implied_clauses ""
      (fun x'41 x'42 x'43 ->
        fmt_ctx_newline x'41 x'42;
        pp_string x'42 "proof ";
        trait_clause_id_format_as_implied x'43.clause_id x'41 x'42;
        pp_string x'42 ": ";
        region_binder_trait_decl_ref_format_as_pred x'43.trait x'41 x'42);
    fmt_ctx_join_with c2 out
      (AssocConstId.Map.values (self : trait_decl).consts) ""
      (fun x'57 x'58 x'59 ->
        fmt_ctx_newline x'57 x'58;
        pp_string x'58 "const ";
        trait_item_name_pretty (x'59 : trait_assoc_const).name x'57 x'58;
        pp_string x'58 " : ";
        ty_pretty (x'59 : trait_assoc_const).ty x'57 x'58);
    fmt_ctx_join_with c2 out (AssocTypeId.Map.values (self : trait_decl).types)
      "" (fun x'67 x'68 x'69 ->
        let c3 = fmt_ctx_push_params x'67 x'69.binder_params in
        let implied_clauses =
          ((x'69 : _ binder).binder_value : trait_assoc_ty).implied_clauses
        in
        let has_clauses = generic_params_has_predicates x'69.binder_params in
        fmt_ctx_newline c3 x'68;
        pp_string x'68 "type ";
        trait_item_name_pretty (binder_trait_assoc_ty_name x'69) c3 x'68;
        if generic_params_has_explicits x'69.binder_params then (
          pp_string x'68 "<";
          generic_params_pretty_params x'69.binder_params c3 x'68;
          pp_string x'68 ">");
        (match ((x'69 : _ binder).binder_value : trait_assoc_ty).default with
        | Some x'83 ->
            pp_string x'68 " = ";
            ty_pretty (x'83 : trait_assoc_ty_impl).value c3 x'68
        | _ -> ());
        if has_clauses then (
          fmt_ctx_newline c3 x'68;
          pp_string x'68 "where";
          let x'135 = fmt_ctx_increase_indent c3 in
          generic_params_pretty_clauses x'69.binder_params x'135 x'68 true true;
          fmt_ctx_join_with x'135 x'68
            (List.mapi (fun x'143 x'144 -> (x'143, x'144)) implied_clauses)
            ""
            (fun x'147 x'148 x'149 ->
              let clause1 = snd x'149 in
              if has_clauses then pp_string x'148 ","
              else if fst x'149 > 0 then pp_string x'148 ",";
              fmt_ctx_newline x'147 x'148;
              pp_string x'148 "proof ";
              trait_clause_id_format_as_implied clause1.clause_id x'147 x'148;
              pp_string x'148 ": ";
              region_binder_trait_decl_ref_format_as_pred clause1.trait x'147
                x'148);
          pp_string x'68 ";")
        else if
          not
            (match implied_clauses with
            | [] -> true
            | _ -> false)
        then (
          fmt_ctx_newline c3 x'68;
          pp_string x'68 "where";
          let x'95 = fmt_ctx_increase_indent c3 in
          generic_params_pretty_clauses x'69.binder_params x'95 x'68 true true;
          fmt_ctx_join_with x'95 x'68
            (List.mapi (fun x'103 x'104 -> (x'103, x'104)) implied_clauses)
            ""
            (fun x'107 x'108 x'109 ->
              let clause = snd x'109 in
              if has_clauses then pp_string x'108 ","
              else if fst x'109 > 0 then pp_string x'108 ",";
              fmt_ctx_newline x'107 x'108;
              pp_string x'108 "proof ";
              trait_clause_id_format_as_implied clause.clause_id x'107 x'108;
              pp_string x'108 ": ";
              region_binder_trait_decl_ref_format_as_pred clause.trait x'107
                x'108);
          pp_string x'68 ";"));
    fmt_ctx_join_with c2 out
      (TraitMethodId.Map.values (self : trait_decl).methods) ""
      (fun x'173 x'174 x'175 ->
        fmt_ctx_join_with x'173 x'174
          (((x'175 : _ binder).binder_value : trait_method).item_meta
            : item_meta)
            .attr_info
            .attributes "" (fun x'177 x'178 x'179 ->
            if not (attribute_is_doc_comment x'179) then (
              fmt_ctx_newline x'177 x'178;
              attribute_pretty x'179 x'177 x'178));
        fmt_ctx_newline x'173 x'174;
        pp_string x'174 "fn ";
        trait_item_name_pretty (binder_trait_method_name x'175) x'173 x'174;
        binder_pretty_with x'175 x'173 x'174 (fun x'184 x'185 x'186 ->
            match (x'186 : trait_method).default with
            | None -> pp_string x'185 ";"
            | Some x'188 ->
                pp_string x'185 " = ";
                fun_decl_ref_pretty x'188 x'184 x'185));
    let x'200 =
      match (self : trait_decl).vtable with
      | None ->
          fmt_ctx_newline c2 out;
          pp_string out "non-dyn-compatible"
      | Some x'199 ->
          fmt_ctx_newline c2 out;
          pp_string out "vtable: ";
          type_decl_ref_pretty x'199 c2 out
    in
    fmt_ctx_newline c1 out;
    pp_string out "}")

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
  pp_string out "// Full name: ";
  name_full_name ((self : trait_impl).item_meta : item_meta).name c out;
  fmt_ctx_newline c out;
  unsafe_to_comments c out (IdTraitImpl (self : trait_impl).def_id);
  let c1 = fmt_ctx_set_generics c (self : trait_impl).generics in
  if (self : trait_impl).is_unsafe then pp_string out "unsafe ";
  pp_string out "impl";
  generic_params_pretty_bracketed (self : trait_impl).generics c1 out;
  (match trait_impl_short_name c1 (self : trait_impl).def_id with
  | Some x'22 ->
      pp_string out " \"";
      name_pretty x'22 c1 out;
      pp_string out "\""
  | _ -> ());
  pp_string out " ";
  if self.is_negative then pp_string out "!";
  trait_decl_ref_format_as_impl self.impl_trait c1 out;
  generic_params_pretty_where (self : trait_impl).generics c1 out;
  if generic_params_has_predicates (self : trait_impl).generics then
    fmt_ctx_newline c1 out
  else pp_string out " ";
  pp_string out "{";
  let c2 = fmt_ctx_increase_indent c1 in
  (match self.specializes with
  | Some x'48 ->
      fmt_ctx_newline c2 out;
      pp_string out "specializes ";
      trait_impl_ref_pretty x'48 c2 out
  | _ -> ());
  if
    if
      match (self : trait_impl).implied_trait_refs with
      | [] -> true
      | _ -> false
    then
      if AssocConstId.Map.is_empty (self : trait_impl).consts then
        if AssocTypeId.Map.is_empty (self : trait_impl).types then
          not (TraitMethodId.Map.is_empty (self : trait_impl).methods)
        else true
      else true
    else true
  then (
    fmt_ctx_join_with c2 out
      (List.map
         (fun x'58 -> (TraitClauseId.of_int (fst x'58), snd x'58))
         (List.mapi
            (fun x'56 x'57 -> (x'56, x'57))
            (self : trait_impl).implied_trait_refs))
      ""
      (fun x'61 x'62 x'63 ->
        fmt_ctx_newline x'61 x'62;
        poly_trait_ref_trait_proof (snd x'63) (fst x'63) x'61 x'62);
    fmt_ctx_join_with c2 out
      (AssocConstId.Map.bindings (self : trait_impl).consts) ""
      (fun x'68 x'69 x'70 ->
        fmt_ctx_newline x'68 x'69;
        pp_string x'69 "const ";
        fmt_ctx_assoc_const_name x'68 x'69 trait_id (fst x'70);
        pp_string x'69 " = ";
        global_decl_ref_pretty (snd x'70) x'68 x'69);
    fmt_ctx_join_with c2 out
      (AssocTypeId.Map.bindings (self : trait_impl).types) ""
      (fun x'81 x'82 x'83 ->
        let assoc_ty = snd x'83 in
        let c3 = fmt_ctx_push_params x'81 assoc_ty.binder_params in
        let implied_trait_refs =
          ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl)
            .implied_trait_refs
        in
        let has_clauses =
          generic_params_has_predicates assoc_ty.binder_params
        in
        fmt_ctx_newline c3 x'82;
        pp_string x'82 "type ";
        fmt_ctx_assoc_type_name c3 x'82 trait_id (fst x'83);
        if generic_params_has_explicits assoc_ty.binder_params then (
          pp_string x'82 "<";
          generic_params_pretty_params assoc_ty.binder_params c3 x'82;
          pp_string x'82 ">");
        pp_string x'82 " = ";
        ty_pretty
          ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl).value c3
          x'82;
        if has_clauses then (
          fmt_ctx_newline c3 x'82;
          pp_string x'82 "where";
          let x'147 = fmt_ctx_increase_indent c3 in
          generic_params_pretty_clauses assoc_ty.binder_params x'147 x'82 true
            true;
          fmt_ctx_join_with x'147 x'82
            (List.mapi
               (fun x'161 x'162 -> (x'161, x'162))
               (List.map
                  (fun x'158 -> (TraitClauseId.of_int (fst x'158), snd x'158))
                  (List.mapi
                     (fun x'156 x'157 -> (x'156, x'157))
                     implied_trait_refs)))
            ""
            (fun x'165 x'166 x'167 ->
              if has_clauses then pp_string x'166 ","
              else if fst x'167 > 0 then pp_string x'166 ",";
              fmt_ctx_newline x'165 x'166;
              poly_trait_ref_trait_proof
                (snd (snd x'167))
                (fst (snd x'167))
                x'165 x'166);
          pp_string x'82 ";")
        else if
          not
            (match implied_trait_refs with
            | [] -> true
            | _ -> false)
        then (
          fmt_ctx_newline c3 x'82;
          pp_string x'82 "where";
          let x'110 = fmt_ctx_increase_indent c3 in
          generic_params_pretty_clauses assoc_ty.binder_params x'110 x'82 true
            true;
          fmt_ctx_join_with x'110 x'82
            (List.mapi
               (fun x'124 x'125 -> (x'124, x'125))
               (List.map
                  (fun x'121 -> (TraitClauseId.of_int (fst x'121), snd x'121))
                  (List.mapi
                     (fun x'119 x'120 -> (x'119, x'120))
                     implied_trait_refs)))
            ""
            (fun x'128 x'129 x'130 ->
              if has_clauses then pp_string x'129 ","
              else if fst x'130 > 0 then pp_string x'129 ",";
              fmt_ctx_newline x'128 x'129;
              poly_trait_ref_trait_proof
                (snd (snd x'130))
                (fst (snd x'130))
                x'128 x'129);
          pp_string x'82 ";"));
    fmt_ctx_join_with c2 out
      (TraitMethodId.Map.bindings (self : trait_impl).methods) ""
      (fun x'182 x'183 x'184 ->
        fmt_ctx_newline x'182 x'183;
        pp_string x'183 "fn ";
        fmt_ctx_method_name x'182 x'183 trait_id (fst x'184);
        binder_pretty_with (snd x'184) x'182 x'183 (fun x'192 x'193 x'194 ->
            pp_string x'193 " = ";
            fun_decl_ref_pretty x'194 x'192 x'193)));
  let x'204 =
    match (self : trait_impl).vtable with
    | NotDynCompatible ->
        fmt_ctx_newline c2 out;
        pp_string out "non-dyn-compatible"
    | Lazy ->
        fmt_ctx_newline c2 out;
        pp_string out "vtable: lazy"
    | VTableInstance x'202 ->
        fmt_ctx_newline c2 out;
        pp_string out "vtable: ";
        global_decl_ref_pretty x'202 c2 out
    | UnknownVTable x'203 ->
        fmt_ctx_newline c2 out;
        pp_string out "vtable: unknown // ";
        pp_string out x'203
  in
  fmt_ctx_newline c1 out;
  pp_string out "}"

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
 fun self c out -> pp_string out self

and pp_trait_item_name (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_item_name) : unit =
  trait_item_name_pretty x env fmt

and trait_ref_pretty : trait_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : trait_ref_contents).kind with
  | TraitImpl x'3 -> trait_impl_ref_pretty x'3 c out
  | OverridableImpl x'4 ->
      pp_string out "{overridable ";
      trait_impl_ref_pretty x'4 c out;
      pp_string out "}"
  | Clause (x'5, x'6) ->
      de_bruijn_var_trait_clause_id_pretty x'5 c out;
      region_args_pretty x'6 c out
  | ParentClause (x'7, x'8, x'9) ->
      trait_ref_pretty x'7 c out;
      pp_string out "::";
      trait_clause_id_format_as_implied x'8 c out;
      region_args_pretty x'9 c out
  | ItemClause (trait_ref, type_id, generics, clause_id, clause_args) ->
      trait_ref_pretty trait_ref c out;
      pp_string out "::";
      fmt_ctx_assoc_type_name c out (trait_ref_trait_id trait_ref) type_id;
      generic_args_pretty generics c out;
      pp_string out "::";
      trait_clause_id_format_as_implied clause_id c out;
      region_args_pretty clause_args c out
  | Self -> pp_string out "Self"
  | BuiltinOrAuto (builtin_data, parent_trait_refs, types, vtable) ->
      pp_string out "{built_in impl ";
      trait_decl_ref_format_as_impl self.trait_decl_ref c out;
      if not (AssocTypeId.Map.is_empty types) then (
        pp_string out " where ";
        fmt_ctx_join_with c out (AssocTypeId.Map.bindings types) ", "
          (fun x'52 x'53 x'54 ->
            fmt_ctx_assoc_type_name x'52 x'53
              (self.trait_decl_ref : trait_decl_ref).id (fst x'54);
            pp_string x'53 "  = ";
            ty_pretty (snd x'54 : trait_assoc_ty_impl).value x'52 x'53));
      pp_string out "}"
  | UnknownTrait x'10 ->
      pp_string out "UNKNOWN(";
      pp_string out x'10;
      pp_string out ")"

and pp_trait_ref (env : fmt_ctx) (fmt : Format.formatter) (x : trait_ref) : unit
    =
  trait_ref_pretty x env fmt

and trait_type_constraint_pretty :
    trait_type_constraint -> fmt_ctx -> output -> unit =
 fun self c out ->
  trait_ref_pretty self.trait_ref c out;
  pp_string out "::";
  fmt_ctx_assoc_type_name c out (trait_ref_trait_id self.trait_ref) self.type_id;
  pp_string out " = ";
  ty_pretty (self : trait_type_constraint).ty c out

and pp_trait_type_constraint (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint) : unit =
  trait_type_constraint_pretty x env fmt

and ty_pretty : ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | TScalar x'1 -> scalar_type_pretty x'1 c out
  | TArray (x'2, x'3, x'4) ->
      pp_string out "[";
      ty_pretty x'2 c out;
      pp_string out "; ";
      constant_expr_pretty x'3 c out;
      pp_string out "]"
  | TSlice (x'5, x'6) ->
      pp_string out "[";
      ty_pretty x'5 c out;
      pp_string out "]"
  | TAdt x'7 ->
      let x'39 =
       fun () ->
        if type_decl_ref_is_str x'7 then pp_string out "str"
        else type_decl_ref_pretty x'7 c out
      in
      if type_decl_ref_is_tuple x'7 then
        match fmt_ctx_get_crate c with
        | Some x'41 ->
            let fields = ty_as_tuple_fields self x'41 in
            pp_string out "(";
            fmt_ctx_list ty_pretty c out ", " fields;
            if List.length fields = 1 then pp_string out ",";
            pp_string out ")"
        | _ -> x'39 ()
      else x'39 ()
  | TRef (x'8, x'9, x'10) ->
      pp_string out "&";
      region_pretty x'8 c out;
      pp_string out " ";
      (match x'10 with
      | RMut -> pp_string out "mut "
      | _ -> ());
      ty_pretty x'9 c out
  | TRawPtr (x'11, x'12) ->
      pp_string out "*";
      pp_string out
        (match x'12 with
        | RMut -> "mut"
        | RShared -> "const");
      pp_string out " ";
      ty_pretty x'11 c out
  | TFnDef x'13 -> region_binder_pretty_as_for fn_ptr_pretty x'13 c out
  | TFnPtr x'14 -> region_binder_fun_sig_pretty x'14 c out
  | TDynTrait x'15 ->
      pp_string out "(dyn ";
      dyn_predicate_pretty x'15 c out;
      pp_string out ")"
  | TPattern (x'16, x'17) ->
      ty_pretty x'16 c out;
      pp_string out " is ";
      type_pattern_pretty x'17 c out
  | TNever -> pp_string out "!"
  | TVar x'18 -> de_bruijn_var_type_var_id_pretty x'18 c out
  | TTraitType (x'19, x'20, x'21) ->
      trait_ref_pretty x'19 c out;
      pp_string out "::";
      fmt_ctx_assoc_type_name c out (trait_ref_trait_id x'19) x'20;
      generic_args_pretty x'21 c out
  | TPtrMetadata x'22 ->
      pp_string out "PtrMetadata<";
      ty_pretty x'22 c out;
      pp_string out ">"
  | TError x'23 ->
      pp_string out "type_error(\"";
      pp_string out x'23;
      pp_string out "\")"

and pp_ty (env : fmt_ctx) (fmt : Format.formatter) (x : ty) : unit =
  ty_pretty x env fmt

and type_pattern_pretty : type_pattern -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Range (x'0, x'1) ->
      constant_expr_pretty x'0 c out;
      pp_string out "..=";
      constant_expr_pretty x'1 c out
  | OrPattern x'2 ->
      pp_string out "(";
      fmt_ctx_list type_pattern_pretty c out " | " x'2;
      pp_string out ")"
  | NotNull -> pp_string out "!null"

and pp_type_pattern (env : fmt_ctx) (fmt : Format.formatter) (x : type_pattern)
    : unit =
  type_pattern_pretty x env fmt

and type_decl_pretty : type_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  let keyword =
    match (self : type_decl).kind with
    | Struct x'0 -> "struct"
    | Enum x'1 -> "enum"
    | Union x'2 -> "union"
    | Opaque -> "opaque type"
    | Alias x'3 -> "type"
    | TDeclError x'4 -> "opaque type"
  in
  item_meta_item_intro (self : type_decl).item_meta c out
    (fun x'6 x'7 -> pp_string x'7 keyword)
    (IdType (self : type_decl).def_id);
  let c1 =
    let x'12 = (self : type_decl).def_id in
    fmt_ctx_set_generics c (self : type_decl).generics
  in
  let nl_or_space =
   fun x'14 x'15 ->
    if generic_params_has_predicates (self : type_decl).generics then
      fmt_ctx_newline x'14 x'15
    else pp_string x'15 " "
  in
  generic_params_pretty_bracketed (self : type_decl).generics c1 out;
  generic_params_pretty_where (self : type_decl).generics c1 out;
  let x'127 =
    match (self : type_decl).kind with
    | Struct x'122 ->
        nl_or_space c1 out;
        pp_string out "{";
        if
          not
            (match x'122 with
            | [] -> true
            | _ -> false)
        then (
          fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x'122 ""
            (fun x'138 x'139 x'140 ->
              fmt_ctx_newline x'138 x'139;
              field_pretty x'140 x'138 x'139;
              pp_string x'139 ",");
          fmt_ctx_newline c1 out);
        pp_string out "}"
    | Enum x'123 ->
        nl_or_space c1 out;
        pp_string out "{";
        fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x'123 ""
          (fun x'154 x'155 x'156 ->
            fmt_ctx_newline x'154 x'155;
            variant_pretty x'156 x'154 x'155;
            pp_string x'155 ",");
        fmt_ctx_newline c1 out;
        pp_string out "}"
    | Union x'124 ->
        nl_or_space c1 out;
        pp_string out "{";
        fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x'124 ""
          (fun x'170 x'171 x'172 ->
            fmt_ctx_newline x'170 x'171;
            field_pretty x'172 x'170 x'171;
            pp_string x'171 ",");
        fmt_ctx_newline c1 out;
        pp_string out "}"
    | Opaque -> ()
    | Alias x'125 ->
        pp_string out " = ";
        ty_pretty x'125 c1 out
    | TDeclError x'126 ->
        pp_string out " = ERROR(";
        pp_string out x'126;
        pp_string out ")"
  in
  ()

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
 fun self c out -> pp_string out (self : type_param).name

and pp_type_param (env : fmt_ctx) (fmt : Format.formatter) (x : type_param) :
    unit =
  type_param_pretty x env fmt

and unop_pretty : unop -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Not -> pp_string out "~"
  | Neg x'0 ->
      overflow_mode_pretty x'0 c out;
      pp_string out ".-"
  | Cast x'1 -> cast_kind_pretty x'1 c out
  | VTableLookup (x'2, x'3) ->
      pp_string out "vtable_lookup<";
      let x'15 =
        match vtable_field_name c x'2 x'3 with
        | None -> v_table_field_pretty x'3 c out
        | Some x'14 -> pp_string out x'14
      in
      pp_string out ">"

and pp_unop (env : fmt_ctx) (fmt : Format.formatter) (x : unop) : unit =
  unop_pretty x env fmt

and v_table_field_pretty : v_table_field -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | VTableSize -> pp_string out "size"
  | VTableAlign -> pp_string out "align"
  | VTableDrop -> pp_string out "drop"
  | VTableMethod (x'0, x'1) ->
      pp_string out "method_";
      trait_method_id_pretty x'0 c out
  | VTableSuperTrait x'2 ->
      pp_string out "super_trait_";
      trait_clause_id_pretty x'2 c out
  | VTableRoot -> pp_string out "root"

and pp_v_table_field (env : fmt_ctx) (fmt : Format.formatter)
    (x : v_table_field) : unit =
  v_table_field_pretty x env fmt

and variant_pretty : variant -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out self.variant_name;
  if
    not
      (match self.fields with
      | [] -> true
      | _ -> false)
  then (
    pp_string out " { ";
    fmt_ctx_list field_pretty c out ", " self.fields;
    pp_string out " }")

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
  | AssocIdType x'0 -> fmt_ctx_assoc_type_name self out trait_id x'0
  | AssocIdMethod x'1 -> fmt_ctx_method_name self out trait_id x'1
  | AssocIdConst x'2 -> fmt_ctx_assoc_const_name self out trait_id x'2

and bound_var :
    'a0 'a1.
    ('a0 -> fmt_ctx -> output -> unit) ->
    fmt_ctx ->
    output ->
    'a0 de_bruijn_var ->
    string ->
    (generic_params -> 'a0 -> 'a1 option) ->
    ('a1 -> string option) ->
    unit =
 fun x'0 c out var prefix find name ->
  let raw =
   fun x'2 x'3 ->
    match var with
    | Bound (x'4, x'5) ->
        pp_string x'3 prefix;
        pp_string x'3 "Bound(";
        Format.pp_print_int x'3 (de_bruijn_id_index x'4);
        pp_string x'3 ", ";
        x'0 x'5 x'2 x'3;
        pp_string x'3 ")"
    | Free x'6 ->
        pp_string x'3 prefix;
        pp_string x'3 "Free(";
        x'0 x'6 x'2 x'3;
        pp_string x'3 ")"
  in
  if fmt_ctx_binder_depth c = 0 then raw c out
  else
    match fmt_ctx_bound_param c var find with
    | None ->
        pp_string out "missing(";
        raw c out;
        pp_string out ")"
    | Some x'33 -> (
        let depth =
          match x'33 with
          | x0, x1, x2 -> x2
        in
        match
          name
            (match x'33 with
            | x0, x1, x2 -> x0)
        with
        | None ->
            pp_string out prefix;
            x'0
              (match x'33 with
              | x0, x1, x2 -> x1)
              c out;
            if depth > 0 then (
              pp_string out "_";
              Format.pp_print_int out depth)
        | Some x'45 -> pp_string out x'45)

and trait_ref_trait_id : trait_ref -> trait_decl_id =
 fun self -> (self.trait_decl_ref : trait_decl_ref).id

and fmt_ctx_method_name :
    fmt_ctx -> output -> trait_decl_id -> trait_method_id -> unit =
 fun self out trait_id method_id ->
  let x'2 =
   fun () ->
    pp_string out "@TraitMethod";
    trait_method_id_pretty method_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x'1 -> (
      let x'7 = fun () -> x'2 () in
      match TraitDeclId.Map.find_opt trait_id x'1.assoc_item_names with
      | Some x'6 -> (
          match
            List.nth_opt (x'6 : assoc_item_names).methods
              (TraitMethodId.to_int method_id)
          with
          | Some x'12 -> trait_item_name_pretty x'12 self out
          | _ -> x'7 ())
      | _ -> x'7 ())
  | _ -> x'2 ()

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
              (fun x'3 ->
                let x'5 = fun () -> false in
                match x'3 with
                | PeImpl x'4 -> (
                    let x'6 = fun () -> x'5 () in
                    match x'4 with
                    | ImplElemTrait (impl_id, impl_trait, is_negative) ->
                        if
                          match trait_impl_short_name c impl_id with
                          | Some _ -> true
                          | _ -> false
                        then true
                        else x'6 ()
                    | _ -> x'6 ())
                | _ -> x'5 ())
              (self : item_meta).name)
       else false)
  then (
    pp_string out "// Full name: ";
    name_full_name (self : item_meta).name c out;
    fmt_ctx_newline c out);
  unsafe_to_comments c out id;
  fmt_ctx_join_with c out (self : item_meta).attr_info.attributes ""
    (fun x'20 x'21 x'22 ->
      if not (attribute_is_doc_comment x'22) then (
        attribute_pretty x'22 x'20 x'21;
        fmt_ctx_newline x'20 x'21));
  (match self.lang_item with
  | Some x'24 ->
      pp_string out "#[lang_item(";
      pp_string out
        (match x'24 with
        | RustcLangItemSized -> "Sized"
        | RustcLangItemMetaSized -> "MetaSized"
        | RustcLangItemPointeeSized -> "PointeeSized"
        | RustcLangItemUnsize -> "Unsize"
        | RustcLangItemAlignOf -> "AlignOf"
        | RustcLangItemSizeOf -> "SizeOf"
        | RustcLangItemOffsetOf -> "OffsetOf"
        | RustcLangItemRawEq -> "RawEq"
        | RustcLangItemCompareBytes -> "CompareBytes"
        | RustcLangItemStructuralPeq -> "StructuralPeq"
        | RustcLangItemDebug -> "Debug"
        | RustcLangItemCopy -> "Copy"
        | RustcLangItemClone -> "Clone"
        | RustcLangItemCloneFn -> "CloneFn"
        | RustcLangItemCloneFromFn -> "CloneFromFn"
        | RustcLangItemUseCloned -> "UseCloned"
        | RustcLangItemTrivialClone -> "TrivialClone"
        | RustcLangItemSync -> "Sync"
        | RustcLangItemSend -> "Send"
        | RustcLangItemDiscriminantKind -> "DiscriminantKind"
        | RustcLangItemDiscriminant -> "Discriminant"
        | RustcLangItemPointeeTrait -> "PointeeTrait"
        | RustcLangItemMetadata -> "Metadata"
        | RustcLangItemDynMetadata -> "DynMetadata"
        | RustcLangItemNonNull -> "NonNull"
        | RustcLangItemFreeze -> "Freeze"
        | RustcLangItemUnsafeUnpin -> "UnsafeUnpin"
        | RustcLangItemFnPtrTrait -> "FnPtrTrait"
        | RustcLangItemFnAddrTrait -> "FnAddrTrait"
        | RustcLangItemFnAddrAsPtr -> "FnAddrAsPtr"
        | RustcLangItemFnAddrAddrFn -> "FnAddrAddrFn"
        | RustcLangItemFnPtrFromPtr -> "FnPtrFromPtr"
        | RustcLangItemCode -> "Code"
        | RustcLangItemDrop -> "Drop"
        | RustcLangItemForget -> "Forget"
        | RustcLangItemDestruct -> "Destruct"
        | RustcLangItemAsyncDrop -> "AsyncDrop"
        | RustcLangItemAsyncDropInPlace -> "AsyncDropInPlace"
        | RustcLangItemCoerceUnsized -> "CoerceUnsized"
        | RustcLangItemDispatchFromDyn -> "DispatchFromDyn"
        | RustcLangItemTryAsDyn -> "TryAsDyn"
        | RustcLangItemTransmuteOpts -> "TransmuteOpts"
        | RustcLangItemTransmuteTrait -> "TransmuteTrait"
        | RustcLangItemAdd -> "Add"
        | RustcLangItemSub -> "Sub"
        | RustcLangItemMul -> "Mul"
        | RustcLangItemDiv -> "Div"
        | RustcLangItemRem -> "Rem"
        | RustcLangItemNeg -> "Neg"
        | RustcLangItemNot -> "Not"
        | RustcLangItemBitXor -> "BitXor"
        | RustcLangItemBitAnd -> "BitAnd"
        | RustcLangItemBitOr -> "BitOr"
        | RustcLangItemShl -> "Shl"
        | RustcLangItemShr -> "Shr"
        | RustcLangItemAddAssign -> "AddAssign"
        | RustcLangItemSubAssign -> "SubAssign"
        | RustcLangItemMulAssign -> "MulAssign"
        | RustcLangItemDivAssign -> "DivAssign"
        | RustcLangItemRemAssign -> "RemAssign"
        | RustcLangItemBitXorAssign -> "BitXorAssign"
        | RustcLangItemBitAndAssign -> "BitAndAssign"
        | RustcLangItemBitOrAssign -> "BitOrAssign"
        | RustcLangItemShlAssign -> "ShlAssign"
        | RustcLangItemShrAssign -> "ShrAssign"
        | RustcLangItemIndex -> "Index"
        | RustcLangItemIndexMut -> "IndexMut"
        | RustcLangItemUnsafeCell -> "UnsafeCell"
        | RustcLangItemCovariantUnsafeCell -> "CovariantUnsafeCell"
        | RustcLangItemUnsafePinned -> "UnsafePinned"
        | RustcLangItemVaArgSafe -> "VaArgSafe"
        | RustcLangItemVaList -> "VaList"
        | RustcLangItemComplex -> "Complex"
        | RustcLangItemPpcF128 -> "PpcF128"
        | RustcLangItemX87F80 -> "X87F80"
        | RustcLangItemX87F80Raw -> "X87F80Raw"
        | RustcLangItemDeref -> "Deref"
        | RustcLangItemDerefMut -> "DerefMut"
        | RustcLangItemDerefPure -> "DerefPure"
        | RustcLangItemDerefTarget -> "DerefTarget"
        | RustcLangItemReceiver -> "Receiver"
        | RustcLangItemReceiverTarget -> "ReceiverTarget"
        | RustcLangItemLegacyReceiver -> "LegacyReceiver"
        | RustcLangItemFn -> "Fn"
        | RustcLangItemFnMut -> "FnMut"
        | RustcLangItemFnOnce -> "FnOnce"
        | RustcLangItemFnStatic -> "FnStatic"
        | RustcLangItemAsyncFn -> "AsyncFn"
        | RustcLangItemAsyncFnMut -> "AsyncFnMut"
        | RustcLangItemAsyncFnOnce -> "AsyncFnOnce"
        | RustcLangItemAsyncFnOnceOutput -> "AsyncFnOnceOutput"
        | RustcLangItemCallOnceFuture -> "CallOnceFuture"
        | RustcLangItemCallRefFuture -> "CallRefFuture"
        | RustcLangItemAsyncFnKindHelper -> "AsyncFnKindHelper"
        | RustcLangItemAsyncFnKindUpvars -> "AsyncFnKindUpvars"
        | RustcLangItemFnOnceOutput -> "FnOnceOutput"
        | RustcLangItemIterator -> "Iterator"
        | RustcLangItemFusedIterator -> "FusedIterator"
        | RustcLangItemFuture -> "Future"
        | RustcLangItemFutureOutput -> "FutureOutput"
        | RustcLangItemAsyncIterator -> "AsyncIterator"
        | RustcLangItemCoroutineState -> "CoroutineState"
        | RustcLangItemCoroutine -> "Coroutine"
        | RustcLangItemCoroutineReturn -> "CoroutineReturn"
        | RustcLangItemCoroutineYield -> "CoroutineYield"
        | RustcLangItemCoroutineResume -> "CoroutineResume"
        | RustcLangItemUnpin -> "Unpin"
        | RustcLangItemPin -> "Pin"
        | RustcLangItemMove -> "Move"
        | RustcLangItemOrderingEnum -> "OrderingEnum"
        | RustcLangItemPartialEq -> "PartialEq"
        | RustcLangItemEq -> "Eq"
        | RustcLangItemPartialOrd -> "PartialOrd"
        | RustcLangItemCVoid -> "CVoid"
        | RustcLangItemF16B -> "F16B"
        | RustcLangItemTypeKind -> "TypeKind"
        | RustcLangItemTypeGeneric -> "TypeGeneric"
        | RustcLangItemTypeId -> "TypeId"
        | RustcLangItemPanic -> "Panic"
        | RustcLangItemPanicNounwind -> "PanicNounwind"
        | RustcLangItemPanicFmt -> "PanicFmt"
        | RustcLangItemPanicDisplay -> "PanicDisplay"
        | RustcLangItemConstPanicFmt -> "ConstPanicFmt"
        | RustcLangItemPanicBoundsCheck -> "PanicBoundsCheck"
        | RustcLangItemPanicMisalignedPointerDereference ->
            "PanicMisalignedPointerDereference"
        | RustcLangItemPanicInfo -> "PanicInfo"
        | RustcLangItemPanicLocation -> "PanicLocation"
        | RustcLangItemPanicImpl -> "PanicImpl"
        | RustcLangItemPanicCannotUnwind -> "PanicCannotUnwind"
        | RustcLangItemPanicInCleanup -> "PanicInCleanup"
        | RustcLangItemPanicAddOverflow -> "PanicAddOverflow"
        | RustcLangItemPanicSubOverflow -> "PanicSubOverflow"
        | RustcLangItemPanicMulOverflow -> "PanicMulOverflow"
        | RustcLangItemPanicDivOverflow -> "PanicDivOverflow"
        | RustcLangItemPanicRemOverflow -> "PanicRemOverflow"
        | RustcLangItemPanicNegOverflow -> "PanicNegOverflow"
        | RustcLangItemPanicShrOverflow -> "PanicShrOverflow"
        | RustcLangItemPanicShlOverflow -> "PanicShlOverflow"
        | RustcLangItemPanicDivZero -> "PanicDivZero"
        | RustcLangItemPanicRemZero -> "PanicRemZero"
        | RustcLangItemPanicCoroutineResumed -> "PanicCoroutineResumed"
        | RustcLangItemPanicAsyncFnResumed -> "PanicAsyncFnResumed"
        | RustcLangItemPanicAsyncGenFnResumed -> "PanicAsyncGenFnResumed"
        | RustcLangItemPanicGenFnNone -> "PanicGenFnNone"
        | RustcLangItemPanicCoroutineResumedPanic ->
            "PanicCoroutineResumedPanic"
        | RustcLangItemPanicAsyncFnResumedPanic -> "PanicAsyncFnResumedPanic"
        | RustcLangItemPanicAsyncGenFnResumedPanic ->
            "PanicAsyncGenFnResumedPanic"
        | RustcLangItemPanicGenFnNonePanic -> "PanicGenFnNonePanic"
        | RustcLangItemPanicNullPointerDereference ->
            "PanicNullPointerDereference"
        | RustcLangItemPanicNullReferenceConstructed ->
            "PanicNullReferenceConstructed"
        | RustcLangItemPanicInvalidEnumConstruction ->
            "PanicInvalidEnumConstruction"
        | RustcLangItemPanicCoroutineResumedDrop -> "PanicCoroutineResumedDrop"
        | RustcLangItemPanicAsyncFnResumedDrop -> "PanicAsyncFnResumedDrop"
        | RustcLangItemPanicAsyncGenFnResumedDrop ->
            "PanicAsyncGenFnResumedDrop"
        | RustcLangItemPanicGenFnNoneDrop -> "PanicGenFnNoneDrop"
        | RustcLangItemBeginPanic -> "BeginPanic"
        | RustcLangItemFormatArgument -> "FormatArgument"
        | RustcLangItemFormatArguments -> "FormatArguments"
        | RustcLangItemDropGlue -> "DropGlue"
        | RustcLangItemAllocLayout -> "AllocLayout"
        | RustcLangItemStart -> "Start"
        | RustcLangItemEhPersonality -> "EhPersonality"
        | RustcLangItemCompilerMove -> "CompilerMove"
        | RustcLangItemCompilerCopy -> "CompilerCopy"
        | RustcLangItemOwnedBox -> "OwnedBox"
        | RustcLangItemGlobalAlloc -> "GlobalAlloc"
        | RustcLangItemPhantomData -> "PhantomData"
        | RustcLangItemManuallyDrop -> "ManuallyDrop"
        | RustcLangItemMaybeDangling -> "MaybeDangling"
        | RustcLangItemBikeshedGuaranteedNoDrop -> "BikeshedGuaranteedNoDrop"
        | RustcLangItemMaybeUninit -> "MaybeUninit"
        | RustcLangItemTermination -> "Termination"
        | RustcLangItemTry -> "Try"
        | RustcLangItemTuple -> "Tuple"
        | RustcLangItemSliceLen -> "SliceLen"
        | RustcLangItemTryTraitFromResidual -> "TryTraitFromResidual"
        | RustcLangItemTryTraitFromOutput -> "TryTraitFromOutput"
        | RustcLangItemTryTraitBranch -> "TryTraitBranch"
        | RustcLangItemTryTraitFromYeet -> "TryTraitFromYeet"
        | RustcLangItemResidualIntoTryType -> "ResidualIntoTryType"
        | RustcLangItemCoercePointeeValidated -> "CoercePointeeValidated"
        | RustcLangItemConstParamTy -> "ConstParamTy"
        | RustcLangItemPoll -> "Poll"
        | RustcLangItemPollReady -> "PollReady"
        | RustcLangItemPollPending -> "PollPending"
        | RustcLangItemAsyncGenReady -> "AsyncGenReady"
        | RustcLangItemAsyncGenPending -> "AsyncGenPending"
        | RustcLangItemAsyncGenFinished -> "AsyncGenFinished"
        | RustcLangItemResumeTy -> "ResumeTy"
        | RustcLangItemGetContext -> "GetContext"
        | RustcLangItemContext -> "Context"
        | RustcLangItemFuturePoll -> "FuturePoll"
        | RustcLangItemAsyncIteratorPollNext -> "AsyncIteratorPollNext"
        | RustcLangItemIntoAsyncIterIntoIter -> "IntoAsyncIterIntoIter"
        | RustcLangItemOption -> "Option"
        | RustcLangItemOptionSome -> "OptionSome"
        | RustcLangItemOptionNone -> "OptionNone"
        | RustcLangItemResultOk -> "ResultOk"
        | RustcLangItemResultErr -> "ResultErr"
        | RustcLangItemControlFlowContinue -> "ControlFlowContinue"
        | RustcLangItemControlFlowBreak -> "ControlFlowBreak"
        | RustcLangItemIntoFutureIntoFuture -> "IntoFutureIntoFuture"
        | RustcLangItemIntoIterIntoIter -> "IntoIterIntoIter"
        | RustcLangItemIteratorNext -> "IteratorNext"
        | RustcLangItemPinNewUnchecked -> "PinNewUnchecked"
        | RustcLangItemRangeFrom -> "RangeFrom"
        | RustcLangItemRangeFull -> "RangeFull"
        | RustcLangItemRangeInclusiveStruct -> "RangeInclusiveStruct"
        | RustcLangItemRangeInclusiveNew -> "RangeInclusiveNew"
        | RustcLangItemRange -> "Range"
        | RustcLangItemRangeToInclusive -> "RangeToInclusive"
        | RustcLangItemRangeTo -> "RangeTo"
        | RustcLangItemRangeMax -> "RangeMax"
        | RustcLangItemRangeMin -> "RangeMin"
        | RustcLangItemRangeSub -> "RangeSub"
        | RustcLangItemRangeFromCopy -> "RangeFromCopy"
        | RustcLangItemRangeCopy -> "RangeCopy"
        | RustcLangItemRangeInclusiveCopy -> "RangeInclusiveCopy"
        | RustcLangItemRangeToInclusiveCopy -> "RangeToInclusiveCopy"
        | RustcLangItemString -> "String"
        | RustcLangItemCStr -> "CStr"
        | RustcLangItemContractBuildCheckEnsures -> "ContractBuildCheckEnsures"
        | RustcLangItemContractCheckRequires -> "ContractCheckRequires"
        | RustcLangItemDefaultTrait4 -> "DefaultTrait4"
        | RustcLangItemDefaultTrait3 -> "DefaultTrait3"
        | RustcLangItemDefaultTrait2 -> "DefaultTrait2"
        | RustcLangItemDefaultTrait1 -> "DefaultTrait1"
        | RustcLangItemContractCheckEnsures -> "ContractCheckEnsures"
        | RustcLangItemReborrow -> "Reborrow"
        | RustcLangItemCoerceShared -> "CoerceShared"
        | RustcLangItemFieldRepresentingType -> "FieldRepresentingType"
        | RustcLangItemField -> "Field"
        | RustcLangItemFieldBase -> "FieldBase"
        | RustcLangItemFieldType -> "FieldType"
        | RustcLangItemFieldOffset -> "FieldOffset"
        | RustcLangItemFrom -> "From"
        | RustcLangItemFromFn -> "FromFn"
        | RustcLangItemFnPtr -> "FnPtr"
        | RustcLangItemDynTrait -> "DynTrait");
      pp_string out ")]";
      fmt_ctx_newline c out
  | _ -> ());
  (match self.diagnostic_item with
  | Some x'38 ->
      pp_string out "#[diagnostic_item(\"";
      pp_string out x'38;
      pp_string out "\")]";
      fmt_ctx_newline c out
  | _ -> ());
  if (self : item_meta).attr_info.public then pp_string out "pub ";
  if self.is_extern then pp_string out "extern ";
  keyword c out;
  pp_string out " ";
  name_pretty (option_unwrap_or short_name (self : item_meta).name) c out

and generic_params_pretty_bracketed :
    generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  if generic_params_has_explicits self then (
    pp_string out "<";
    generic_params_pretty_params self c out;
    pp_string out ">")

and generic_params_pretty_where : generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  if generic_params_has_predicates self then (
    fmt_ctx_newline c out;
    pp_string out "where";
    generic_params_pretty_clauses self (fmt_ctx_increase_indent c) out true true;
    pp_string out ",")

and rustc_extern_abi_is_rust : rustc_extern_abi -> bool =
 fun self ->
  match self with
  | RustcExternAbiRust -> true
  | _ -> false

and region_binder_pretty_params :
    'a0. 'a0 region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_list region_param_pretty c out ", " self.binder_regions;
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
    then pp_string out " ";
    pp_string out "where ";
    fmt_ctx_join_with c out (self : _ region_binder).outlives ", "
      (fun x'11 x'12 x'13 ->
        region_binder_pretty_as_for outlives_pred_pretty x'13 x'11 x'12))

and region_binder_pretty_as_for :
    'a0.
    ('a0 -> fmt_ctx -> output -> unit) ->
    'a0 region_binder ->
    fmt_ctx ->
    output ->
    unit =
 fun x'0 self c out ->
  region_binder_pretty_as_for_with self c out (fun x'2 x'3 x'4 ->
      x'0 x'4 x'2 x'3)

and generic_args_has_explicits : generic_args -> bool =
 fun self ->
  let x'3 = fun () -> true in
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
    else x'3 ()
  else x'3 ()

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
  fmt_ctx_list region_pretty c out ", " (self : generic_args).regions;
  if has_regions then if has_types then pp_string out ", ";
  fmt_ctx_list ty_pretty c out ", " (self : generic_args).types;
  if has_regions then (
    if
      not
        (match (self : generic_args).const_generics with
        | [] -> true
        | _ -> false)
    then pp_string out ", ")
  else if has_types then
    if
      not
        (match (self : generic_args).const_generics with
        | [] -> true
        | _ -> false)
    then pp_string out ", ";
  fmt_ctx_list constant_expr_pretty c out ", "
    (self : generic_args).const_generics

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
    (fun x'1 x'2 x'3 ->
      fmt_ctx_newline x'1 x'2;
      pp_string x'2 "let ";
      if x'3.is_mutable then pp_string x'2 "mut ";
      local_id_pretty (x'3 : local).index x'1 x'2;
      pp_string x'2 ": ";
      ty_pretty x'3.local_ty x'1 x'2;
      pp_string x'2 "; // ";
      if LocalId.to_int (x'3 : local).index = 0 then pp_string x'2 "return"
      else if
        locals_is_return_or_arg (self : _ gexpr_body).locals (x'3 : local).index
      then (
        pp_string x'2 "arg #";
        Format.pp_print_int x'2 (LocalId.to_int (x'3 : local).index))
      else if
        match (x'3 : local).name with
        | Some _ -> true
        | _ -> false
      then pp_string x'2 "local"
      else pp_string x'2 "anonymous local";
      (match x'3.drop_flag_for with
      | Some x'34 ->
          pp_string x'2 "; drop flag for ";
          place_pretty x'34 x'1 x'2
      | _ -> ());
      fmt_ctx_join_with (fmt_ctx_increase_indent x'1)
        x'2 x'3.borrowck_constraints "" (fun x'39 x'40 x'41 ->
          fmt_ctx_newline x'39 x'40;
          pp_string x'40 "where ";
          place_type_constraint_pretty x'41 x'39 x'40;
          pp_string x'40 ";"));
  pretty_body c1 out (self : _ gexpr_body).body

and generic_params_has_predicates : generic_params -> bool =
 fun self ->
  let x'3 = fun () -> true in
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
    else x'3 ()
  else x'3 ()

and builtin_path_elem_is_rust_name : builtin_path_elem -> bool =
 fun self ->
  match self with
  | PeTuple x'0 -> true
  | PeStr -> true
  | PeDropGlue -> true
  | _ -> false

and trait_impl_short_name : fmt_ctx -> trait_impl_id -> name option =
 fun c impl_id ->
  match fmt_ctx_short_name c (IdTraitImpl impl_id) with
  | Some x'1 ->
      bool_then_some
        (List.exists
           (fun x'8 ->
             match x'8 with
             | PeIdent (x'9, x'10) -> true
             | _ -> false)
           (List.filteri (fun x'5 x'6 -> x'5 < 1) x'1))
        x'1
  | _ -> None

and builtin_path_elem_ident : builtin_path_elem -> string =
 fun self ->
  match self with
  | PeTuple x'0 -> (
      match x'0 with
      | 0 -> "unit"
      | _ -> "tuple")
  | PeStr -> "str"
  | PeClosure -> "closure"
  | PeCoroutine x'1 -> (
      match x'1 with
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
  | PeStart -> "start"

and place_ty : place -> ty = fun self -> (self : place).ty

and field_projection :
    'a0.
    ('a0 -> fmt_ctx -> output -> unit) ->
    fmt_ctx ->
    output ->
    'a0 ->
    ty ->
    variant_id option ->
    field_id ->
    unit =
 fun x'0 c out sub sub_ty variant_id field_id ->
  match ty_as_adt sub_ty with
  | None ->
      x'0 sub c out;
      pp_string out ".";
      field_id_pretty field_id c out
  | Some x'2 ->
      let x'7 =
        match variant_id with
        | None ->
            x'0 sub c out;
            pp_string out "."
        | Some x'6 ->
            pp_string out "(";
            x'0 sub c out;
            pp_string out " as variant ";
            fmt_ctx_enum_variant c out (x'2 : type_decl_ref).id x'6;
            pp_string out ")."
      in
      fmt_ctx_field_name c out (x'2 : type_decl_ref).id variant_id field_id

and ty_as_adt : ty -> type_decl_ref option = fun self -> ty_kind_as_adt self

and fmt_ctx_enum_variant :
    fmt_ctx -> output -> type_decl_id -> variant_id -> unit =
 fun self out type_id variant_id ->
  type_decl_id_pretty type_id self out;
  pp_string out "::";
  fmt_ctx_enum_variant_name self out type_id variant_id

and option_unwrap : 'a0. 'a0 option -> 'a0 =
 fun self ->
  match self with
  | None -> failwith "unreachable"
  | Some x'0 -> x'0

and type_decl_ref_is_tuple : type_decl_ref -> bool =
 fun self ->
  let x'1 = fun () -> false in
  match self.builtin with
  | Some x'0 -> (
      match x'0 with
      | TTuple -> true
      | _ -> x'1 ())
  | _ -> x'1 ()

and fmt_ctx_assoc_const_name :
    fmt_ctx -> output -> trait_decl_id -> assoc_const_id -> unit =
 fun self out trait_id const_id ->
  let x'2 =
   fun () ->
    pp_string out "@AssocConst";
    assoc_const_id_pretty const_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x'1 -> (
      let x'7 = fun () -> x'2 () in
      match TraitDeclId.Map.find_opt trait_id x'1.assoc_item_names with
      | Some x'6 -> (
          match
            List.nth_opt (x'6 : assoc_item_names).consts
              (AssocConstId.to_int const_id)
          with
          | Some x'12 -> trait_item_name_pretty x'12 self out
          | _ -> x'7 ())
      | _ -> x'7 ())
  | _ -> x'2 ()

and fmt_ctx_enum_variant_name :
    fmt_ctx -> output -> type_decl_id -> variant_id -> unit =
 fun self out type_id variant_id ->
  let x'2 =
   fun () ->
    pp_string out "@Variant";
    variant_id_pretty variant_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x'1 -> (
      match
        Option.bind
          (TypeDeclId.Map.find_opt type_id x'1.type_decls)
          Result.to_option
      with
      | Some x'6 -> (
          match (x'6 : type_decl).kind with
          | Struct x'8 -> pp_string out "_"
          | Enum x'9 ->
              pp_string out
                (match List.nth_opt x'9 (VariantId.to_int variant_id) with
                | Some x'17 -> x'17
                | None -> failwith "unreachable")
                  .variant_name
          | Union x'10 -> pp_string out "_"
          | _ ->
              pp_string out "@Variant";
              variant_id_pretty variant_id self out)
      | _ -> x'2 ())
  | _ -> x'2 ()

and fmt_ctx_field_name :
    fmt_ctx -> output -> type_decl_id -> variant_id option -> field_id -> unit =
 fun self out type_id opt_variant_id field_id ->
  let x'2 = fun () -> field_id_pretty field_id self out in
  match fmt_ctx_get_crate self with
  | Some x'1 -> (
      match
        Option.bind
          (TypeDeclId.Map.find_opt type_id x'1.type_decls)
          Result.to_option
      with
      | Some x'6 -> (
          match (x'6 : type_decl).kind with
          | Struct x'8 ->
              pp_string out
                (match List.nth_opt x'8 (FieldId.to_int field_id) with
                | Some x'14 -> x'14
                | None -> failwith "unreachable")
                  .field_name
          | Enum x'9 -> (
              match opt_variant_id with
              | Some x'22 ->
                  pp_string out
                    (match
                       List.nth_opt
                         (match List.nth_opt x'9 (VariantId.to_int x'22) with
                         | Some x'26 -> x'26
                         | None -> failwith "unreachable")
                           .fields (FieldId.to_int field_id)
                     with
                    | Some x'31 -> x'31
                    | None -> failwith "unreachable")
                      .field_name
              | _ -> field_id_pretty field_id self out)
          | Union x'10 ->
              pp_string out
                (match List.nth_opt x'10 (FieldId.to_int field_id) with
                | Some x'39 -> x'39
                | None -> failwith "unreachable")
                  .field_name
          | _ -> field_id_pretty field_id self out)
      | _ -> x'2 ())
  | _ -> x'2 ()

and lifetime_mutability_is_mutable : lifetime_mutability -> bool =
 fun self ->
  match self with
  | LtMutable -> true
  | _ -> false

and operand_ty : operand -> ty =
 fun self ->
  match self with
  | Copy (x'0, x'1) -> place_ty x'0
  | Read x'2 -> place_ty x'2
  | Move x'3 -> place_ty x'3
  | Constant x'4 -> (x'4 : constant_expr_contents).ty

and ullbc_statement_kind_is_storage_live :
    Generated_UllbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageLive x'0 -> true
  | _ -> false

and ullbc_statement_kind_is_storage_dead :
    Generated_UllbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageDead x'0 -> true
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
      (fun x'3 -> llbc_statement_is_printed x'3 c)
      (on_unwind : Generated_LlbcAst.block).statements
  in
  if
    not
      (match statements with
      | [] -> true
      | _ -> false)
  then (
    fmt_ctx_newline c out;
    pp_string out "↳⚡ ";
    fmt_ctx_join_with
      (fmt_ctx_increase_indent c)
      out
      (List.mapi (fun x'14 x'15 -> (x'14, x'15)) statements)
      ""
      (fun x'17 x'18 x'19 ->
        if fst x'19 > 0 then fmt_ctx_newline x'17 x'18;
        llbc_statement_pretty (snd x'19) x'17 x'18))

and switch_data_as_if : switch_data -> (branch_id * branch_id) option =
 fun self ->
  match self.scrutinee with
  | SwitchValue x'1 ->
      let x'8 = fun x'7 -> x'7 in
      if
        match operand_ty x'1 with
        | TScalar x'4 -> (
            match x'4 with
            | TBool -> true
            | _ -> false)
        | _ -> false
      then
        let branch_for =
         fun x'10 ->
          option_or
            (List.find_map
               (fun x'14 ->
                 let x'18 = fun () -> None in
                 match (fst x'14 : constant_expr_contents).kind with
                 | CBool x'17 ->
                     if x'17 = x'10 then Some (snd x'14) else x'18 ()
                 | _ -> x'18 ())
               self.branches)
            self.fallback
        in
        let x'21 = (branch_for true, branch_for false) in
        let x'23 = fun () -> x'8 None in
        match fst x'21 with
        | Some x'22 -> (
            match snd x'21 with
            | Some x'24 -> Some (x'22, x'24)
            | _ -> x'23 ())
        | _ -> x'23 ()
      else x'8 None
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
    (List.map
       (fun x'6 -> (BranchId.of_int (fst x'6), snd x'6))
       (List.mapi (fun x'4 x'5 -> (x'4, x'5)) branches))
    ""
    (fun x'9 x'10 x'11 ->
      let branch_id = fst x'11 in
      let cases =
        List.filter (fun x'15 -> snd x'15 = branch_id) data.branches
      in
      fmt_ctx_newline x'9 x'10;
      fmt_ctx_join_with x'9 x'10 cases " | " (fun x'24 x'25 x'26 ->
          pretty_case x'24 x'25 (fst x'26));
      if data.fallback = Some branch_id then (
        if
          not
            (match cases with
            | [] -> true
            | _ -> false)
        then pp_string x'10 " | ";
        pp_string x'10 "_")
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
        then pp_string x'10 " | ";
        pp_string x'10 "_");
      pp_string x'10 " => {";
      llbc_block_pretty (snd x'11) (fmt_ctx_increase_indent x'9) x'10;
      fmt_ctx_newline x'9 x'10;
      pp_string x'10 "},")

and trait_clause_id_format_as_required :
    trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out "TraitClause";
  trait_clause_id_pretty self c out

and region_binder_trait_decl_ref_format_as_pred :
    trait_decl_ref region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  region_binder_pretty_as_for_with self c out (fun x'1 x'2 x'3 ->
      pp_string x'2 "(";
      trait_decl_ref_format_as_pred x'3 x'1 x'2;
      pp_string x'2 ")")

and name_full_name : name -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with (fmt_ctx_no_generics c) out self "::" (fun x'2 x'3 x'4 ->
      let x'6 =
        match x'4 with
        | PeImpl x'5 -> impl_elem_pretty x'5 x'2 x'3
        | _ -> path_elem_pretty x'4 x'2 x'3
      in
      ())

and unsafe_to_comments : fmt_ctx -> output -> item_id -> unit =
 fun c out id -> ()

and trait_decl_ref_format_as_impl : trait_decl_ref -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  let x'0 = trait_decl_ref_split_self self in
  let pred = snd x'0 in
  match fst x'0 with
  | None -> trait_decl_ref_pretty pred c out
  | Some x'1 ->
      trait_decl_ref_pretty pred c out;
      pp_string out " for ";
      ty_pretty x'1 c out

and trait_clause_id_format_as_implied :
    trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  pp_string out "ImpliedClause";
  trait_clause_id_pretty self c out

and fmt_ctx_assoc_type_name :
    fmt_ctx -> output -> trait_decl_id -> assoc_type_id -> unit =
 fun self out trait_id type_id ->
  let x'2 =
   fun () ->
    pp_string out "@AssocType";
    assoc_type_id_pretty type_id self out
  in
  match fmt_ctx_get_crate self with
  | Some x'1 -> (
      let x'7 = fun () -> x'2 () in
      match TraitDeclId.Map.find_opt trait_id x'1.assoc_item_names with
      | Some x'6 -> (
          match
            List.nth_opt (x'6 : assoc_item_names).types
              (AssocTypeId.to_int type_id)
          with
          | Some x'12 -> trait_item_name_pretty x'12 self out
          | _ -> x'7 ())
      | _ -> x'7 ())
  | _ -> x'2 ()

and type_decl_ref_is_str : type_decl_ref -> bool =
 fun self ->
  let x'1 = fun () -> false in
  match self.builtin with
  | Some x'0 -> (
      match x'0 with
      | TStr -> true
      | _ -> x'1 ())
  | _ -> x'1 ()

and vtable_field_name :
    fmt_ctx -> type_decl_ref -> v_table_field -> string option =
 fun c vtable field ->
  match fmt_ctx_get_crate c with
  | Some x'1 -> (
      let x'7 = fun x'6 -> x'6 in
      match
        Option.bind
          (TypeDeclId.Map.find_opt (vtable : type_decl_ref).id x'1.type_decls)
          Result.to_option
      with
      | Some x'5 -> (
          let x'11 = fun x'10 -> x'7 x'10 in
          match (x'5 : type_decl).kind with
          | Struct x'9 -> (
              let x'14 = fun x'13 -> x'11 x'13 in
              match (x'5 : type_decl).src with
              | VTableType (dyn_predicate, field_map, supertrait_map) -> (
                  match
                    List.find_opt
                      (fun x'24 -> snd x'24 = field)
                      (List.map
                         (fun x'21 -> (FieldId.of_int (fst x'21), snd x'21))
                         (List.mapi (fun x'19 x'20 -> (x'19, x'20)) field_map))
                  with
                  | Some x'30 ->
                      option_map
                        (List.nth_opt x'9 (FieldId.to_int (fst x'30)))
                        (fun x'35 -> x'35.field_name)
                  | _ -> x'14 None)
              | _ -> x'14 None)
          | _ -> x'11 None)
      | _ -> x'7 None)
  | _ -> None

and fmt_ctx_short_name : fmt_ctx -> item_id -> name option =
 fun self id ->
  match fmt_ctx_get_crate self with
  | Some x'1 -> Meta.AnyDeclIdHashMap.find_opt id x'1.short_names
  | _ -> None

and option_unwrap_or : 'a0. 'a0 option -> 'a0 -> 'a0 =
 fun self default ->
  match self with
  | None -> default
  | Some x'0 -> x'0

and generic_params_has_explicits : generic_params -> bool =
 fun self ->
  let x'3 = fun () -> true in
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
    else x'3 ()
  else x'3 ()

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
  fmt_ctx_list region_param_pretty c out ", " (self : generic_params).regions;
  if has_regions then if has_types then pp_string out ", ";
  fmt_ctx_list type_param_pretty c out ", " (self : generic_params).types;
  if has_regions then (
    if
      not
        (match (self : generic_params).const_generics with
        | [] -> true
        | _ -> false)
    then pp_string out ", ")
  else if has_types then
    if
      not
        (match (self : generic_params).const_generics with
        | [] -> true
        | _ -> false)
    then pp_string out ", ";
  fmt_ctx_list const_generic_param_pretty c out ", "
    (self : generic_params).const_generics

and generic_params_pretty_clauses :
    generic_params -> fmt_ctx -> output -> bool -> bool -> unit =
 fun self c out first multiline ->
  let sep = if multiline then "," else ", " in
  let n_trait_clauses = List.length self.trait_clauses in
  fmt_ctx_join_with c out
    (List.mapi (fun x'5 x'6 -> (x'5, x'6)) self.trait_clauses)
    ""
    (fun x'8 x'9 x'10 ->
      if first then (if fst x'10 > 0 then pp_string x'9 sep)
      else pp_string x'9 sep;
      if multiline then fmt_ctx_newline x'8 x'9;
      trait_param_pretty (snd x'10) x'8 x'9);
  fmt_ctx_join_with c out
    (List.mapi (fun x'19 x'20 -> (x'19, x'20)) (self : generic_params).outlives)
    ""
    (fun x'22 x'23 x'24 ->
      let i = fst x'24 in
      if first then (if n_trait_clauses + i > 0 then pp_string x'23 sep)
      else pp_string x'23 sep;
      if multiline then fmt_ctx_newline x'22 x'23;
      pp_string x'23 "Outlives";
      Format.pp_print_int x'23 i;
      pp_string x'23 ": (";
      region_binder_pretty_as_for outlives_pred_pretty (snd x'24) x'22 x'23;
      pp_string x'23 ")");
  fmt_ctx_join_with c out
    (List.mapi (fun x'49 x'50 -> (x'49, x'50)) self.trait_type_constraints)
    ""
    (fun x'52 x'53 x'54 ->
      let i1 = fst x'54 in
      if first then (
        if
          n_trait_clauses + List.length (self : generic_params).outlives + i1
          > 0
        then pp_string x'53 sep)
      else pp_string x'53 sep;
      if multiline then fmt_ctx_newline x'52 x'53;
      pp_string x'53 "TypeConstraint";
      Format.pp_print_int x'53 i1;
      pp_string x'53 ": ";
      region_binder_pretty_as_for trait_type_constraint_pretty (snd x'54) x'52
        x'53)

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
  | TAdt x'0 -> Some x'0
  | _ -> None

and item_ref_is_unsafe_to_declare : item_ref -> translated_crate -> bool =
 fun self krate ->
  match self with
  | ItemType x'0 -> item_meta_is_unsafe_to_declare (item_ref_item_meta self)
  | ItemFun x'1 -> fun_decl_is_unsafe_to_declare x'1 krate
  | ItemGlobal x'2 -> global_decl_is_unsafe_to_declare x'2 krate
  | ItemTraitDecl x'3 ->
      item_meta_is_unsafe_to_declare (item_ref_item_meta self)
  | ItemTraitImpl x'4 -> trait_impl_is_unsafe_to_declare x'4 krate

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
  | Some x'0 -> Some (f x'0)

and type_source_as_builtin : type_source -> builtin_adt option =
 fun self ->
  match self with
  | BuiltinType x'0 -> Some x'0
  | _ -> None

and option_ref_copied : 'a0. 'a0 option -> 'a0 option = fun self -> self

and llbc_statement_is_printed : Generated_LlbcAst.statement -> fmt_ctx -> bool =
 fun self c ->
  if false then false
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
    pp_string out "for<";
    region_binder_pretty_params self c out;
    pp_string out "> ")

and variant_layout_pretty_variant :
    variant_layout -> fmt_ctx -> output -> variant_id -> unit =
 fun self c out variant_id ->
  pp_string out "{";
  let c1 = fmt_ctx_increase_indent c in
  fmt_ctx_join_with c1 out
    (List.map
       (fun x'9 -> (FieldId.of_int (fst x'9), snd x'9))
       (List.mapi (fun x'7 x'8 -> (x'7, x'8)) self.field_offsets))
    ""
    (fun x'12 x'13 x'14 ->
      fmt_ctx_newline x'12 x'13;
      pp_string x'13 "offset of ";
      fmt_ctx_current_field_name x'12 x'13 variant_id (fst x'14);
      pp_string x'13 ": ";
      offset_expr_pretty (snd x'14) x'12 x'13;
      pp_string x'13 ",");
  fmt_ctx_newline c1 out;
  pp_string out "inhabited: ";
  inhabited_predicate_pretty self.inhabited c1 out;
  pp_string out ",";
  fmt_ctx_newline c1 out;
  pp_string out "tagger: [";
  fmt_ctx_join_with c1 out self.tagger ", " (fun x'37 x'38 x'39 ->
      Format.pp_print_int x'38 (fst x'39);
      pp_string x'38 " := ";
      integer_value_pretty (snd x'39) x'37 x'38);
  pp_string out "],";
  fmt_ctx_newline c out;
  pp_string out "}"

and constant_expr_format_as_match_pattern :
    constant_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : constant_expr_contents).kind with
  | CDiscriminant (x'2, x'3) ->
      fmt_ctx_enum_variant c out (x'2 : type_decl_ref).id x'3
  | _ -> constant_expr_pretty self c out

and option_or : 'a0. 'a0 option -> 'a0 option -> 'a0 option =
 fun self optb ->
  match self with
  | None -> optb
  | Some x'0 -> self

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
  region_binder_pretty_as_for_with self c out (fun x'1 x'2 x'3 ->
      pp_string x'2 "proof ";
      trait_clause_id_format_as_implied id x'1 x'2;
      pp_string x'2 ": (";
      trait_decl_ref_format_as_pred x'3.trait_decl_ref x'1 x'2;
      pp_string x'2 ") = ";
      trait_ref_pretty x'3 x'1 x'2)

and item_ref_item_meta : item_ref -> item_meta =
 fun self ->
  match self with
  | ItemType x'0 -> (x'0 : type_decl).item_meta
  | ItemFun x'1 -> (x'1 : fun_decl).item_meta
  | ItemGlobal x'2 -> (x'2 : global_decl).item_meta
  | ItemTraitDecl x'3 -> (x'3 : trait_decl).item_meta
  | ItemTraitImpl x'4 -> (x'4 : trait_impl).item_meta

and item_meta_is_unsafe_to_declare : item_meta -> bool =
 fun self ->
  if self.is_extern then true
  else
    List.exists
      (fun x'3 -> attribute_is_unsafe_to_apply x'3)
      (self : item_meta).attr_info.attributes

and fun_decl_is_unsafe_to_declare : fun_decl -> translated_crate -> bool =
 fun self _krate ->
  if
    match (self : fun_decl).src with
    | GlobalInitializerFun x'0 -> true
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
  | StorageLive x'0 -> true
  | _ -> false

and llbc_statement_kind_is_storage_dead :
    Generated_LlbcAst.statement_kind -> bool =
 fun self ->
  match self with
  | StorageDead x'0 -> true
  | _ -> false

and attribute_is_doc_comment : attribute -> bool =
 fun self ->
  match self with
  | AttrDocComment x'0 -> true
  | _ -> false

and locals_is_return_or_arg : locals -> local_id -> bool =
 fun self lid -> LocalId.to_int lid <= self.arg_count

and trait_decl_ref_format_as_pred : trait_decl_ref -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  let x'0 = trait_decl_ref_split_self self in
  let pred = snd x'0 in
  match fst x'0 with
  | None -> trait_decl_ref_pretty pred c out
  | Some x'1 ->
      ty_pretty x'1 c out;
      pp_string out ": ";
      trait_decl_ref_pretty pred c out

and generic_params_pretty_single_line :
    generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  if not (generic_params_is_empty self) then (
    pp_string out "<";
    generic_params_pretty_params self c out;
    generic_params_pretty_clauses self c out
      (not (generic_params_has_explicits self))
      false;
    pp_string out ">")

and type_decl_ref_new :
    type_decl_id -> generic_args -> builtin_adt option -> type_decl_ref =
 fun id generics builtin -> ({ id; generics; builtin } : type_decl_ref)

and trait_ref_dyn_clause_id : trait_ref -> trait_clause_id =
 fun self ->
  let x'5 = fun () -> failwith "unreachable" in
  match (trait_ref_strip_parent_clauses self : trait_ref_contents).kind with
  | Clause (x'3, x'4) -> (
      match x'3 with
      | Bound (x'6, x'7) -> x'7
      | _ -> x'5 ())
  | _ -> x'5 ()

and trait_ref_dyn_clause_path : trait_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  match (self : trait_ref_contents).kind with
  | ParentClause (x'3, x'4, x'5) ->
      trait_clause_id_format_as_implied x'4 c out;
      pp_string out "::";
      trait_ref_dyn_clause_path x'3 c out
  | _ -> ()

and generic_params_is_empty : generic_params -> bool =
 fun self -> generic_params_len self = 0

and trait_ref_strip_parent_clauses : trait_ref -> trait_ref =
 fun self ->
  match (self : trait_ref_contents).kind with
  | ParentClause (x'3, x'4, x'5) -> trait_ref_strip_parent_clauses x'3
  | _ -> self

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
  let x'1 = fun () -> false in
  match self with
  | AttrBuiltin x'0 -> (
      let x'4 = fun () -> x'1 () in
      match x'0 with
      | RustcAttributeKindExportName (name, span) -> true
      | RustcAttributeKindLinkSection name1 -> true
      | RustcAttributeKindNaked x'2 -> true
      | RustcAttributeKindNoMangle x'3 -> true
      | RustcAttributeKindTargetFeature (features, attr_span, was_forced) ->
          if was_forced then true else x'4 ()
      | _ -> x'4 ())
  | _ -> x'1 ()
