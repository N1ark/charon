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
open TypesUtils
open GAstUtils
include PrintUtils

let rec translated_crate_pretty : translated_crate -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  let x = self.entry_point in
  let () =
    match x with
    | Some x1 ->
        str_pretty "// Entry point: " c out;
        fun_decl_ref_pretty x1 c out;
        str_pretty "\n\n" c out;
        ()
    | _ -> ()
  in
  let x2 = self.declarations in
  match x2 with
  | None ->
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (TypeDeclId) in
         I.indexed_map_iter)
           self.type_decls)
        ""
        (fun x5 x6 x7 ->
          let c1 =
            match (x5, x6, x7) with
            | x0, x1, x2 -> x0
          in
          let out1 =
            match (x5, x6, x7) with
            | x0, x1, x2 -> x1
          in
          type_decl_pretty
            (match (x5, x6, x7) with
            | x0, x1, x2 -> x2)
            c1 out1;
          str_pretty "\n\n" c1 out1;
          ();
          ());
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (GlobalDeclId) in
         I.indexed_map_iter)
           self.global_decls)
        ""
        (fun x9 x10 x11 ->
          let c2 =
            match (x9, x10, x11) with
            | x0, x1, x2 -> x0
          in
          let out2 =
            match (x9, x10, x11) with
            | x0, x1, x2 -> x1
          in
          global_decl_pretty
            (match (x9, x10, x11) with
            | x0, x1, x2 -> x2)
            c2 out2;
          str_pretty "\n\n" c2 out2;
          ();
          ());
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (TraitDeclId) in
         I.indexed_map_iter)
           self.trait_decls)
        ""
        (fun x13 x14 x15 ->
          let c3 =
            match (x13, x14, x15) with
            | x0, x1, x2 -> x0
          in
          let out3 =
            match (x13, x14, x15) with
            | x0, x1, x2 -> x1
          in
          trait_decl_pretty
            (match (x13, x14, x15) with
            | x0, x1, x2 -> x2)
            c3 out3;
          str_pretty "\n\n" c3 out3;
          ();
          ());
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (TraitImplId) in
         I.indexed_map_iter)
           self.trait_impls)
        ""
        (fun x17 x18 x19 ->
          let c4 =
            match (x17, x18, x19) with
            | x0, x1, x2 -> x0
          in
          let out4 =
            match (x17, x18, x19) with
            | x0, x1, x2 -> x1
          in
          trait_impl_pretty
            (match (x17, x18, x19) with
            | x0, x1, x2 -> x2)
            c4 out4;
          str_pretty "\n\n" c4 out4;
          ();
          ());
      fmt_ctx_join_with c out
        ((let module I = IdxPrims (FunDeclId) in
         I.indexed_map_iter)
           self.fun_decls)
        ""
        (fun x21 x22 x23 ->
          let c5 =
            match (x21, x22, x23) with
            | x0, x1, x2 -> x0
          in
          let out5 =
            match (x21, x22, x23) with
            | x0, x1, x2 -> x1
          in
          fun_decl_pretty
            (match (x21, x22, x23) with
            | x0, x1, x2 -> x2)
            c5 out5;
          str_pretty "\n\n" c5 out5;
          ();
          ());
      ();
      ()
  | Some x3 ->
      fmt_ctx_join_with c out x3 "" (fun x25 x26 x27 ->
          fmt_ctx_join_with
            (match (x25, x26, x27) with
            | x0, x1, x2 -> x0)
            (match (x25, x26, x27) with
            | x0, x1, x2 -> x1)
            (declaration_group_get_ids
               (match (x25, x26, x27) with
               | x0, x1, x2 -> x2))
            ""
            (fun x29 x30 x31 ->
              let c6 =
                match (x29, x30, x31) with
                | x0, x1, x2 -> x0
              in
              let out6 =
                match (x29, x30, x31) with
                | x0, x1, x2 -> x1
              in
              let id =
                match (x29, x30, x31) with
                | x0, x1, x2 -> x2
              in
              let x32 = translated_crate_get_item self id in
              let x34 =
                match x32 with
                | None ->
                    str_pretty "Missing decl: " c6 out6;
                    item_id_pretty id c6 out6;
                    str_pretty "\n\n" c6 out6;
                    ();
                    ()
                | Some x33 ->
                    item_ref_pretty x33 c6 out6;
                    str_pretty "\n\n" c6 out6;
                    ();
                    ()
              in
              (fun x35 c7 out7 -> ()) x34 c6 out6;
              ();
              ());
          ();
          ());
      ();
      ()

and pp_translated_crate (env : fmt_ctx) (fmt : Format.formatter)
    (x : translated_crate) : unit =
  translated_crate_pretty x env fmt

and assoc_const_id_pretty : assoc_const_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (assoc_const_id_index self) c out;
  ();
  ()

and pp_assoc_const_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_const_id) : unit =
  assoc_const_id_pretty x env fmt

and assoc_type_id_pretty : assoc_type_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (assoc_type_id_index self) c out;
  ();
  ()

and pp_assoc_type_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : assoc_type_id) : unit =
  assoc_type_id_pretty x env fmt

and const_generic_var_id_pretty :
    const_generic_var_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (const_generic_var_id_index self) c out;
  ();
  ()

and pp_const_generic_var_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : const_generic_var_id) : unit =
  const_generic_var_id_pretty x env fmt

and disambiguator_pretty : disambiguator -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (disambiguator_index self) c out;
  ();
  ()

and pp_disambiguator (env : fmt_ctx) (fmt : Format.formatter)
    (x : disambiguator) : unit =
  disambiguator_pretty x env fmt

and field_id_pretty : field_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (field_id_index self) c out;
  ();
  ()

and pp_field_id (env : fmt_ctx) (fmt : Format.formatter) (x : field_id) : unit =
  field_id_pretty x env fmt

and region_id_pretty : region_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (region_id_index self) c out;
  ();
  ()

and pp_region_id (env : fmt_ctx) (fmt : Format.formatter) (x : region_id) : unit
    =
  region_id_pretty x env fmt

and trait_clause_id_pretty : trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (trait_clause_id_index self) c out;
  ();
  ()

and pp_trait_clause_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_clause_id) : unit =
  trait_clause_id_pretty x env fmt

and trait_method_id_pretty : trait_method_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (trait_method_id_index self) c out;
  ();
  ()

and pp_trait_method_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_method_id) : unit =
  trait_method_id_pretty x env fmt

and trait_type_constraint_id_pretty :
    trait_type_constraint_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (trait_type_constraint_id_index self) c out;
  ();
  ()

and pp_trait_type_constraint_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint_id) : unit =
  trait_type_constraint_id_pretty x env fmt

and type_var_id_pretty : type_var_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (type_var_id_index self) c out;
  ();
  ()

and pp_type_var_id (env : fmt_ctx) (fmt : Format.formatter) (x : type_var_id) :
    unit =
  type_var_id_pretty x env fmt

and ullbc_block_id_pretty :
    Generated_UllbcAst.block_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (ullbc_block_id_index self) c out;
  ();
  ()

and pp_ullbc_block_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.block_id) : unit =
  ullbc_block_id_pretty x env fmt

and variant_id_pretty : variant_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  usize_pretty (variant_id_index self) c out;
  ();
  ()

and pp_variant_id (env : fmt_ctx) (fmt : Format.formatter) (x : variant_id) :
    unit =
  variant_id_pretty x env fmt

and abort_kind_pretty : abort_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x1 =
    match self with
    | AbortPanic -> "panic"
    | AbortUndefinedBehavior -> "undefined_behavior"
    | AbortUnwindTerminate x ->
        let x2 =
          match x with
          | Abi -> "unwind_terminate(abi)"
          | InCleanup -> "unwind_terminate(in_cleanup)"
        in
        x2
  in
  str_pretty x1 c out;
  ();
  ()

and pp_abort_kind (env : fmt_ctx) (fmt : Format.formatter) (x : abort_kind) :
    unit =
  abort_kind_pretty x env fmt

and rustc_extern_abi_pretty : rustc_extern_abi -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty (rustc_extern_abi_rust_name self) c out;
  ();
  ()

and pp_rustc_extern_abi (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_extern_abi) : unit =
  rustc_extern_abi_pretty x env fmt

and builtin_assert_kind_pretty :
    builtin_assert_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x7 =
    match self with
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
    | ResumedAfterDrop -> "resumed_after_drop"
  in
  str_pretty x7 c out;
  ();
  ()

and pp_builtin_assert_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : builtin_assert_kind) : unit =
  builtin_assert_kind_pretty x env fmt

and item_id_pretty : item_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = fmt_ctx_get_crate c in
  match x with
  | None -> (
      match self with
      | IdType x2 ->
          str_pretty "@Adt" c out;
          usize_pretty (type_decl_id_index x2) c out;
          ();
          ()
      | IdTraitDecl x3 ->
          str_pretty "@TraitDecl" c out;
          usize_pretty (trait_decl_id_index x3) c out;
          ();
          ()
      | IdTraitImpl x4 ->
          str_pretty "@TraitImpl" c out;
          usize_pretty (trait_impl_id_index x4) c out;
          ();
          ()
      | IdFun x5 ->
          str_pretty "@Fun" c out;
          usize_pretty (fun_decl_id_index x5) c out;
          ();
          ()
      | IdGlobal x6 ->
          str_pretty "@Global" c out;
          usize_pretty (global_decl_id_index x6) c out;
          ();
          ())
  | Some x1 ->
      name_pretty (translated_crate_item_short_name x1 self) c out;
      ();
      ()

and pp_item_id (env : fmt_ctx) (fmt : Format.formatter) (x : item_id) : unit =
  item_id_pretty x env fmt

and maybe_assoc_item_id_pretty :
    maybe_assoc_item_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ItemFree x ->
      item_id_pretty x c out;
      ();
      ()
  | ItemAssoc (x1, x2) ->
      let trait_id = x1 in
      item_id_pretty (IdTraitDecl trait_id) c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_item_name c out trait_id x2;
      (fun x3 c1 out1 -> ()) () c out;
      ();
      ()

and pp_maybe_assoc_item_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : maybe_assoc_item_id) : unit =
  maybe_assoc_item_id_pretty x env fmt

and item_ref_pretty : item_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ItemType x ->
      (ref_pretty type_decl_pretty) x c out;
      ();
      ()
  | ItemFun x1 ->
      (ref_pretty fun_decl_pretty) x1 c out;
      ();
      ()
  | ItemGlobal x2 ->
      (ref_pretty global_decl_pretty) x2 c out;
      ();
      ()
  | ItemTraitDecl x3 ->
      (ref_pretty trait_decl_pretty) x3 c out;
      ();
      ()
  | ItemTraitImpl x4 ->
      (ref_pretty trait_impl_pretty) x4 c out;
      ();
      ()

and pp_item_ref (env : fmt_ctx) (fmt : Format.formatter) (x : item_ref) : unit =
  item_ref_pretty x env fmt

and assertion_pretty : assertion -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "assert(" c out;
  operand_pretty self.cond c out;
  str_pretty " == " c out;
  bool_pretty self.expected c out;
  str_pretty ")" c out;
  let x = self.check_kind in
  match x with
  | Some x1 ->
      str_pretty " (" c out;
      builtin_assert_kind_pretty x1 c out;
      str_pretty ")" c out;
      ();
      ()
  | _ ->
      ();
      ()

and pp_assertion (env : fmt_ctx) (fmt : Format.formatter) (x : assertion) : unit
    =
  assertion_pretty x env fmt

and overflow_mode_pretty : overflow_mode -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | OPanic ->
      str_pretty "panic" c out;
      ();
      ()
  | OUB ->
      str_pretty "ub" c out;
      ();
      ()
  | OWrap ->
      str_pretty "wrap" c out;
      ();
      ()

and pp_overflow_mode (env : fmt_ctx) (fmt : Format.formatter)
    (x : overflow_mode) : unit =
  overflow_mode_pretty x env fmt

and binop_pretty : binop -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | BitXor ->
      str_pretty "^" c out;
      ();
      ()
  | BitAnd ->
      str_pretty "&" c out;
      ();
      ()
  | BitOr ->
      str_pretty "|" c out;
      ();
      ()
  | Eq ->
      str_pretty "==" c out;
      ();
      ()
  | Lt ->
      str_pretty "<" c out;
      ();
      ()
  | Le ->
      str_pretty "<=" c out;
      ();
      ()
  | Ne ->
      str_pretty "!=" c out;
      ();
      ()
  | Ge ->
      str_pretty ">=" c out;
      ();
      ()
  | Gt ->
      str_pretty ">" c out;
      ();
      ()
  | Add x ->
      overflow_mode_pretty x c out;
      str_pretty ".+" c out;
      ();
      ()
  | Sub x1 ->
      overflow_mode_pretty x1 c out;
      str_pretty ".-" c out;
      ();
      ()
  | Mul x2 ->
      overflow_mode_pretty x2 c out;
      str_pretty ".*" c out;
      ();
      ()
  | Div x3 ->
      overflow_mode_pretty x3 c out;
      str_pretty "./" c out;
      ();
      ()
  | Rem x4 ->
      overflow_mode_pretty x4 c out;
      str_pretty ".%" c out;
      ();
      ()
  | Shl x5 ->
      overflow_mode_pretty x5 c out;
      str_pretty ".<<" c out;
      ();
      ()
  | Shr x6 ->
      overflow_mode_pretty x6 c out;
      str_pretty ".>>" c out;
      ();
      ()
  | Cmp ->
      str_pretty "cmp" c out;
      ();
      ()

and pp_binop (env : fmt_ctx) (fmt : Format.formatter) (x : binop) : unit =
  binop_pretty x env fmt

and llbc_block_pretty : Generated_LlbcAst.block -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with c out (self : Generated_LlbcAst.block).statements ""
    (fun x1 x2 x3 ->
      let c1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x1
      in
      let st =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x2
      in
      match llbc_statement_is_printed st c1 with
      | false ->
          ();
          ()
      | _ ->
          fmt_ctx_newline c1 out1;
          llbc_statement_pretty st c1 out1;
          ();
          ());
  ();
  ()

and pp_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block) : unit =
  llbc_block_pretty x env fmt

and ullbc_block_pretty : Generated_UllbcAst.block -> fmt_ctx -> output -> unit =
 fun self c out ->
  (fmt_ctx_list ullbc_statement_pretty)
    c out "" (self : Generated_UllbcAst.block).statements;
  terminator_pretty self.terminator c out;
  str_pretty ";" c out;
  ();
  ()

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
        str_pretty "}" c out;
        ();
        ()
    | StructuredBody x1 ->
        str_pretty "{" c out;
        gexpr_body_llbc_block_pretty x1 (fmt_ctx_increase_indent c) out;
        fmt_ctx_newline c out;
        str_pretty "}" c out;
        ();
        ()
    | TargetDispatchBody x2 ->
        str_pretty "= target_dispatch {" c out;
        fmt_ctx_join_with (fmt_ctx_increase_indent c) out x2 "" (fun x6 x7 x8 ->
            let c1 =
              match (x6, x7, x8) with
              | x0, x1, x2 -> x0
            in
            let out1 =
              match (x6, x7, x8) with
              | x0, x1, x2 -> x1
            in
            let x9 =
              match (x6, x7, x8) with
              | x0, x1, x2 -> x2
            in
            fmt_ctx_newline c1 out1;
            string_pretty
              (match x9 with
              | x0, x1 -> x0)
              c1 out1;
            str_pretty " => " c1 out1;
            fun_decl_ref_pretty
              (match x9 with
              | x0, x1 -> x1)
              c1 out1;
            str_pretty "," c1 out1;
            ();
            ());
        fmt_ctx_newline c out;
        str_pretty "}" c out;
        ();
        ()
    | ExternBody (symbol, definition) ->
        let definition1 = definition in
        str_pretty "= <extern:" c out;
        string_pretty symbol c out;
        str_pretty ">" c out;
        let x13 =
          match definition1 with
          | StronglyLinked x10 ->
              str_pretty " linked(strong) to " c out;
              fun_decl_ref_pretty x10 c out;
              ();
              ()
          | WeaklyLinked x11 ->
              str_pretty " linked(weak) to " c out;
              (fmt_ctx_list fun_decl_ref_pretty) c out ", " x11;
              ();
              ()
          | AllocatorShim x12 ->
              str_pretty " linked(alloc) to " c out;
              fun_decl_ref_pretty x12 c out;
              ();
              ()
          | Unlinked ->
              ();
              ()
        in
        (fun x14 c2 out2 -> ()) x13 c out;
        ();
        ()
    | IntrinsicBody (name, arg_names, fallback, fallback_is_spec) ->
        let fallback1 = fallback in
        str_pretty "= <intrinsic:" c out;
        string_pretty name c out;
        str_pretty ">" c out;
        let x16 =
          match fallback1 with
          | Some x15 ->
              str_pretty " with fallback" c out;
              let () =
                match fallback_is_spec with
                | false -> ()
                | _ ->
                    str_pretty " (spec)" c out;
                    ()
              in
              str_pretty " " c out;
              fun_decl_ref_pretty x15 c out;
              ();
              ()
          | _ ->
              ();
              ()
        in
        x16
    | OpaqueBody ->
        str_pretty "= <opaque>" c out;
        ();
        ()
    | MissingBody ->
        str_pretty "= <missing>" c out;
        ();
        ()
    | ErrorBody x3 ->
        str_pretty "= error(\"" c out;
        string_pretty x3.msg c out;
        str_pretty "\")" c out;
        ();
        ()
  in
  (fun x17 c3 out3 -> ()) x4 c out;
  ();
  ()

and pp_body (env : fmt_ctx) (fmt : Format.formatter) (x : body) : unit =
  body_pretty x env fmt

and call_pretty : call -> fmt_ctx -> output -> unit =
 fun self c out ->
  fn_operand_pretty self.func c out;
  str_pretty "(" c out;
  (fmt_ctx_list operand_pretty) c out ", " (self : call).args;
  str_pretty ")" c out;
  ();
  ()

and pp_call (env : fmt_ctx) (fmt : Format.formatter) (x : call) : unit =
  call_pretty x env fmt

and asm_register_pretty : asm_register -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Explicit x ->
      fmt_ctx_quoted c out (fun x3 x4 ->
          ustr_pretty x
            (match (x3, x4) with
            | x0, x1 -> x0)
            (match (x3, x4) with
            | x0, x1 -> x1);
          ();
          ());
      ()
  | Class x1 ->
      ustr_pretty x1 c out;
      ();
      ()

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
      operand_pretty value c out;
      ();
      ()
  | Out (reg1, late, place) ->
      let place1 = place in
      let op =
        match late with
        | false -> "out"
        | _ -> "lateout"
      in
      str_pretty op c out;
      str_pretty "(" c out;
      asm_register_pretty reg1 c out;
      str_pretty ") " c out;
      let x5 =
        match place1 with
        | None ->
            str_pretty "_" c out;
            ();
            ()
        | Some x4 ->
            place_pretty x4 c out;
            ();
            ()
      in
      (fun x6 c1 out1 -> ()) x5 c out;
      ();
      ()
  | InOut (reg2, late1, in_value, out_place) ->
      let out_place1 = out_place in
      let op1 =
        match late1 with
        | false -> "inout"
        | _ -> "inlateout"
      in
      str_pretty op1 c out;
      str_pretty "(" c out;
      asm_register_pretty reg2 c out;
      str_pretty ") " c out;
      operand_pretty in_value c out;
      str_pretty " => " c out;
      let x8 =
        match out_place1 with
        | None ->
            str_pretty "_" c out;
            ();
            ()
        | Some x7 ->
            place_pretty x7 c out;
            ();
            ()
      in
      (fun x9 c2 out2 -> ()) x8 c out;
      ();
      ()
  | Const x ->
      str_pretty "const " c out;
      constant_expr_pretty x c out;
      ();
      ()
  | SymFn x1 ->
      str_pretty "sym " c out;
      fn_ptr_pretty x1 c out;
      ();
      ()
  | SymStatic x2 ->
      str_pretty "sym " c out;
      global_decl_ref_pretty x2 c out;
      ();
      ()
  | Label x3 ->
      str_pretty "label(branch " c out;
      usize_pretty (branch_id_index x3) c out;
      str_pretty ")" c out;
      ();
      ()

and pp_asm_operand (env : fmt_ctx) (fmt : Format.formatter) (x : asm_operand) :
    unit =
  asm_operand_pretty x env fmt

and inline_asm_pretty : inline_asm -> fmt_ctx -> output -> unit =
 fun self c out ->
  let mac =
    match (self : inline_asm).kind with
    | Asm -> "asm"
    | NakedAsm -> "naked_asm"
  in
  let options = self.options in
  let flags =
    (fun x3 -> x3)
      ((fun xs f -> List.filter f xs)
         ((fun x -> x)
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
         (fun x2 ->
           match
             match x2 with
             | x0 -> x0
           with
           | x0, x1 -> x0))
  in
  str_pretty mac c out;
  str_pretty "!(" c out;
  fmt_ctx_quoted c out (fun x5 x6 ->
      fmt_ctx_join_with
        (match (x5, x6) with
        | x0, x1 -> x0)
        (match (x5, x6) with
        | x0, x1 -> x1)
        self.template ""
        (fun x8 x9 x10 ->
          asm_template_piece_pretty
            (match (x8, x9, x10) with
            | x0, x1, x2 -> x2)
            (match (x8, x9, x10) with
            | x0, x1, x2 -> x0)
            (match (x8, x9, x10) with
            | x0, x1, x2 -> x1);
          ();
          ());
      ();
      ());
  (fun x11 c1 out1 -> ()) () c out;
  fmt_ctx_join_with c out self.operands "" (fun x13 x14 x15 ->
      let c2 =
        match (x13, x14, x15) with
        | x0, x1, x2 -> x0
      in
      let out2 =
        match (x13, x14, x15) with
        | x0, x1, x2 -> x1
      in
      str_pretty ", " c2 out2;
      asm_operand_pretty
        (match (x13, x14, x15) with
        | x0, x1, x2 -> x2)
        c2 out2;
      ();
      ());
  let () =
    match
      (fun xs1 ->
        match xs1 with
        | [] -> true
        | _ -> false)
        flags
    with
    | false ->
        str_pretty ", options(" c out;
        fmt_ctx_join_with c out flags ", " (fun x17 x18 x19 ->
            (ref_pretty str_pretty)
              (match
                 match (x17, x18, x19) with
                 | x0, x1, x2 -> x2
               with
              | x0, x1 -> x1)
              (match (x17, x18, x19) with
              | x0, x1, x2 -> x0)
              (match (x17, x18, x19) with
              | x0, x1, x2 -> x1);
            ();
            ());
        str_pretty ")" c out;
        ()
    | _ -> ()
  in
  str_pretty ")" c out;
  ();
  ()

and pp_inline_asm (env : fmt_ctx) (fmt : Format.formatter) (x : inline_asm) :
    unit =
  inline_asm_pretty x env fmt

and asm_template_piece_pretty : asm_template_piece -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  match self with
  | AsmTemplateText x ->
      fmt_ctx_join_with c out
        (str_chars ((fun x1 -> x1) x))
        ""
        (fun x3 x4 x5 ->
          let c1 =
            match (x3, x4, x5) with
            | x0, x1, x2 -> x0
          in
          let out1 =
            match (x3, x4, x5) with
            | x0, x1, x2 -> x1
          in
          let ch =
            match (x3, x4, x5) with
            | x0, x1, x2 -> x2
          in
          let () =
            match ch = Uchar.of_int 123 with
            | false ->
                let () =
                  match ch = Uchar.of_int 125 with
                  | false -> ()
                  | _ ->
                      char_pretty ch c1 out1;
                      ()
                in
                ()
            | _ ->
                char_pretty ch c1 out1;
                ()
          in
          char_pretty ch c1 out1;
          ();
          ());
      ();
      ()
  | AsmTemplatePlaceholder (operand_id, modifier, span) ->
      let modifier1 = modifier in
      str_pretty "{" c out;
      usize_pretty (asm_operand_id_index operand_id) c out;
      let () =
        match modifier1 with
        | Some x6 ->
            str_pretty ":" c out;
            char_pretty x6 c out;
            ()
        | _ -> ()
      in
      str_pretty "}" c out;
      ();
      ()

and pp_asm_template_piece (env : fmt_ctx) (fmt : Format.formatter)
    (x : asm_template_piece) : unit =
  asm_template_piece_pretty x env fmt

and unsizing_metadata_pretty : unsizing_metadata -> fmt_ctx -> output -> unit =
 fun self c out ->
  let k =
   fun tref ->
    trait_ref_pretty tref c out;
    ();
    ()
  in
  match self with
  | MetaLength x ->
      constant_expr_pretty x c out;
      ();
      ()
  | MetaVTable (x1, x2) ->
      constant_expr_pretty x2 c out;
      ();
      ()
  | MetaVTableUpcast x3 ->
      str_pretty " at [" c out;
      (fmt_ctx_list field_id_pretty) c out ", " x3;
      str_pretty "]" c out;
      ();
      ()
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
      str_pretty ">" c out;
      ();
      ()
  | CastRawPtr x1 ->
      str_pretty "cast<" c out;
      ty_pretty x1 c out;
      str_pretty ">" c out;
      ();
      ()
  | CastPtrExposeProvenance x2 ->
      str_pretty "cast_expose<" c out;
      integer_type_pretty x2 c out;
      str_pretty ">" c out;
      ();
      ()
  | CastPtrWithExposedProvenance x3 ->
      str_pretty "cast_with_exposed<" c out;
      ty_pretty x3 c out;
      str_pretty ">" c out;
      ();
      ()
  | CastFnDefToFnPtr ->
      str_pretty "fn_def_to_fn_ptr" c out;
      ();
      ()
  | CastFnPtrToUnsafe ->
      str_pretty "fn_ptr_to_unsafe" c out;
      ();
      ()
  | CastSubtype x4 ->
      str_pretty "subtype<" c out;
      ty_pretty x4 c out;
      str_pretty ">" c out;
      ();
      ()
  | CastUnsize (x5, x6, x7) ->
      str_pretty "unsize_cast<" c out;
      ty_pretty x5 c out;
      str_pretty ", " c out;
      unsizing_metadata_pretty x6 c out;
      str_pretty ">" c out;
      ();
      ()
  | CastTransmute x8 ->
      str_pretty "transmute<" c out;
      ty_pretty x8 c out;
      str_pretty ">" c out;
      ();
      ()
  | CastBoxDerefTransmute x9 ->
      str_pretty "box_deref_transmute<" c out;
      ty_pretty x9 c out;
      str_pretty ">" c out;
      ();
      ()
  | CastConcretize (x10, x11) ->
      str_pretty "concretize<" c out;
      ty_pretty x10 c out;
      str_pretty ">" c out;
      ();
      ()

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
        ((fun x3 -> x3)
           (match (x1, x2) with
           | x0, x1 -> x0)
             .trait_clauses)
        (match (x1, x2) with
        | x0, x1 -> x1))
    (fun x5 -> None);
  ()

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
        ((fun x3 -> x3)
           (match (x1, x2) with
            | x0, x1 -> x0
             : generic_params)
             .const_generics)
        (match (x1, x2) with
        | x0, x1 -> x1))
    (fun x5 ->
      Some
        ((fun x6 -> x6)
           (match x5 with
            | x0 -> x0
             : const_generic_param)
             .name));
  ()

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
        ((fun x3 -> x3)
           (match (x1, x2) with
            | x0, x1 -> x0
             : generic_params)
             .regions)
        (match (x1, x2) with
        | x0, x1 -> x1))
    (fun x5 ->
      (fun x6 -> x6)
        (match x5 with
         | x0 -> x0
          : region_param)
          .name);
  ()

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
        ((fun x3 -> x3)
           (match (x1, x2) with
            | x0, x1 -> x0
             : generic_params)
             .types)
        (match (x1, x2) with
        | x0, x1 -> x1))
    (fun x5 ->
      Some
        ((fun x6 -> x6)
           (match x5 with
            | x0 -> x0
             : type_param)
             .name));
  ()

and pp_de_bruijn_var_type_var_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : type_var_id de_bruijn_var) : unit =
  de_bruijn_var_type_var_id_pretty x env fmt

and const_generic_param_pretty :
    const_generic_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "const " c out;
  string_pretty (self : const_generic_param).name c out;
  str_pretty " : " c out;
  ty_pretty (self : const_generic_param).ty c out;
  ();
  ()

and pp_const_generic_param (env : fmt_ctx) (fmt : Format.formatter)
    (x : const_generic_param) : unit =
  const_generic_param_pretty x env fmt

and declaration_group_pretty : declaration_group -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | TypeGroup x ->
      str_pretty "Type decls group: " c out;
      (g_declaration_group_pretty type_decl_id_pretty) x c out;
      ();
      ()
  | FunGroup x1 ->
      str_pretty "Fun decls group: " c out;
      (g_declaration_group_pretty fun_decl_id_pretty) x1 c out;
      ();
      ()
  | GlobalGroup x2 ->
      str_pretty "Global decls group: " c out;
      (g_declaration_group_pretty global_decl_id_pretty) x2 c out;
      ();
      ()
  | TraitDeclGroup x3 ->
      str_pretty "Trait decls group: " c out;
      (g_declaration_group_pretty trait_decl_id_pretty) x3 c out;
      ();
      ()
  | TraitImplGroup x4 ->
      str_pretty "Trait impls group: " c out;
      (g_declaration_group_pretty trait_impl_id_pretty) x4 c out;
      ();
      ()
  | MixedGroup x5 ->
      str_pretty "Mixed group: " c out;
      (g_declaration_group_pretty item_id_pretty) x5 c out;
      ();
      ()

and pp_declaration_group (env : fmt_ctx) (fmt : Format.formatter)
    (x : declaration_group) : unit =
  declaration_group_pretty x env fmt

and discriminator_pretty : discriminator -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Known x ->
      fmt_ctx_current_variant_name c out x;
      ()
  | Invalid ->
      str_pretty "invalid" c out;
      ();
      ()
  | Branch (offset, int_ty, children, fallback) ->
      str_pretty "read at offset " c out;
      offset_expr_pretty offset c out;
      str_pretty " { " c out;
      fmt_ctx_join_with c out children "" (fun x2 x3 x4 ->
          let c1 =
            match (x2, x3, x4) with
            | x0, x1, x2 -> x0
          in
          let out1 =
            match (x2, x3, x4) with
            | x0, x1, x2 -> x1
          in
          let x5 =
            match (x2, x3, x4) with
            | x0, x1, x2 -> x2
          in
          let range =
            match x5 with
            | x0, x1 -> x0
          in
          let () =
            match (fun a b -> a = b) range.range_start range.range_end with
            | false ->
                integer_value_pretty range.range_start c1 out1;
                str_pretty "..=" c1 out1;
                integer_value_pretty range.range_end c1 out1;
                ()
            | _ ->
                integer_value_pretty range.range_start c1 out1;
                ()
          in
          str_pretty " => " c1 out1;
          discriminator_pretty
            (match x5 with
            | x0, x1 -> x1)
            c1 out1;
          str_pretty ", " c1 out1;
          ();
          ());
      str_pretty "_ => " c out;
      discriminator_pretty fallback c out;
      str_pretty " }" c out;
      ();
      ()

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
  let () =
    match List.length ((fun x5 -> x5) ((fun x4 -> x4) types)) > 1 with
    | false -> ()
    | _ ->
        str_pretty "exists<" c1 out;
        (fmt_ctx_list type_param_pretty)
          c1 out ", "
          ((fun xs1 n -> List.filteri (fun i _ -> i >= n) xs1)
             ((fun x8 -> x8) ((fun x7 -> x7) ((fun x6 -> x6) types)))
             1);
        str_pretty "> " c1 out;
        ()
  in
  fmt_ctx_join_with c1 out trait_clauses " + " (fun x10 x11 x12 ->
      let c2 =
        match (x10, x11, x12) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x10, x11, x12) with
        | x0, x1, x2 -> x1
      in
      let clause =
        match (x10, x11, x12) with
        | x0, x1, x2 -> x2
      in
      let cstrs =
        (fun x18 -> x18)
          ((fun xs2 f1 -> List.filter f1 xs2)
             ((fun x15 -> x15)
                ((fun x14 -> x14)
                   ((fun x13 -> x13) params.trait_type_constraints)))
             (fun x17 ->
               (fun a b -> a = b)
                 (trait_ref_dyn_clause_id
                    (match x17 with
                     | x0 -> x0
                      : _ region_binder)
                      .binder_value
                      .trait_ref)
                 clause.clause_id))
      in
      let pred =
        match
          trait_decl_ref_split_self
            (clause.trait : _ region_binder).binder_value
        with
        | x0, x1 -> x1
      in
      let has_generics =
        match generic_args_has_explicits (pred : trait_decl_ref).generics with
        | false ->
            let has_generics1 =
              not
                ((fun xs3 ->
                   match xs3 with
                   | [] -> true
                   | _ -> false)
                   cstrs)
            in
            has_generics1
        | _ -> true
      in
      let c3 = fmt_ctx_push_bound_regions c2 clause.trait.binder_regions in
      region_binder_pretty_for clause.trait c3 out1;
      (fun x19 c4 out2 -> ()) () c3 out1;
      trait_decl_id_pretty (pred : trait_decl_ref).id c3 out1;
      let x20 =
        match has_generics with
        | false ->
            ();
            ()
        | _ ->
            str_pretty "<" c3 out1;
            generic_args_pretty_explicits (pred : trait_decl_ref).generics c3
              out1;
            (fun x21 c5 out3 -> ()) () c3 out1;
            ();
            ()
      in
      (fun x22 c6 out4 -> ()) x20 c2 out1;
      let () =
        match generic_args_has_explicits (pred : trait_decl_ref).generics with
        | false -> ()
        | _ ->
            let () =
              match
                (fun xs4 ->
                  match xs4 with
                  | [] -> true
                  | _ -> false)
                  cstrs
              with
              | false ->
                  str_pretty ", " c2 out1;
                  ()
              | _ -> ()
            in
            ()
      in
      fmt_ctx_join_with c2 out1 cstrs ", " (fun x24 x25 x26 ->
          let out5 =
            match (x24, x25, x26) with
            | x0, x1, x2 -> x1
          in
          let cstr =
            match (x24, x25, x26) with
            | x0, x1, x2 -> x2
          in
          let c7 =
            fmt_ctx_push_bound_regions
              (match (x24, x25, x26) with
              | x0, x1, x2 -> x0)
              cstr.binder_regions
          in
          let cstr1 = (cstr : _ region_binder).binder_value in
          trait_ref_dyn_clause_path cstr1.trait_ref c7 out5;
          (fun x27 c8 out6 -> ()) () c7 out5;
          fmt_ctx_assoc_type_name c7 out5
            (trait_ref_trait_id cstr1.trait_ref)
            cstr1.type_id;
          (fun x28 c9 out7 -> ()) () c7 out5;
          str_pretty " = " c7 out5;
          ty_pretty (cstr1 : trait_type_constraint).ty c7 out5;
          ();
          ());
      let x29 =
        match has_generics with
        | false ->
            ();
            ()
        | _ ->
            str_pretty ">" c2 out1;
            ();
            ()
      in
      x29);
  let () =
    match
      (fun xs5 ->
        match xs5 with
        | [] -> true
        | _ -> false)
        ((fun x31 -> x31) ((fun x30 -> x30) trait_clauses))
    with
    | false ->
        let () =
          match
            (fun xs f -> List.exists f xs)
              ((fun x1 -> x1) ((fun x -> x) outlives))
              (fun x3 ->
                not
                  (region_is_erased
                     (match
                        (match x3 with
                         | x0 -> x0
                          : _ region_binder)
                          .binder_value
                      with
                     | x0, x1 -> x1)))
          with
          | false -> ()
          | _ ->
              str_pretty " + " c1 out;
              ()
        in
        ()
    | _ -> ()
  in
  fmt_ctx_join_with c1 out
    ((fun xs6 f2 -> List.filter f2 xs6)
       ((fun x33 -> x33) ((fun x32 -> x32) outlives))
       (fun x35 ->
         not
           (region_is_erased
              (match
                 (match x35 with
                  | x0 -> x0
                   : _ region_binder)
                   .binder_value
               with
              | x0, x1 -> x1))))
    " + "
    (fun x37 x38 x39 ->
      let c10 =
        match (x37, x38, x39) with
        | x0, x1, x2 -> x0
      in
      let out8 =
        match (x37, x38, x39) with
        | x0, x1, x2 -> x1
      in
      region_binder_pretty_as_for_with
        (match (x37, x38, x39) with
        | x0, x1, x2 -> x2)
        c10 out8
        (fun x41 x42 x43 ->
          region_pretty
            (match
               match (x41, x42, x43) with
               | x0, x1, x2 -> x2
             with
            | x0, x1 -> x1)
            (match (x41, x42, x43) with
            | x0, x1, x2 -> x0)
            (match (x41, x42, x43) with
            | x0, x1, x2 -> x1);
          ();
          ());
      (fun x44 c11 out9 -> ()) () c10 out8;
      ();
      ());
  ();
  ()

and pp_dyn_predicate (env : fmt_ctx) (fmt : Format.formatter)
    (x : dyn_predicate) : unit =
  dyn_predicate_pretty x env fmt

and field_pretty : field -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.field_name c out;
  str_pretty ": " c out;
  ty_pretty self.field_ty c out;
  ();
  ()

and pp_field (env : fmt_ctx) (fmt : Format.formatter) (x : field) : unit =
  field_pretty x env fmt

and float_type_pretty : float_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x =
    match self with
    | F16 -> "f16"
    | F32 -> "f32"
    | F64 -> "f64"
    | F128 -> "f128"
  in
  str_pretty x c out;
  ();
  ()

and pp_float_type (env : fmt_ctx) (fmt : Format.formatter) (x : float_type) :
    unit =
  float_type_pretty x env fmt

and float_value_pretty : float_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.float_value c out;
  float_type_pretty self.float_ty c out;
  ();
  ()

and pp_float_value (env : fmt_ctx) (fmt : Format.formatter) (x : float_value) :
    unit =
  float_value_pretty x env fmt

and fn_operand_pretty : fn_operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | FnOpRegular x ->
      fn_ptr_pretty x c out;
      ();
      ()
  | FnOpDynamic (x1, x2) ->
      str_pretty "(" c out;
      operand_pretty x1 c out;
      str_pretty ")" c out;
      region_args_pretty x2 c out;
      ();
      ()

and pp_fn_operand (env : fmt_ctx) (fmt : Format.formatter) (x : fn_operand) :
    unit =
  fn_operand_pretty x env fmt

and fn_ptr_pretty : fn_ptr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = (self : fn_ptr).kind in
  let x4 =
    match x with
    | Fun x1 ->
        fun_decl_id_pretty x1 c out;
        ();
        ()
    | TraitMethod (x2, x3) ->
        let trait_ref = x2 in
        trait_ref_pretty trait_ref c out;
        str_pretty "::" c out;
        fmt_ctx_method_name c out (trait_ref_trait_id trait_ref) x3;
        (fun x5 c1 out1 -> ()) () c out;
        ();
        ()
  in
  (fun x6 c2 out2 -> ()) x4 c out;
  generic_args_pretty (self : fn_ptr).generics c out;
  ();
  ()

and pp_fn_ptr (env : fmt_ctx) (fmt : Format.formatter) (x : fn_ptr) : unit =
  fn_ptr_pretty x env fmt

and fun_decl_pretty : fun_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_meta_item_intro (self : fun_decl).item_meta c out
    (fun x1 x2 ->
      let c1 =
        match (x1, x2) with
        | x0, x1 -> x0
      in
      let out1 =
        match (x1, x2) with
        | x0, x1 -> x1
      in
      let () =
        match ((self : fun_decl).signature : fun_sig).is_unsafe with
        | false -> ()
        | _ ->
            str_pretty "unsafe " c1 out1;
            ()
      in
      let () =
        match rustc_extern_abi_is_rust (self : fun_decl).signature.abi with
        | false ->
            str_pretty "extern \"" c1 out1;
            rustc_extern_abi_pretty (self : fun_decl).signature.abi c1 out1;
            str_pretty "\" " c1 out1;
            ()
        | _ -> ()
      in
      str_pretty "fn" c1 out1;
      ();
      ())
    (IdFun (self : fun_decl).def_id);
  let c2 = fmt_ctx_set_generics c (self : fun_decl).generics in
  let inputs = (self : fun_decl).signature.inputs in
  let args_of_locals =
   fun x4 x5 x6 ->
    let l =
      match (x4, x5, x6) with
      | x0, x1, x2 -> x2
    in
    fmt_ctx_join_with
      (fmt_ctx_set_locals
         (match (x4, x5, x6) with
         | x0, x1, x2 -> x0)
         l)
      (match (x4, x5, x6) with
      | x0, x1, x2 -> x1)
      ((fun xs1 ys -> List.of_seq (Seq.zip (List.to_seq xs1) (List.to_seq ys)))
         ((fun x8 -> x8) ((fun x7 -> x7) inputs))
         ((fun xs n -> List.filteri (fun i _ -> i >= n) xs)
            ((fun x11 -> x11)
               ((fun x10 -> x10) ((fun x9 -> x9) (l : locals).locals)))
            1))
      ", "
      (fun x13 x14 x15 ->
        let c3 =
          match (x13, x14, x15) with
          | x0, x1, x2 -> x0
        in
        let out2 =
          match (x13, x14, x15) with
          | x0, x1, x2 -> x1
        in
        let x16 =
          match (x13, x14, x15) with
          | x0, x1, x2 -> x2
        in
        local_id_pretty
          (match x16 with
           | x0, x1 -> x1
            : local)
            .index c3 out2;
        str_pretty ": " c3 out2;
        ty_pretty
          (match x16 with
          | x0, x1 -> x0)
          c3 out2;
        ();
        ());
    ();
    ()
  in
  generic_params_pretty_bracketed (self : fun_decl).generics c2 out;
  (fun x17 c4 out3 -> ()) () c2 out;
  str_pretty "(" c2 out;
  let x18 = (self : fun_decl).body in
  let x23 =
    match x18 with
    | UnstructuredBody x19 ->
        args_of_locals
          (match (c2, out, (x19 : _ gexpr_body).locals) with
          | x0, x1, x2 -> x0)
          (match (c2, out, (x19 : _ gexpr_body).locals) with
          | x0, x1, x2 -> x1)
          (match (c2, out, (x19 : _ gexpr_body).locals) with
          | x0, x1, x2 -> x2);
        ()
    | StructuredBody x20 ->
        args_of_locals
          (match (c2, out, (x20 : _ gexpr_body).locals) with
          | x0, x1, x2 -> x0)
          (match (c2, out, (x20 : _ gexpr_body).locals) with
          | x0, x1, x2 -> x1)
          (match (c2, out, (x20 : _ gexpr_body).locals) with
          | x0, x1, x2 -> x2);
        ()
    | TargetDispatchBody x21 ->
        fmt_ctx_join_with c2 out
          ((List.mapi (fun i1 x26 -> (i1, x26)))
             ((fun x25 -> x25) ((fun x24 -> x24) inputs)))
          ", "
          (fun x28 x29 x30 ->
            let c5 =
              match (x28, x29, x30) with
              | x0, x1, x2 -> x0
            in
            let out4 =
              match (x28, x29, x30) with
              | x0, x1, x2 -> x1
            in
            let x31 =
              match (x28, x29, x30) with
              | x0, x1, x2 -> x2
            in
            local_id_pretty
              (local_id_new
                 ((match x31 with
                  | x0, x1 -> x0)
                 + 1))
              c5 out4;
            str_pretty ": " c5 out4;
            ty_pretty
              (match x31 with
              | x0, x1 -> x1)
              c5 out4;
            ();
            ());
        ();
        ()
    | ExternBody (symbol, definition) ->
        fmt_ctx_join_with c2 out
          ((List.mapi (fun i2 x34 -> (i2, x34)))
             ((fun x33 -> x33) ((fun x32 -> x32) inputs)))
          ", "
          (fun x36 x37 x38 ->
            let c6 =
              match (x36, x37, x38) with
              | x0, x1, x2 -> x0
            in
            let out5 =
              match (x36, x37, x38) with
              | x0, x1, x2 -> x1
            in
            let x39 =
              match (x36, x37, x38) with
              | x0, x1, x2 -> x2
            in
            local_id_pretty
              (local_id_new
                 ((match x39 with
                  | x0, x1 -> x0)
                 + 1))
              c6 out5;
            str_pretty ": " c6 out5;
            ty_pretty
              (match x39 with
              | x0, x1 -> x1)
              c6 out5;
            ();
            ());
        ();
        ()
    | IntrinsicBody (name, arg_names, fallback, fallback_is_spec) ->
        fmt_ctx_join_with c2 out
          ((List.mapi (fun i3 x42 -> (i3, x42)))
             ((fun xs2 ys1 ->
                List.of_seq (Seq.zip (List.to_seq xs2) (List.to_seq ys1)))
                ((fun x41 -> x41) ((fun x40 -> x40) inputs))
                arg_names))
          ", "
          (fun x44 x45 x46 ->
            let c7 =
              match (x44, x45, x46) with
              | x0, x1, x2 -> x0
            in
            let out6 =
              match (x44, x45, x46) with
              | x0, x1, x2 -> x1
            in
            let x47 =
              match (x44, x45, x46) with
              | x0, x1, x2 -> x2
            in
            let name1 =
              match
                match x47 with
                | x0, x1 -> x1
              with
              | x0, x1 -> x1
            in
            let () =
              match name1 with
              | Some x48 ->
                  string_pretty x48 c7 out6;
                  ()
              | _ -> ()
            in
            str_pretty "_" c7 out6;
            usize_pretty
              ((match x47 with
               | x0, x1 -> x0)
              + 1)
              c7 out6;
            str_pretty ": " c7 out6;
            ty_pretty
              (match
                 match x47 with
                 | x0, x1 -> x1
               with
              | x0, x1 -> x0)
              c7 out6;
            ();
            ());
        ();
        ()
    | OpaqueBody ->
        fmt_ctx_join_with c2 out
          ((List.mapi (fun i4 x51 -> (i4, x51)))
             ((fun x50 -> x50) ((fun x49 -> x49) inputs)))
          ", "
          (fun x53 x54 x55 ->
            let c8 =
              match (x53, x54, x55) with
              | x0, x1, x2 -> x0
            in
            let out7 =
              match (x53, x54, x55) with
              | x0, x1, x2 -> x1
            in
            let x56 =
              match (x53, x54, x55) with
              | x0, x1, x2 -> x2
            in
            local_id_pretty
              (local_id_new
                 ((match x56 with
                  | x0, x1 -> x0)
                 + 1))
              c8 out7;
            str_pretty ": " c8 out7;
            ty_pretty
              (match x56 with
              | x0, x1 -> x1)
              c8 out7;
            ();
            ());
        ();
        ()
    | MissingBody ->
        fmt_ctx_join_with c2 out
          ((List.mapi (fun i5 x59 -> (i5, x59)))
             ((fun x58 -> x58) ((fun x57 -> x57) inputs)))
          ", "
          (fun x61 x62 x63 ->
            let c9 =
              match (x61, x62, x63) with
              | x0, x1, x2 -> x0
            in
            let out8 =
              match (x61, x62, x63) with
              | x0, x1, x2 -> x1
            in
            let x64 =
              match (x61, x62, x63) with
              | x0, x1, x2 -> x2
            in
            local_id_pretty
              (local_id_new
                 ((match x64 with
                  | x0, x1 -> x0)
                 + 1))
              c9 out8;
            str_pretty ": " c9 out8;
            ty_pretty
              (match x64 with
              | x0, x1 -> x1)
              c9 out8;
            ();
            ());
        ();
        ()
    | ErrorBody x22 ->
        fmt_ctx_join_with c2 out
          ((List.mapi (fun i6 x67 -> (i6, x67)))
             ((fun x66 -> x66) ((fun x65 -> x65) inputs)))
          ", "
          (fun x69 x70 x71 ->
            let c10 =
              match (x69, x70, x71) with
              | x0, x1, x2 -> x0
            in
            let out9 =
              match (x69, x70, x71) with
              | x0, x1, x2 -> x1
            in
            let x72 =
              match (x69, x70, x71) with
              | x0, x1, x2 -> x2
            in
            local_id_pretty
              (local_id_new
                 ((match x72 with
                  | x0, x1 -> x0)
                 + 1))
              c10 out9;
            str_pretty ": " c10 out9;
            ty_pretty
              (match x72 with
              | x0, x1 -> x1)
              c10 out9;
            ();
            ());
        ();
        ()
  in
  (fun x73 c11 out10 -> ()) x23 c2 out;
  let () =
    match (self : fun_decl).signature.is_variadic with
    | false -> ()
    | _ ->
        let () =
          match
            (fun xs3 ->
              match xs3 with
              | [] -> true
              | _ -> false)
              inputs
          with
          | false ->
              str_pretty ", " c2 out;
              ()
          | _ -> ()
        in
        str_pretty "..." c2 out;
        ()
  in
  str_pretty ")" c2 out;
  let () =
    match ty_is_unit (self : fun_decl).signature.output with
    | false ->
        str_pretty " -> " c2 out;
        ty_pretty (self : fun_decl).signature.output c2 out;
        ()
    | _ -> ()
  in
  generic_params_pretty_where (self : fun_decl).generics c2 out;
  (fun x74 c12 out11 -> ()) () c2 out;
  body_pretty (self : fun_decl).body c2 out;
  ();
  ()

and pp_fun_decl (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl) : unit =
  fun_decl_pretty x env fmt

and fun_decl_id_pretty : fun_decl_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_id_pretty (IdFun self) c out;
  ();
  ()

and pp_fun_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : fun_decl_id) :
    unit =
  fun_decl_id_pretty x env fmt

and fun_decl_ref_pretty : fun_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  fun_decl_id_pretty (self : fun_decl_ref).id c out;
  generic_args_pretty (self : fun_decl_ref).generics c out;
  ();
  ()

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
  let has_params =
    match
      (fun xs ->
        match xs with
        | [] -> true
        | _ -> false)
        ((fun x2 -> x2) ((fun x1 -> x1) self.binder_regions))
    with
    | false -> true
    | _ ->
        not
          ((fun xs1 ->
             match xs1 with
             | [] -> true
             | _ -> false)
             (self : _ region_binder).outlives)
  in
  let () =
    match (x : fun_sig).is_unsafe with
    | false -> ()
    | _ ->
        str_pretty "unsafe " c1 out;
        ()
  in
  let () =
    match rustc_extern_abi_is_rust abi with
    | false ->
        str_pretty "extern \"" c1 out;
        rustc_extern_abi_pretty abi c1 out;
        str_pretty "\" " c1 out;
        ()
    | _ -> ()
  in
  str_pretty "fn" c1 out;
  let () =
    match has_params with
    | false -> ()
    | _ ->
        str_pretty "<" c1 out;
        region_binder_pretty_params self c1 out;
        (fun x3 c2 out1 -> ()) () c1 out;
        str_pretty ">" c1 out;
        ()
  in
  str_pretty "(" c1 out;
  (fmt_ctx_list ty_pretty) c1 out ", " inputs;
  let () =
    match x.is_variadic with
    | false -> ()
    | _ ->
        let () =
          match
            (fun xs2 ->
              match xs2 with
              | [] -> true
              | _ -> false)
              inputs
          with
          | false ->
              str_pretty ", " c1 out;
              ()
          | _ -> ()
        in
        str_pretty "..." c1 out;
        ()
  in
  str_pretty ")" c1 out;
  let x4 =
    match ty_is_unit output with
    | false ->
        str_pretty " -> " c1 out;
        ty_pretty output c1 out;
        ();
        ()
    | _ ->
        ();
        ()
  in
  x4

and pp_region_binder_fun_sig (env : fmt_ctx) (fmt : Format.formatter)
    (x : fun_sig region_binder) : unit =
  region_binder_fun_sig_pretty x env fmt

and region_binder_trait_decl_ref_pretty :
    trait_decl_ref region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  (region_binder_pretty_as_for trait_decl_ref_pretty) self c out;
  ()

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
      pp x c out;
      ();
      ()
  | RecGroup x1 ->
      str_pretty "Rec: " c out;
      (fmt_ctx_list pp) c out ", " x1;
      ();
      ()

and generic_args_pretty : generic_args -> fmt_ctx -> output -> unit =
 fun self c out ->
  let () =
    match generic_args_has_explicits self with
    | false -> ()
    | _ ->
        str_pretty "<" c out;
        generic_args_pretty_explicits self c out;
        (fun x c1 out1 -> ()) () c out;
        str_pretty ">" c out;
        ()
  in
  match generic_args_has_implicits self with
  | false ->
      ();
      ()
  | _ ->
      str_pretty "[" c out;
      (fmt_ctx_list poly_trait_ref_pretty) c out ", " self.trait_refs;
      str_pretty "]" c out;
      ();
      ()

and pp_generic_args (env : fmt_ctx) (fmt : Format.formatter) (x : generic_args)
    : unit =
  generic_args_pretty x env fmt

and region_args_pretty : region_args -> fmt_ctx -> output -> unit =
 fun self c out ->
  match
    (fun xs ->
      match xs with
      | [] -> true
      | _ -> false)
      ((fun x1 -> x1) ((fun x -> x) (self : region_args).regions))
  with
  | false ->
      str_pretty "<" c out;
      (fmt_ctx_list region_pretty) c out ", " (self : region_args).regions;
      str_pretty ">" c out;
      ();
      ()
  | _ ->
      ();
      ()

and pp_region_args (env : fmt_ctx) (fmt : Format.formatter) (x : region_args) :
    unit =
  region_args_pretty x env fmt

and gexpr_body_llbc_block_pretty :
    Generated_LlbcAst.block gexpr_body -> fmt_ctx -> output -> unit =
 fun self c out ->
  gexpr_body_pretty_with self c out (fun x1 x2 x3 ->
      let c1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x1
      in
      str_pretty "\n" c1 out1;
      llbc_block_pretty
        (match (x1, x2, x3) with
        | x0, x1, x2 -> x2)
        c1 out1;
      ();
      ());
  ()

and pp_gexpr_body_llbc_block (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.block gexpr_body) : unit =
  gexpr_body_llbc_block_pretty x env fmt

and gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty :
    Generated_UllbcAst.block list gexpr_body -> fmt_ctx -> output -> unit =
 fun self c out ->
  gexpr_body_pretty_with self c out (fun x1 x2 x3 ->
      fmt_ctx_join_with
        (match (x1, x2, x3) with
        | x0, x1, x2 -> x0)
        (match (x1, x2, x3) with
        | x0, x1, x2 -> x1)
        ((let module I = IdxPrims (Generated_UllbcAst.BlockId) in
         I.index_slice_slice_iter_enumerated)
           ((fun x5 -> x5)
              ((fun x4 -> x4)
                 (match (x1, x2, x3) with
                 | x0, x1, x2 -> x2))))
        ""
        (fun x7 x8 x9 ->
          let c1 =
            match (x7, x8, x9) with
            | x0, x1, x2 -> x0
          in
          let out1 =
            match (x7, x8, x9) with
            | x0, x1, x2 -> x1
          in
          let x10 =
            match (x7, x8, x9) with
            | x0, x1, x2 -> x2
          in
          let block =
            match x10 with
            | x0, x1 -> x1
          in
          let kind =
            match (block : Generated_UllbcAst.block).kind with
            | Regular -> ""
            | Cleanup -> " (cleanup)"
            | Terminate -> " (terminate)"
          in
          str_pretty "\n" c1 out1;
          fmt_ctx_newline c1 out1;
          str_pretty "bb" c1 out1;
          usize_pretty
            (ullbc_block_id_index
               (match x10 with
               | x0, x1 -> x0))
            c1 out1;
          str_pretty kind c1 out1;
          str_pretty ": {" c1 out1;
          ullbc_block_pretty block (fmt_ctx_increase_indent c1) out1;
          fmt_ctx_newline c1 out1;
          str_pretty "}" c1 out1;
          ();
          ());
      ();
      ());
  ()

and pp_gexpr_body_index_vec_ullbc_block_id_ullbc_block (env : fmt_ctx)
    (fmt : Format.formatter) (x : Generated_UllbcAst.block list gexpr_body) :
    unit =
  gexpr_body_index_vec_ullbc_block_id_ullbc_block_pretty x env fmt

and global_decl_pretty : global_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_meta_item_intro (self : global_decl).item_meta c out
    (fun x1 x2 ->
      let c1 =
        match (x1, x2) with
        | x0, x1 -> x0
      in
      let out1 =
        match (x1, x2) with
        | x0, x1 -> x1
      in
      let x3 = self.global_kind in
      match x3 with
      | Static (is_mut, is_safe, is_thread_local) ->
          let () =
            match is_safe with
            | false ->
                str_pretty "unsafe " c1 out1;
                ()
            | _ -> ()
          in
          let () =
            match is_thread_local with
            | false ->
                str_pretty "static" c1 out1;
                ()
            | _ ->
                str_pretty "thread_local" c1 out1;
                ()
          in
          let x4 =
            match is_mut with
            | false ->
                ();
                ()
            | _ ->
                str_pretty " mut" c1 out1;
                ();
                ()
          in
          x4
      | NamedConst ->
          str_pretty "const" c1 out1;
          ();
          ()
      | AnonConst ->
          str_pretty "const" c1 out1;
          ();
          ()
      | VTableGlobal ->
          str_pretty "vtable" c1 out1;
          ();
          ())
    (IdGlobal (self : global_decl).def_id);
  let c2 = fmt_ctx_set_generics c (self : global_decl).generics in
  generic_params_pretty_bracketed (self : global_decl).generics c2 out;
  (fun x5 c3 out2 -> ()) () c2 out;
  str_pretty ": " c2 out;
  ty_pretty (self : global_decl).ty c2 out;
  generic_params_pretty_where (self : global_decl).generics c2 out;
  (fun x6 c4 out3 -> ()) () c2 out;
  let () =
    match generic_params_has_predicates (self : global_decl).generics with
    | false -> ()
    | _ ->
        fmt_ctx_newline c2 out;
        ()
  in
  str_pretty " = " c2 out;
  constant_expr_pretty (self : global_decl).value c2 out;
  let () =
    match ty_is_unit (constant_expr_ty (self : global_decl).ptr_metadata) with
    | false ->
        str_pretty " with_metadata(" c2 out;
        constant_expr_pretty (self : global_decl).ptr_metadata c2 out;
        str_pretty ")" c2 out;
        ()
    | _ -> ()
  in
  let x7 =
    match fmt_ctx_include_layouts c2 with
    | false ->
        ();
        ()
    | _ ->
        fmt_ctx_newline c2 out;
        str_pretty "// size: " c2 out;
        size_pretty (self : global_decl).size c2 out;
        str_pretty ", align: " c2 out;
        size_pretty (self : global_decl).align c2 out;
        ();
        ()
  in
  x7

and pp_global_decl (env : fmt_ctx) (fmt : Format.formatter) (x : global_decl) :
    unit =
  global_decl_pretty x env fmt

and global_decl_id_pretty : global_decl_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_id_pretty (IdGlobal self) c out;
  ();
  ()

and pp_global_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_id) : unit =
  global_decl_id_pretty x env fmt

and global_decl_ref_pretty : global_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  global_decl_id_pretty (self : global_decl_ref).id c out;
  generic_args_pretty (self : global_decl_ref).generics c out;
  ();
  ()

and pp_global_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_decl_ref) : unit =
  global_decl_ref_pretty x env fmt

and impl_elem_pretty : impl_elem -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "{" c out;
  let x1 =
    match self with
    | ImplElemTy x ->
        let bound_ty = x in
        ty_pretty (bound_ty : _ binder).binder_value
          (fmt_ctx_set_generics c bound_ty.binder_params)
          out;
        ();
        ()
    | ImplElemTrait (impl_id, impl_trait, is_negative) ->
        let impl_trait1 = impl_trait in
        let c1 =
          fmt_ctx_set_generics c ((fun x2 -> x2) impl_trait1).binder_params
        in
        let x4 =
          trait_decl_ref_split_self
            ((fun x3 -> x3) impl_trait1 : _ binder).binder_value
        in
        let self_ty =
          match x4 with
          | x0, x1 -> x0
        in
        let impl_trait2 =
          match x4 with
          | x0, x1 -> x1
        in
        let negative =
          match is_negative with
          | false -> ""
          | _ -> "!"
        in
        let x6 =
          match self_ty with
          | None ->
              str_pretty "impl " c1 out;
              str_pretty negative c1 out;
              trait_decl_ref_pretty impl_trait2 c1 out;
              ();
              ()
          | Some x5 ->
              str_pretty "impl " c1 out;
              str_pretty negative c1 out;
              trait_decl_ref_pretty impl_trait2 c1 out;
              str_pretty " for " c1 out;
              ty_pretty x5 c1 out;
              ();
              ()
        in
        x6
  in
  (fun x7 c2 out1 -> ()) x1 c out;
  str_pretty "}" c out;
  ();
  ()

and pp_impl_elem (env : fmt_ctx) (fmt : Format.formatter) (x : impl_elem) : unit
    =
  impl_elem_pretty x env fmt

and int_ty_pretty : int_ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x =
    match self with
    | Isize -> "isize"
    | I8 -> "i8"
    | I16 -> "i16"
    | I32 -> "i32"
    | I64 -> "i64"
    | I128 -> "i128"
  in
  str_pretty x c out;
  ();
  ()

and pp_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : int_ty) : unit =
  int_ty_pretty x env fmt

and u_int_ty_pretty : u_int_ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x =
    match self with
    | Usize -> "usize"
    | U8 -> "u8"
    | U16 -> "u16"
    | U32 -> "u32"
    | U64 -> "u64"
    | U128 -> "u128"
  in
  str_pretty x c out;
  ();
  ()

and pp_u_int_ty (env : fmt_ctx) (fmt : Format.formatter) (x : u_int_ty) : unit =
  u_int_ty_pretty x env fmt

and integer_type_pretty : integer_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Signed x ->
      int_ty_pretty x c out;
      ();
      ()
  | Unsigned x1 ->
      u_int_ty_pretty x1 c out;
      ();
      ()

and pp_integer_type (env : fmt_ctx) (fmt : Format.formatter) (x : integer_type)
    : unit =
  integer_type_pretty x env fmt

and inhabited_predicate_pretty :
    inhabited_predicate -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = inhabited_predicate_kind self in
  match x with
  | InhabitedPredicateTrue ->
      str_pretty "true" c out;
      ();
      ()
  | InhabitedPredicateFalse ->
      str_pretty "false" c out;
      ();
      ()
  | InhabitedPredicateConstIsZero x1 ->
      constant_expr_pretty x1 c out;
      str_pretty " == 0" c out;
      ();
      ()
  | InhabitedPredicateGenericType x2 ->
      str_pretty "if_inhabited(" c out;
      ty_pretty x2 c out;
      str_pretty ")" c out;
      ();
      ()
  | InhabitedPredicateAnd x3 ->
      str_pretty "(" c out;
      (fmt_ctx_list inhabited_predicate_pretty) c out " && " x3;
      str_pretty ")" c out;
      ();
      ()
  | InhabitedPredicateOr x4 ->
      str_pretty "(" c out;
      (fmt_ctx_list inhabited_predicate_pretty) c out " || " x4;
      str_pretty ")" c out;
      ();
      ()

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
  let x = self.discriminator in
  let x2 =
    match x with
    | None ->
        str_pretty "none" c out;
        ();
        ()
    | Some x1 ->
        discriminator_pretty x1 c out;
        ();
        ()
  in
  (fun x3 c1 out1 -> ()) x2 c out;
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
       ((fun x5 -> x5) ((fun x4 -> x4) self.variant_layouts)))
    ""
    (fun x7 x8 x9 ->
      let c2 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x0
      in
      let out2 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x1
      in
      let x10 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x2
      in
      let variant_id =
        match x10 with
        | x0, x1 -> x0
      in
      let layout =
        match x10 with
        | x0, x1 -> x1
      in
      fmt_ctx_newline c2 out2;
      fmt_ctx_current_variant_name c2 out2 variant_id;
      (fun x11 c3 out3 -> ()) () c2 out2;
      str_pretty ": " c2 out2;
      let x13 =
        match layout with
        | None ->
            str_pretty "none" c2 out2;
            ();
            ()
        | Some x12 ->
            variant_layout_pretty_variant x12 c2 out2 variant_id;
            ()
      in
      (fun x14 c4 out4 -> ()) x13 c2 out2;
      str_pretty "," c2 out2;
      ();
      ());
  fmt_ctx_newline c out;
  str_pretty "]," c out;
  let x15 = self.union_chunks in
  let () =
    match x15 with
    | Some x16 ->
        fmt_ctx_newline c out;
        str_pretty "union chunks: [" c out;
        fmt_ctx_join_with c out x16 ", " (fun x18 x19 x20 ->
            let c5 =
              match (x18, x19, x20) with
              | x0, x1, x2 -> x0
            in
            let out5 =
              match (x18, x19, x20) with
              | x0, x1, x2 -> x1
            in
            let x21 =
              match (x18, x19, x20) with
              | x0, x1, x2 -> x2
            in
            let offset =
              match x21 with
              | x0, x1 -> x0
            in
            u64_pretty offset c5 out5;
            str_pretty ".." c5 out5;
            u64_pretty
              (offset
              +
              match x21 with
              | x0, x1 -> x1)
              c5 out5;
            ();
            ());
        str_pretty "]," c out;
        ()
    | _ -> ()
  in
  fmt_ctx_newline c out;
  repr_options_pretty self.repr c out;
  str_pretty "," c out;
  ();
  ()

and pp_layout (env : fmt_ctx) (fmt : Format.formatter) (x : layout) : unit =
  layout_pretty x env fmt

and scalar_type_pretty : scalar_type -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | TInteger x ->
      integer_type_pretty x c out;
      ();
      ()
  | TFloat x1 ->
      float_type_pretty x1 c out;
      ();
      ()
  | TBool ->
      str_pretty "bool" c out;
      ();
      ()
  | TChar ->
      str_pretty "char" c out;
      ();
      ()

and pp_scalar_type (env : fmt_ctx) (fmt : Format.formatter) (x : scalar_type) :
    unit =
  scalar_type_pretty x env fmt

and local_id_pretty : local_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = fmt_ctx_local_name c self in
  match x with
  | None ->
      str_pretty "_" c out;
      usize_pretty (local_id_index self) c out;
      ();
      ()
  | Some x1 ->
      str_pretty x1 c out;
      ();
      ()

and pp_local_id (env : fmt_ctx) (fmt : Format.formatter) (x : local_id) : unit =
  local_id_pretty x env fmt

and metadata_value_pretty : metadata_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x =
    match self with
    | LayoutValueDynSize -> "dyn_size"
    | LayoutValueDynAlign -> "dyn_align"
    | LayoutValueSliceLength -> "slice_length"
  in
  str_pretty x c out;
  ();
  ()

and pp_metadata_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : metadata_value) : unit =
  metadata_value_pretty x env fmt

and name_pretty : name -> fmt_ctx -> output -> unit =
 fun self c out ->
  (fmt_ctx_list path_elem_pretty)
    (fmt_ctx_no_generics c) out "::"
    ((fun x -> x) self);
  ();
  ()

and pp_name (env : fmt_ctx) (fmt : Format.formatter) (x : name) : unit =
  name_pretty x env fmt

and nullop_pretty : nullop -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x =
    match self with
    | UbChecks -> "ub_checks"
    | OverflowChecks -> "overflow_checks"
    | ContractChecks -> "contract_checks"
  in
  str_pretty x c out;
  ();
  ()

and pp_nullop (env : fmt_ctx) (fmt : Format.formatter) (x : nullop) : unit =
  nullop_pretty x env fmt

and operand_pretty : operand -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Copy (x, x1) ->
      str_pretty "copy " c out;
      place_pretty x c out;
      ();
      ()
  | Read x2 ->
      str_pretty "read " c out;
      place_pretty x2 c out;
      ();
      ()
  | Move x3 ->
      str_pretty "move " c out;
      place_pretty x3 c out;
      ();
      ()
  | Constant x4 ->
      str_pretty "const " c out;
      constant_expr_pretty x4 c out;
      ();
      ()

and pp_operand (env : fmt_ctx) (fmt : Format.formatter) (x : operand) : unit =
  operand_pretty x env fmt

and offset_expr_pretty : offset_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x1 =
    match (self : offset_expr).chosen with
    | None ->
        str_pretty "?" c out;
        ();
        ()
    | Some x ->
        u64_pretty x c out;
        ();
        ()
  in
  (fun x2 c1 out1 -> ()) x1 c out;
  let x3 = (self : offset_expr).guarantee in
  match x3 with
  | Some x4 ->
      str_pretty " (guaranteed: " c out;
      offset_guarantee_pretty x4 c out;
      str_pretty ")" c out;
      ();
      ()
  | _ ->
      ();
      ()

and pp_offset_expr (env : fmt_ctx) (fmt : Format.formatter) (x : offset_expr) :
    unit =
  offset_expr_pretty x env fmt

and offset_guarantee_pretty : offset_guarantee -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | AtOffset x ->
      size_expr_pretty x c out;
      ();
      ()
  | GuaranteedAlignment x1 ->
      str_pretty "aligned(" c out;
      size_expr_pretty x1 c out;
      str_pretty ")" c out;
      ();
      ()
  | ReprCField x2 -> (
      match x2 with
      | PredecessorField x3 ->
          str_pretty "repr_c_after(" c out;
          field_id_pretty x3 c out;
          str_pretty ")" c out;
          ();
          ()
      | PredecessorTag ->
          str_pretty "repr_c_after_tag" c out;
          ();
          ())

and pp_offset_guarantee (env : fmt_ctx) (fmt : Format.formatter)
    (x : offset_guarantee) : unit =
  offset_guarantee_pretty x env fmt

and outlives_pred_pretty : outlives_pred -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x =
    match self with
    | x0, x1 -> x0
  in
  let x2 =
    match x with
    | RLlo x1 ->
        ty_pretty x1 c out;
        ();
        ()
    | _ ->
        region_pretty x c out;
        ();
        ()
  in
  (fun x3 c1 out1 -> ()) x2 c out;
  str_pretty ": " c out;
  region_pretty
    (match self with
    | x0, x1 -> x1)
    c out;
  ();
  ()

and pp_outlives_pred (env : fmt_ctx) (fmt : Format.formatter)
    (x : outlives_pred) : unit =
  outlives_pred_pretty x env fmt

and path_elem_pretty : path_elem -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | PeIdent (x, x1) ->
      let d = x1 in
      ustr_pretty x c out;
      let x7 =
        match disambiguator_is_zero d with
        | false ->
            str_pretty "#" c out;
            disambiguator_pretty d c out;
            ();
            ()
        | _ ->
            ();
            ()
      in
      x7
  | PeImpl x2 ->
      let impl_elem = x2 in
      let x8 =
        match impl_elem with
        | ImplElemTrait (impl_id, impl_trait, is_negative) ->
            let x9 = trait_impl_short_name c impl_id in
            let x11 =
              match x9 with
              | Some x10 ->
                  name_pretty x10 c out;
                  ();
                  ()
              | _ ->
                  impl_elem_pretty impl_elem c out;
                  ();
                  ()
            in
            x11
        | _ ->
            impl_elem_pretty impl_elem c out;
            ();
            ()
      in
      x8
  | PeInstantiated x3 ->
      let binder = x3 in
      let c1 = fmt_ctx_push_anonymized_params c binder.binder_params in
      str_pretty "<" c1 out;
      generic_args_pretty_explicits (binder : _ binder).binder_value c1 out;
      (fun x12 c2 out1 -> ()) () c1 out;
      str_pretty ">" c1 out;
      ();
      ()
  | PeTarget x4 ->
      string_pretty x4 c out;
      ();
      ()
  | PeBuiltin (x5, x6) -> (
      match x5 with
      | PeTuple x13 ->
          let n = x13 in
          str_pretty "(" c out;
          (fmt_ctx_list str_pretty) c out ", "
            ((fun x14 n1 -> List.init n1 (fun _ -> x14)) "_" n);
          let () =
            match n = 1 with
            | false -> ()
            | _ ->
                str_pretty "," c out;
                ()
          in
          str_pretty ")" c out;
          ();
          ()
      | _ ->
          let elem = x5 in
          let d1 = x6 in
          let () =
            match builtin_path_elem_is_rust_name elem with
            | false ->
                str_pretty "{" c out;
                ()
            | _ -> ()
          in
          str_pretty (builtin_path_elem_ident elem) c out;
          let () =
            match disambiguator_is_zero d1 with
            | false ->
                str_pretty "#" c out;
                disambiguator_pretty d1 c out;
                ()
            | _ -> ()
          in
          let x15 =
            match builtin_path_elem_is_rust_name elem with
            | false ->
                str_pretty "}" c out;
                ();
                ()
            | _ ->
                ();
                ()
          in
          x15)

and pp_path_elem (env : fmt_ctx) (fmt : Format.formatter) (x : path_elem) : unit
    =
  path_elem_pretty x env fmt

and place_pretty : place -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = (self : place).kind in
  match x with
  | PlaceLocal x1 ->
      local_id_pretty x1 c out;
      ();
      ()
  | PlaceProjection (x2, x3) ->
      let x5 = (x2, x3) in
      let subplace =
        match x5 with
        | x0, x1 -> x0
      in
      let projection =
        match x5 with
        | x0, x1 -> x1
      in
      let x8 =
        match projection with
        | Deref ->
            str_pretty "(*" c out;
            place_pretty subplace c out;
            str_pretty ")" c out;
            ();
            ()
        | Field (x6, x7) ->
            (field_projection place_pretty)
              c out subplace (place_ty subplace) x6 x7;
            ()
        | PtrMetadata ->
            place_pretty subplace c out;
            str_pretty ".metadata" c out;
            ();
            ()
        | ProjIndex (offset, from_end) ->
            let x9 =
              match from_end with
              | false ->
                  place_pretty subplace c out;
                  str_pretty "[" c out;
                  operand_pretty offset c out;
                  str_pretty "]" c out;
                  ();
                  ()
              | _ ->
                  place_pretty subplace c out;
                  str_pretty "[-" c out;
                  operand_pretty offset c out;
                  str_pretty "]" c out;
                  ();
                  ()
            in
            x9
        | Subslice (from, to1, from_end1) ->
            let x10 =
              match from_end1 with
              | false ->
                  place_pretty subplace c out;
                  str_pretty "[" c out;
                  operand_pretty from c out;
                  str_pretty ".." c out;
                  operand_pretty to1 c out;
                  str_pretty "]" c out;
                  ();
                  ()
              | _ ->
                  place_pretty subplace c out;
                  str_pretty "[" c out;
                  operand_pretty from c out;
                  str_pretty "..-" c out;
                  operand_pretty to1 c out;
                  str_pretty "]" c out;
                  ();
                  ()
            in
            x10
        | Offset (bytes, in_bounds, ty, ty_is_sized) ->
            let method1 =
              match in_bounds with
              | false -> "wrapping_offset"
              | _ -> "offset"
            in
            place_pretty subplace c out;
            str_pretty "." c out;
            str_pretty method1 c out;
            str_pretty "!(" c out;
            operand_pretty bytes c out;
            str_pretty ")" c out;
            ();
            ()
      in
      x8
  | PlaceGlobal x4 ->
      global_decl_ref_pretty x4 c out;
      ();
      ()

and pp_place (env : fmt_ctx) (fmt : Format.formatter) (x : place) : unit =
  place_pretty x env fmt

and global_place_pretty : global_place -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = self.global_place_kind in
  match x with
  | GlobalPlaceGlobal x1 ->
      global_provenance_pretty x1 c out;
      ();
      ()
  | GlobalPlaceValue x2 ->
      constant_expr_pretty x2 c out;
      ();
      ()
  | GlobalPlaceProjection (x3, x4) ->
      let subplace = x3 in
      let projection = x4 in
      let x8 =
        match projection with
        | CProjField (x5, x6) ->
            (field_projection global_place_pretty)
              c out subplace subplace.global_place_ty x5 x6;
            ()
        | CProjIndex x7 ->
            global_place_pretty subplace c out;
            str_pretty "[" c out;
            integer_value_pretty x7 c out;
            str_pretty "]" c out;
            ();
            ()
        | CProjSubslice (from, to1) ->
            global_place_pretty subplace c out;
            str_pretty "[" c out;
            integer_value_pretty from c out;
            str_pretty ".." c out;
            integer_value_pretty to1 c out;
            str_pretty "]" c out;
            ();
            ()
        | CProjOffset (count, ty, in_bounds, pointee_is_sized) ->
            let count1 = count in
            let ty1 = ty in
            let method1 =
              match in_bounds with
              | false -> "wrapping_offset"
              | _ -> "offset"
            in
            let x10 =
              match ty1 with
              | None ->
                  global_place_pretty subplace c out;
                  str_pretty "." c out;
                  str_pretty method1 c out;
                  str_pretty "!(" c out;
                  integer_value_pretty count1 c out;
                  str_pretty ")" c out;
                  ();
                  ()
              | Some x9 ->
                  global_place_pretty subplace c out;
                  str_pretty "." c out;
                  str_pretty method1 c out;
                  str_pretty "!(" c out;
                  integer_value_pretty count1 c out;
                  str_pretty " * size_of::<" c out;
                  ty_pretty x9 c out;
                  str_pretty ">())" c out;
                  ();
                  ()
            in
            x10
      in
      x8

and pp_global_place (env : fmt_ctx) (fmt : Format.formatter) (x : global_place)
    : unit =
  global_place_pretty x env fmt

and poly_trait_ref_pretty : poly_trait_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  (region_binder_pretty_as_for trait_ref_pretty) self c out;
  ()

and pp_poly_trait_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : poly_trait_ref) : unit =
  poly_trait_ref_pretty x env fmt

and attribute_pretty : attribute -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | AttrOpaque ->
      str_pretty "#[charon::opaque]" c out;
      ();
      ()
  | AttrExclude ->
      str_pretty "#[charon::exclude]" c out;
      ();
      ()
  | AttrRename x ->
      str_pretty "#[charon::rename(\"" c out;
      string_pretty x c out;
      str_pretty "\")]" c out;
      ();
      ()
  | AttrVariantsPrefix x1 ->
      str_pretty "#[charon::variants_prefix(\"" c out;
      string_pretty x1 c out;
      str_pretty "\")]" c out;
      ();
      ()
  | AttrVariantsSuffix x2 ->
      str_pretty "#[charon::variants_suffix(\"" c out;
      string_pretty x2 c out;
      str_pretty "\")]" c out;
      ();
      ()
  | AttrTransparent ->
      str_pretty "#[charon::transparent]" c out;
      ();
      ()
  | AttrIsContract (kind, target) ->
      str_pretty "#[charon::contract(kind = " c out;
      fmt_ctx_quoted c out (fun x7 x8 ->
          string_pretty kind
            (match (x7, x8) with
            | x0, x1 -> x0)
            (match (x7, x8) with
            | x0, x1 -> x1);
          ();
          ());
      (fun x9 c1 out1 -> ()) () c out;
      str_pretty ", for = " c out;
      fmt_ctx_quoted c out (fun x11 x12 ->
          maybe_assoc_item_id_pretty target
            (match (x11, x12) with
            | x0, x1 -> x0)
            (match (x11, x12) with
            | x0, x1 -> x1);
          ();
          ());
      (fun x13 c2 out2 -> ()) () c out;
      str_pretty ")]" c out;
      ();
      ()
  | AttrHasContract (kind1, contract) ->
      str_pretty "#[charon::has_contract(kind = " c out;
      fmt_ctx_quoted c out (fun x15 x16 ->
          string_pretty kind1
            (match (x15, x16) with
            | x0, x1 -> x0)
            (match (x15, x16) with
            | x0, x1 -> x1);
          ();
          ());
      (fun x17 c3 out3 -> ()) () c out;
      str_pretty ", contract = " c out;
      item_id_pretty (IdFun contract) c out;
      str_pretty ")]" c out;
      ();
      ()
  | AttrDocComment x3 ->
      fmt_ctx_join_with c out
        ((List.mapi (fun i x19 -> (i, x19))) (str_lines ((fun x18 -> x18) x3)))
        ""
        (fun x21 x22 x23 ->
          let c4 =
            match (x21, x22, x23) with
            | x0, x1, x2 -> x0
          in
          let out4 =
            match (x21, x22, x23) with
            | x0, x1, x2 -> x1
          in
          let x24 =
            match (x21, x22, x23) with
            | x0, x1, x2 -> x2
          in
          let () =
            match
              (match x24 with
              | x0, x1 -> x0)
              > 0
            with
            | false -> ()
            | _ ->
                fmt_ctx_newline c4 out4;
                ()
          in
          str_pretty "///" c4 out4;
          str_pretty
            (match x24 with
            | x0, x1 -> x1)
            c4 out4;
          ();
          ());
      ();
      ()
  | AttrBuiltin x4 ->
      str_pretty "#[" c out;
      rustc_attribute_kind_pretty x4 c out;
      str_pretty "]" c out;
      ();
      ()
  | AttrUnknown x5 ->
      str_pretty "#[" c out;
      raw_attribute_pretty x5 c out;
      str_pretty "]" c out;
      ();
      ()

and pp_attribute (env : fmt_ctx) (fmt : Format.formatter) (x : attribute) : unit
    =
  attribute_pretty x env fmt

and rustc_attribute_kind_pretty :
    rustc_attribute_kind -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | RustcAttributeKindAutomaticallyDerived ->
      str_pretty "automatically_derived" c out;
      ();
      ()
  | RustcAttributeKindCold ->
      str_pretty "cold" c out;
      ();
      ()
  | RustcAttributeKindDeprecated (deprecation, span, is_inner) ->
      let deprecation1 = deprecation in
      let x11 =
        match deprecation1.since with
        | RustcDeprecatedSinceUnspecified -> true
        | RustcDeprecatedSinceErr -> true
        | _ -> false
      in
      let has_since = not x11 in
      let has_note =
        (fun o ->
          match o with
          | Some _ -> true
          | _ -> false)
          deprecation1.note
      in
      str_pretty "deprecated" c out;
      let x12 =
        match has_since with
        | false ->
            let x13 =
              match has_note with
              | false ->
                  ();
                  ()
              | _ ->
                  str_pretty "(" c out;
                  let () =
                    match has_since with
                    | false -> ()
                    | _ ->
                        str_pretty "since = \"" c out;
                        ()
                  in
                  let x14 = deprecation1.since in
                  let x17 =
                    match x14 with
                    | RustcDeprecatedSinceRustcVersion x15 ->
                        let v = x15 in
                        let x18 = v.major in
                        u16_pretty x18 c out;
                        str_pretty "." c out;
                        let x19 = v.minor in
                        u16_pretty x19 c out;
                        str_pretty "." c out;
                        let x20 = v.patch in
                        u16_pretty x20 c out;
                        ();
                        ()
                    | RustcDeprecatedSinceFuture ->
                        str_pretty "future" c out;
                        ();
                        ()
                    | RustcDeprecatedSinceNonStandard x16 ->
                        let since = x16 in
                        ustr_pretty since c out;
                        ();
                        ()
                    | RustcDeprecatedSinceUnspecified ->
                        ();
                        ()
                    | RustcDeprecatedSinceErr ->
                        ();
                        ()
                  in
                  (fun x21 c1 out1 -> ()) x17 c out;
                  let () =
                    match has_since with
                    | false -> ()
                    | _ ->
                        str_pretty "\"" c out;
                        ()
                  in
                  let () =
                    match has_since with
                    | false -> ()
                    | _ ->
                        let () =
                          match has_note with
                          | false -> ()
                          | _ ->
                              str_pretty ", " c out;
                              ()
                        in
                        ()
                  in
                  let x22 = deprecation1.note in
                  let () =
                    match x22 with
                    | Some x23 ->
                        let note = x23 in
                        str_pretty "note = \"" c out;
                        let x24 = (note : rustc_ident).name in
                        ustr_pretty x24 c out;
                        str_pretty "\"" c out;
                        ()
                    | _ -> ()
                  in
                  str_pretty ")" c out;
                  ();
                  ()
            in
            x13
        | _ ->
            str_pretty "(" c out;
            let () =
              match has_since with
              | false -> ()
              | _ ->
                  str_pretty "since = \"" c out;
                  ()
            in
            let x25 = deprecation1.since in
            let x28 =
              match x25 with
              | RustcDeprecatedSinceRustcVersion x26 ->
                  let v1 = x26 in
                  let x29 = v1.major in
                  u16_pretty x29 c out;
                  str_pretty "." c out;
                  let x30 = v1.minor in
                  u16_pretty x30 c out;
                  str_pretty "." c out;
                  let x31 = v1.patch in
                  u16_pretty x31 c out;
                  ();
                  ()
              | RustcDeprecatedSinceFuture ->
                  str_pretty "future" c out;
                  ();
                  ()
              | RustcDeprecatedSinceNonStandard x27 ->
                  let since1 = x27 in
                  ustr_pretty since1 c out;
                  ();
                  ()
              | RustcDeprecatedSinceUnspecified ->
                  ();
                  ()
              | RustcDeprecatedSinceErr ->
                  ();
                  ()
            in
            (fun x32 c2 out2 -> ()) x28 c out;
            let () =
              match has_since with
              | false -> ()
              | _ ->
                  str_pretty "\"" c out;
                  ()
            in
            let () =
              match has_since with
              | false -> ()
              | _ ->
                  let () =
                    match has_note with
                    | false -> ()
                    | _ ->
                        str_pretty ", " c out;
                        ()
                  in
                  ()
            in
            let x33 = deprecation1.note in
            let () =
              match x33 with
              | Some x34 ->
                  let note1 = x34 in
                  str_pretty "note = \"" c out;
                  let x35 = (note1 : rustc_ident).name in
                  ustr_pretty x35 c out;
                  str_pretty "\"" c out;
                  ()
              | _ -> ()
            in
            str_pretty ")" c out;
            ();
            ()
      in
      x12
  | RustcAttributeKindExportName (name, span1) ->
      str_pretty "export_name = \"" c out;
      ustr_pretty name c out;
      str_pretty "\"" c out;
      ();
      ()
  | RustcAttributeKindFundamental ->
      str_pretty "fundamental" c out;
      ();
      ()
  | RustcAttributeKindIgnore (span2, reason) ->
      let reason2 = reason in
      str_pretty "ignore" c out;
      let x37 =
        match reason2 with
        | Some x36 ->
            str_pretty " = \"" c out;
            ustr_pretty x36 c out;
            str_pretty "\"" c out;
            ();
            ()
        | _ ->
            ();
            ()
      in
      x37
  | RustcAttributeKindInline (x, x1) ->
      let x38 =
        match x with
        | RustcInlineAttrNone -> "inline"
        | RustcInlineAttrHint -> "inline(hint)"
        | RustcInlineAttrAlways -> "inline(always)"
        | RustcInlineAttrNever -> "inline(never)"
        | RustcInlineAttrForce (attr_span1, reason3) -> "rustc_force_inline"
      in
      str_pretty x38 c out;
      ();
      ()
  | RustcAttributeKindLinkSection name1 ->
      str_pretty "link_section = \"" c out;
      ustr_pretty name1 c out;
      str_pretty "\"" c out;
      ();
      ()
  | RustcAttributeKindLinkage (x2, x3) ->
      let linkage =
        match x2 with
        | RustcLinkageAvailableExternally -> "available_externally"
        | RustcLinkageExternalWeak -> "extern_weak"
        | RustcLinkageExternal -> "external"
        | RustcLinkageInternal -> "internal"
        | RustcLinkageLinkOnceAny -> "linkonce"
        | RustcLinkageLinkOnceODR -> "linkonce_odr"
        | RustcLinkageWeakAny -> "weak"
        | RustcLinkageWeakODR -> "weak_odr"
      in
      str_pretty "linkage = \"" c out;
      str_pretty linkage c out;
      str_pretty "\"" c out;
      ();
      ()
  | RustcAttributeKindMayDangle x4 ->
      str_pretty "may_dangle" c out;
      ();
      ()
  | RustcAttributeKindNaked x5 ->
      str_pretty "naked" c out;
      ();
      ()
  | RustcAttributeKindNoLink ->
      str_pretty "no_link" c out;
      ();
      ()
  | RustcAttributeKindNoMangle x6 ->
      str_pretty "no_mangle" c out;
      ();
      ()
  | RustcAttributeKindNonExhaustive x7 ->
      str_pretty "non_exhaustive" c out;
      ();
      ()
  | RustcAttributeKindOptimize (x8, x9) ->
      let x39 =
        match x8 with
        | RustcOptimizeAttrDefault -> "optimize(default)"
        | RustcOptimizeAttrDoNotOptimize -> "optimize(none)"
        | RustcOptimizeAttrSpeed -> "optimize(speed)"
        | RustcOptimizeAttrSize -> "optimize(size)"
      in
      str_pretty x39 c out;
      ();
      ()
  | RustcAttributeKindRustcAlign (align, span3) ->
      str_pretty "rustc_align(" c out;
      u64_pretty align c out;
      str_pretty ")" c out;
      ();
      ()
  | RustcAttributeKindRustcAllocator ->
      str_pretty "rustc_allocator" c out;
      ();
      ()
  | RustcAttributeKindRustcAllocatorZeroed ->
      str_pretty "rustc_allocator_zeroed" c out;
      ();
      ()
  | RustcAttributeKindRustcAllocatorZeroedVariant name2 ->
      str_pretty "rustc_allocator_zeroed_variant = \"" c out;
      ustr_pretty name2 c out;
      str_pretty "\"" c out;
      ();
      ()
  | RustcAttributeKindRustcDeallocator ->
      str_pretty "rustc_deallocator" c out;
      ();
      ()
  | RustcAttributeKindRustcIntrinsic llvm ->
      let llvm1 = llvm in
      str_pretty "rustc_intrinsic" c out;
      let x41 =
        match llvm1 with
        | Some x40 ->
            str_pretty "(llvm = \"" c out;
            ustr_pretty x40 c out;
            str_pretty "\")" c out;
            ();
            ()
        | _ ->
            ();
            ()
      in
      x41
  | RustcAttributeKindRustcNoWritable ->
      str_pretty "rustc_no_writable" c out;
      ();
      ()
  | RustcAttributeKindRustcNonnullOptimizationGuaranteed ->
      str_pretty "rustc_nonnull_optimization_guaranteed" c out;
      ();
      ()
  | RustcAttributeKindRustcReallocator ->
      str_pretty "rustc_reallocator" c out;
      ();
      ()
  | RustcAttributeKindRustcTestEntrypointMarker ->
      str_pretty "test" c out;
      ();
      ()
  | RustcAttributeKindShouldPanic reason1 ->
      let reason4 = reason1 in
      str_pretty "should_panic" c out;
      let x43 =
        match reason4 with
        | Some x42 ->
            str_pretty "(expected = \"" c out;
            ustr_pretty x42 c out;
            str_pretty "\")" c out;
            ();
            ()
        | _ ->
            ();
            ()
      in
      x43
  | RustcAttributeKindTargetFeature (features, attr_span, was_forced) ->
      let key =
        match was_forced with
        | false -> "enable"
        | _ -> "force"
      in
      str_pretty "target_feature(" c out;
      str_pretty key c out;
      str_pretty " = \"" c out;
      fmt_ctx_join_with c out features "," (fun x45 x46 x47 ->
          ustr_pretty
            (match
               match (x45, x46, x47) with
               | x0, x1, x2 -> x2
             with
            | x0, x1 -> x0)
            (match (x45, x46, x47) with
            | x0, x1, x2 -> x0)
            (match (x45, x46, x47) with
            | x0, x1, x2 -> x1);
          ();
          ());
      str_pretty "\")" c out;
      ();
      ()
  | RustcAttributeKindTrackCaller x10 ->
      str_pretty "track_caller" c out;
      ();
      ()

and pp_rustc_attribute_kind (env : fmt_ctx) (fmt : Format.formatter)
    (x : rustc_attribute_kind) : unit =
  rustc_attribute_kind_pretty x env fmt

and raw_attribute_pretty : raw_attribute -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.path c out;
  let x = (self : raw_attribute).args in
  match x with
  | Some x1 ->
      str_pretty "(" c out;
      string_pretty x1 c out;
      str_pretty ")" c out;
      ();
      ()
  | _ ->
      ();
      ()

and pp_raw_attribute (env : fmt_ctx) (fmt : Format.formatter)
    (x : raw_attribute) : unit =
  raw_attribute_pretty x env fmt

and byte_pretty : byte -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Uninit ->
      str_pretty "--" c out;
      ();
      ()
  | Value x ->
      string_pretty (hex_byte x) c out;
      ();
      ()
  | Provenance x1 ->
      let frag = x1 in
      let offset = integer_value_to_bits frag.offset in
      str_pretty "&" c out;
      global_provenance_pretty frag.provenance c out;
      let () =
        match offset <> Z.of_string "0" with
        | false -> ()
        | _ ->
            str_pretty "+" c out;
            u128_pretty offset c out;
            ()
      in
      str_pretty "[" c out;
      u8_pretty (frag : pointer_fragment).index c out;
      str_pretty "]" c out;
      ();
      ()

and pp_byte (env : fmt_ctx) (fmt : Format.formatter) (x : byte) : unit =
  byte_pretty x env fmt

and global_provenance_pretty : global_provenance -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | ProvGlobal x ->
      global_decl_ref_pretty x c out;
      ();
      ()
  | ProvFunction (x1, x2) ->
      fn_ptr_pretty x1 c out;
      ();
      ()
  | ProvTypeId x3 ->
      str_pretty "TypeId(" c out;
      ty_pretty x3 c out;
      str_pretty ")" c out;
      ();
      ()

and pp_global_provenance (env : fmt_ctx) (fmt : Format.formatter)
    (x : global_provenance) : unit =
  global_provenance_pretty x env fmt

and constant_expr_pretty : constant_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = constant_expr_kind self in
  match x with
  | CBool x1 ->
      bool_pretty x1 c out;
      ();
      ()
  | CInteger x2 ->
      integer_value_pretty x2 c out;
      ();
      ()
  | CChar x3 ->
      str_pretty "'" c out;
      string_pretty (escape_char x3) c out;
      str_pretty "'" c out;
      ();
      ()
  | CFloat x4 ->
      float_value_pretty x4 c out;
      ();
      ()
  | CAdt (x5, x6) ->
      let variant_id = x5 in
      let values = x6 in
      let ty_ref = option_unwrap (ty_as_adt (constant_expr_ty self)) in
      let x38 =
        match type_decl_ref_is_tuple ty_ref with
        | false ->
            let x40 =
              match variant_id with
              | None ->
                  type_decl_id_pretty (ty_ref : type_decl_ref).id c out;
                  ();
                  ()
              | Some x39 ->
                  fmt_ctx_enum_variant c out (ty_ref : type_decl_ref).id x39;
                  ()
            in
            (fun x41 c1 out1 -> ()) x40 c out;
            str_pretty " { " c out;
            fmt_ctx_join_with c out
              ((let module I = IdxPrims (FieldId) in
               I.index_slice_slice_iter_enumerated)
                 ((fun x43 -> x43) ((fun x42 -> x42) values)))
              ", "
              (fun x45 x46 x47 ->
                let c2 =
                  match (x45, x46, x47) with
                  | x0, x1, x2 -> x0
                in
                let out2 =
                  match (x45, x46, x47) with
                  | x0, x1, x2 -> x1
                in
                let x48 =
                  match (x45, x46, x47) with
                  | x0, x1, x2 -> x2
                in
                fmt_ctx_field_name c2 out2 (ty_ref : type_decl_ref).id
                  variant_id
                  (match x48 with
                  | x0, x1 -> x0);
                (fun x49 c3 out3 -> ()) () c2 out2;
                str_pretty ": " c2 out2;
                constant_expr_pretty
                  (match x48 with
                  | x0, x1 -> x1)
                  c2 out2;
                ();
                ());
            str_pretty " }" c out;
            ();
            ()
        | _ ->
            str_pretty "(" c out;
            (fmt_ctx_list constant_expr_pretty) c out ", " values;
            let () =
              match
                List.length ((fun x51 -> x51) ((fun x50 -> x50) values)) = 1
              with
              | false -> ()
              | _ ->
                  str_pretty "," c out;
                  ()
            in
            str_pretty ")" c out;
            ();
            ()
      in
      x38
  | CArray x7 ->
      str_pretty "[" c out;
      (fmt_ctx_list constant_expr_pretty) c out ", " x7;
      str_pretty "]" c out;
      ();
      ()
  | CRef (x8, x9) ->
      let cv = x8 in
      let meta = x9 in
      let x53 =
        match meta with
        | None ->
            str_pretty "&" c out;
            global_place_pretty cv c out;
            ();
            ()
        | Some x52 ->
            str_pretty "&" c out;
            global_place_pretty cv c out;
            str_pretty " with_metadata(" c out;
            unsizing_metadata_pretty x52 c out;
            str_pretty ")" c out;
            ();
            ()
      in
      x53
  | CPtr (x10, x11, x12) ->
      let cv1 = x11 in
      let meta1 = x12 in
      let rk =
        match x10 with
        | RMut -> "&raw mut"
        | RShared -> "&raw const"
      in
      let x55 =
        match meta1 with
        | None ->
            str_pretty rk c out;
            str_pretty " " c out;
            global_place_pretty cv1 c out;
            ();
            ()
        | Some x54 ->
            str_pretty rk c out;
            str_pretty " " c out;
            global_place_pretty cv1 c out;
            str_pretty " with_metadata(" c out;
            unsizing_metadata_pretty x54 c out;
            str_pretty ")" c out;
            ();
            ()
      in
      x55
  | CStr x13 ->
      str_pretty "\"" c out;
      string_pretty (escape_str ((fun x56 -> x56) x13)) c out;
      str_pretty "\"" c out;
      ();
      ()
  | CByteStr x14 ->
      str_pretty "[" c out;
      (fmt_ctx_list u8_pretty) c out ", " x14;
      str_pretty "]" c out;
      ();
      ()
  | CFnDef x15 ->
      fn_ptr_pretty x15 c out;
      ();
      ()
  | CFnPtr x16 ->
      str_pretty "fnptr(" c out;
      fn_ptr_pretty x16 c out;
      str_pretty ")" c out;
      ();
      ()
  | CCast (x17, x18) ->
      cast_kind_pretty x18 c out;
      str_pretty "(" c out;
      constant_expr_pretty x17 c out;
      str_pretty ")" c out;
      ();
      ()
  | CPtrNoProvenance x19 ->
      str_pretty "no-provenance " c out;
      u128_pretty x19 c out;
      ();
      ()
  | CExternSymbol x20 ->
      str_pretty "&raw const <extern:" c out;
      string_pretty x20 c out;
      str_pretty ">" c out;
      ();
      ()
  | CTypeId x21 ->
      str_pretty "TypeId(" c out;
      ty_pretty x21 c out;
      str_pretty ")" c out;
      ();
      ()
  | CRawMemory x22 ->
      str_pretty "RawMemory(" c out;
      (fmt_ctx_list byte_pretty) c out ", " x22;
      str_pretty ")" c out;
      ();
      ()
  | CVar x23 ->
      de_bruijn_var_const_generic_var_id_pretty x23 c out;
      ();
      ()
  | CGlobal x24 ->
      global_decl_ref_pretty x24 c out;
      ();
      ()
  | CCall (x25, x26) ->
      fn_ptr_pretty x25 c out;
      str_pretty "(" c out;
      (fmt_ctx_list constant_expr_pretty) c out ", " x26;
      str_pretty ")" c out;
      ();
      ()
  | CTraitConst (x27, x28) ->
      let trait_ref = x27 in
      trait_ref_pretty trait_ref c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_const_name c out (trait_ref_trait_id trait_ref) x28;
      (fun x57 c4 out4 -> ()) () c out;
      ();
      ()
  | CVTableRef x29 ->
      str_pretty "&vtable_of(" c out;
      poly_trait_ref_pretty x29 c out;
      str_pretty ")" c out;
      ();
      ()
  | CDiscriminant (x30, x31) ->
      str_pretty "discriminant_of(" c out;
      fmt_ctx_enum_variant c out (x30 : type_decl_ref).id x31;
      (fun x58 c5 out5 -> ()) () c out;
      str_pretty ")" c out;
      ();
      ()
  | CRepeat (value, count, value_is_sized) ->
      str_pretty "[" c out;
      constant_expr_pretty value c out;
      str_pretty "; " c out;
      constant_expr_pretty count c out;
      str_pretty "]" c out;
      ();
      ()
  | CSizeOf x32 ->
      str_pretty "size_of::<" c out;
      ty_pretty x32 c out;
      str_pretty ">()" c out;
      ();
      ()
  | CAlignOf x33 ->
      str_pretty "align_of::<" c out;
      ty_pretty x33 c out;
      str_pretty ">()" c out;
      ();
      ()
  | COffsetOf (x34, x35, x36) ->
      let ty = x34 in
      let variant = x35 in
      str_pretty "offset_of(" c out;
      type_decl_ref_pretty ty c out;
      str_pretty "." c out;
      let () =
        match variant with
        | Some x59 ->
            fmt_ctx_enum_variant_name c out (ty : type_decl_ref).id x59;
            (fun x60 c6 out6 -> ()) () c out;
            str_pretty "." c out;
            ()
        | _ -> ()
      in
      fmt_ctx_field_name c out (ty : type_decl_ref).id variant x36;
      (fun x61 c7 out7 -> ()) () c out;
      str_pretty ")" c out;
      ();
      ()
  | COpaque x37 ->
      str_pretty "Opaque(" c out;
      string_pretty x37 c out;
      str_pretty ")" c out;
      ();
      ()

and pp_constant_expr (env : fmt_ctx) (fmt : Format.formatter)
    (x : constant_expr) : unit =
  constant_expr_pretty x env fmt

and repr_options_pretty : repr_options -> fmt_ctx -> output -> unit =
 fun self c out ->
  let algorithm =
    match self.repr_algo with
    | Rust -> "Rust"
    | C -> "C"
    | Simd -> "simd"
  in
  str_pretty "repr(" c out;
  str_pretty algorithm c out;
  let x = self.align_modif in
  let () =
    match x with
    | Some x1 ->
        let modifier = x1 in
        let x4 =
          match modifier with
          | Align x2 ->
              str_pretty ", align(" c out;
              u64_pretty x2 c out;
              str_pretty ")" c out;
              ();
              ()
          | Pack x3 ->
              str_pretty ", packed(" c out;
              u64_pretty x3 c out;
              str_pretty ")" c out;
              ();
              ()
        in
        (fun x5 c1 out1 -> ()) x4 c out;
        ()
    | _ -> ()
  in
  let () =
    match self.transparent with
    | false -> ()
    | _ ->
        str_pretty ", transparent" c out;
        ()
  in
  let () =
    match self.explicit_discr_type with
    | Some x6 ->
        str_pretty ", discriminant " c out;
        integer_type_pretty x6 c out;
        ()
    | _ -> ()
  in
  str_pretty ")" c out;
  ();
  ()

and pp_repr_options (env : fmt_ctx) (fmt : Format.formatter) (x : repr_options)
    : unit =
  repr_options_pretty x env fmt

and size_pretty : size -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = (self : size).chosen in
  let x2 =
    match x with
    | None ->
        str_pretty "?" c out;
        ();
        ()
    | Some x1 ->
        size_expr_pretty x1 c out;
        ();
        ()
  in
  (fun x3 c1 out1 -> ()) x2 c out;
  let x4 = (self : size).guarantee in
  match x4 with
  | Some x5 ->
      str_pretty " (guaranteed: " c out;
      size_expr_pretty x5 c out;
      str_pretty ")" c out;
      ();
      ()
  | _ ->
      ();
      ()

and pp_size (env : fmt_ctx) (fmt : Format.formatter) (x : size) : unit =
  size_pretty x env fmt

and size_expr_pretty : size_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = size_expr_kind self in
  match x with
  | SizeExprConstant x1 ->
      constant_expr_pretty x1 c out;
      ();
      ()
  | SizeExprFromMetadata x2 ->
      metadata_value_pretty x2 c out;
      ();
      ()
  | SizeExprMax x3 ->
      str_pretty "max(" c out;
      (fmt_ctx_list size_expr_pretty) c out ", " x3;
      str_pretty ")" c out;
      ();
      ()
  | SizeExprMin x4 ->
      str_pretty "min(" c out;
      (fmt_ctx_list size_expr_pretty) c out ", " x4;
      str_pretty ")" c out;
      ();
      ()
  | SizeExprPlus (x5, x6) ->
      str_pretty "(" c out;
      size_expr_pretty x5 c out;
      str_pretty " + " c out;
      size_expr_pretty x6 c out;
      str_pretty ")" c out;
      ();
      ()
  | SizeExprScale (x7, x8) ->
      str_pretty "(" c out;
      size_expr_pretty x7 c out;
      str_pretty " * " c out;
      constant_expr_pretty x8 c out;
      str_pretty ")" c out;
      ();
      ()
  | SizeExprAtLeast x9 ->
      str_pretty "at_least(" c out;
      size_expr_pretty x9 c out;
      str_pretty ")" c out;
      ();
      ()
  | SizeExprAlignTo (base, target_align) ->
      str_pretty "align_to(" c out;
      size_expr_pretty base c out;
      str_pretty ", " c out;
      size_expr_pretty target_align c out;
      str_pretty ")" c out;
      ();
      ()
  | SizeExprIfInhabited (ty, then_size, else_size) ->
      str_pretty "if_inhabited(" c out;
      ty_pretty ty c out;
      str_pretty ", " c out;
      size_expr_pretty then_size c out;
      str_pretty ", " c out;
      size_expr_pretty else_size c out;
      str_pretty ")" c out;
      ();
      ()

and pp_size_expr (env : fmt_ctx) (fmt : Format.formatter) (x : size_expr) : unit
    =
  size_expr_pretty x env fmt

and region_pretty : region -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | RVar x ->
      de_bruijn_var_region_id_pretty x c out;
      ();
      ()
  | RLlo x1 ->
      str_pretty "'llo<" c out;
      ty_pretty x1 c out;
      str_pretty ">" c out;
      ();
      ()
  | RIntersection (x2, x3) ->
      let regions = (x2, x3) in
      str_pretty "(" c out;
      region_pretty
        (match regions with
        | x0, x1 -> x0)
        c out;
      str_pretty " ∩ " c out;
      region_pretty
        (match regions with
        | x0, x1 -> x1)
        c out;
      str_pretty ")" c out;
      ();
      ()
  | RStatic ->
      str_pretty "'static" c out;
      ();
      ()
  | RBody x4 ->
      str_pretty "'" c out;
      region_id_pretty x4 c out;
      ();
      ()
  | RErased ->
      str_pretty "'_" c out;
      ();
      ()

and pp_region (env : fmt_ctx) (fmt : Format.formatter) (x : region) : unit =
  region_pretty x env fmt

and region_param_pretty : region_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  let depth = fmt_ctx_binder_depth c in
  let () =
    match lifetime_mutability_is_mutable self.mutability with
    | false -> ()
    | _ ->
        str_pretty "mut " c out;
        ()
  in
  let x = (self : region_param).name in
  let x2 =
    match x with
    | None ->
        str_pretty "'_" c out;
        region_id_pretty (self : region_param).index c out;
        let x3 =
          match depth >= 2 with
          | false ->
              ();
              ()
          | _ ->
              str_pretty "_" c out;
              usize_pretty (depth - 1) c out;
              ();
              ()
        in
        x3
    | Some x1 ->
        string_pretty x1 c out;
        ();
        ()
  in
  (fun x4 c1 out1 -> ()) x2 c out;
  ();
  ()

and pp_region_param (env : fmt_ctx) (fmt : Format.formatter) (x : region_param)
    : unit =
  region_param_pretty x env fmt

and rvalue_pretty : rvalue -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Use (x, x1) ->
      let () =
        match x1 with
        | NoRetag ->
            str_pretty "noretag " c out;
            ()
        | _ -> ()
      in
      operand_pretty x c out;
      ();
      ()
  | RvRef (place, kind, ptr_metadata) ->
      let ptr_metadata2 = ptr_metadata in
      let borrow_kind =
        match kind with
        | BShared -> "&"
        | BMut -> "&mut "
        | BTwoPhaseMut -> "&two-phase-mut "
        | BShallow -> "&shallow "
        | BUniqueImmutable -> "&uniq "
      in
      str_pretty borrow_kind c out;
      place_pretty place c out;
      let x11 =
        match ty_is_unit (operand_ty ptr_metadata2) with
        | false ->
            str_pretty " with_metadata(" c out;
            operand_pretty ptr_metadata2 c out;
            str_pretty ")" c out;
            ();
            ()
        | _ ->
            ();
            ()
      in
      x11
  | RawPtr (place1, kind1, ptr_metadata1) ->
      let ptr_metadata3 = ptr_metadata1 in
      let ptr_kind =
        match kind1 with
        | RMut -> "&raw mut "
        | RShared -> "&raw const "
      in
      str_pretty ptr_kind c out;
      place_pretty place1 c out;
      let x12 =
        match ty_is_unit (operand_ty ptr_metadata3) with
        | false ->
            str_pretty " with_metadata(" c out;
            operand_pretty ptr_metadata3 c out;
            str_pretty ")" c out;
            ();
            ()
        | _ ->
            ();
            ()
      in
      x12
  | BinaryOp (x2, x3, x4) ->
      operand_pretty x3 c out;
      str_pretty " " c out;
      binop_pretty x2 c out;
      str_pretty " " c out;
      operand_pretty x4 c out;
      ();
      ()
  | UnaryOp (x5, x6) ->
      unop_pretty x5 c out;
      str_pretty "(" c out;
      operand_pretty x6 c out;
      str_pretty ")" c out;
      ();
      ()
  | NullaryOp x7 ->
      nullop_pretty x7 c out;
      ();
      ()
  | Discriminant x8 ->
      str_pretty "@discriminant(" c out;
      place_pretty x8 c out;
      str_pretty ")" c out;
      ();
      ()
  | Aggregate (x9, x10) ->
      let kind2 = x9 in
      let ops = x10 in
      let x21 =
        match kind2 with
        | AggregatedAdt (x13, x14, x15) ->
            let ty_ref = x13 in
            let variant_id = x14 in
            let x22 =
              match type_decl_ref_is_tuple ty_ref with
              | false ->
                  let x24 =
                    match variant_id with
                    | None ->
                        type_decl_id_pretty (ty_ref : type_decl_ref).id c out;
                        ();
                        ()
                    | Some x23 ->
                        fmt_ctx_enum_variant c out (ty_ref : type_decl_ref).id
                          x23;
                        ()
                  in
                  (fun x25 c1 out1 -> ()) x24 c out;
                  str_pretty " { " c out;
                  fmt_ctx_join_with c out
                    ((List.mapi (fun i x28 -> (i, x28)))
                       ((fun x27 -> x27) ((fun x26 -> x26) ops)))
                    ", "
                    (fun x30 x31 x32 ->
                      let c2 =
                        match (x30, x31, x32) with
                        | x0, x1, x2 -> x0
                      in
                      let out2 =
                        match (x30, x31, x32) with
                        | x0, x1, x2 -> x1
                      in
                      let x33 =
                        match (x30, x31, x32) with
                        | x0, x1, x2 -> x2
                      in
                      fmt_ctx_field_name c2 out2 (ty_ref : type_decl_ref).id
                        variant_id
                        (option_unwrap_or x15
                           (field_id_new
                              (match x33 with
                              | x0, x1 -> x0)));
                      (fun x34 c3 out3 -> ()) () c2 out2;
                      str_pretty ": " c2 out2;
                      operand_pretty
                        (match x33 with
                        | x0, x1 -> x1)
                        c2 out2;
                      ();
                      ());
                  str_pretty " }" c out;
                  ();
                  ()
              | _ ->
                  str_pretty "(" c out;
                  (fmt_ctx_list operand_pretty) c out ", " ops;
                  let () =
                    match List.length ops = 1 with
                    | false -> ()
                    | _ ->
                        str_pretty "," c out;
                        ()
                  in
                  str_pretty ")" c out;
                  ();
                  ()
            in
            x22
        | AggregatedArray (x16, x17, x18) ->
            str_pretty "[" c out;
            (fmt_ctx_list operand_pretty) c out ", " ops;
            str_pretty "]" c out;
            ();
            ()
        | AggregatedRawPtr (x19, x20) ->
            let mutability =
              match x20 with
              | RMut -> "mut "
              | RShared -> "const"
            in
            str_pretty "*" c out;
            str_pretty mutability c out;
            str_pretty " (" c out;
            (fmt_ctx_list operand_pretty) c out ", " ops;
            str_pretty ")" c out;
            ();
            ()
      in
      x21
  | Repeat (operand, count, elem_is_copy, elem_is_sized) ->
      str_pretty "[" c out;
      operand_pretty operand c out;
      str_pretty "; " c out;
      constant_expr_pretty count c out;
      str_pretty "]" c out;
      ();
      ()

and pp_rvalue (env : fmt_ctx) (fmt : Format.formatter) (x : rvalue) : unit =
  rvalue_pretty x env fmt

and integer_value_pretty : integer_value -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | UnsignedInteger (x, x1) ->
      u128_pretty x1 c out;
      u_int_ty_pretty x c out;
      ();
      ()
  | SignedInteger (x2, x3) ->
      i128_pretty x3 c out;
      int_ty_pretty x2 c out;
      ();
      ()

and pp_integer_value (env : fmt_ctx) (fmt : Format.formatter)
    (x : integer_value) : unit =
  integer_value_pretty x env fmt

and place_type_constraint_pretty :
    place_type_constraint -> fmt_ctx -> output -> unit =
 fun self c out ->
  let relation =
    match (self : place_type_constraint).variance with
    | Covariant -> ":<"
    | Invariant -> ":="
    | Contravariant -> ":>"
    | Bivariant -> failwith "unreachable"
    | VaUnknown -> failwith "unreachable"
  in
  place_pretty self.place c out;
  str_pretty " " c out;
  str_pretty relation c out;
  str_pretty " " c out;
  ty_pretty (self : place_type_constraint).ty c out;
  ();
  ()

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
      str_pretty ")" c out;
      ();
      ()
  | SetType x1 ->
      str_pretty "set " c out;
      place_type_constraint_pretty x1 c out;
      ();
      ()
  | SetOutlives x2 ->
      str_pretty "set " c out;
      outlives_pred_pretty x2 c out;
      ();
      ()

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
        let c1 =
          match (x1, x2, x3) with
          | x0, x1, x2 -> x0
        in
        let out1 =
          match (x1, x2, x3) with
          | x0, x1, x2 -> x1
        in
        fmt_ctx_newline c1 out1;
        str_pretty "// " c1 out1;
        string_pretty
          (match (x1, x2, x3) with
          | x0, x1, x2 -> x2)
          c1 out1;
        ();
        ());
    fmt_ctx_newline c out;
    safety_comment c out self;
    (fun x4 c2 out2 -> ()) () c out;
    let x5 = (self : Generated_UllbcAst.statement).kind in
    let x14 =
      match x5 with
      | Assign (x6, x7) ->
          place_pretty x6 c out;
          str_pretty " = " c out;
          rvalue_pretty x7 c out;
          ();
          ()
      | SetDiscriminant (x8, x9) ->
          str_pretty "@discriminant(" c out;
          place_pretty x8 c out;
          str_pretty ") = " c out;
          variant_id_pretty x9 c out;
          ();
          ()
      | StorageLive x10 ->
          str_pretty "storage_live(" c out;
          local_id_pretty x10 c out;
          str_pretty ")" c out;
          ();
          ()
      | StorageDead x11 ->
          str_pretty "storage_dead(" c out;
          local_id_pretty x11 c out;
          str_pretty ")" c out;
          ();
          ()
      | PlaceMention x12 ->
          str_pretty "_ = " c out;
          place_pretty x12 c out;
          ();
          ()
      | Borrowck x13 ->
          borrowck_statement_pretty x13 c out;
          ();
          ()
      | Assert (assert1, on_failure) ->
          let assert2 = assert1 in
          let on_failure1 = on_failure in
          assertion_pretty assert2 c out;
          str_pretty " else " c out;
          let x15 =
            match on_failure1 with
            | AbortPanic ->
                str_pretty "panic(" c out;
                call_pretty assert2.call c out;
                str_pretty ")" c out;
                ();
                ()
            | _ ->
                abort_kind_pretty on_failure1 c out;
                ();
                ()
          in
          (fun x16 c3 out3 -> ()) x15 c out;
          ();
          ()
      | Nop ->
          str_pretty "nop" c out;
          ();
          ()
    in
    (fun x17 c4 out4 -> ()) x14 c out;
    str_pretty ";" c out;
    ();
    ()
  in
  match fmt_ctx_hide_storage_statements c with
  | false -> k ()
  | _ -> (
      match
        ullbc_statement_kind_is_storage_live
          (self : Generated_UllbcAst.statement).kind
      with
      | false -> (
          match
            ullbc_statement_kind_is_storage_dead
              (self : Generated_UllbcAst.statement).kind
          with
          | false -> k ()
          | _ ->
              ();
              ())
      | _ ->
          ();
          ())

and pp_ullbc_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_UllbcAst.statement) : unit =
  ullbc_statement_pretty x env fmt

and llbc_statement_pretty :
    Generated_LlbcAst.statement -> fmt_ctx -> output -> unit =
 fun self c out ->
  match
    llbc_statement_kind_is_nop (self : Generated_LlbcAst.statement).kind
  with
  | false ->
      fmt_ctx_join_with c out
        (self : Generated_LlbcAst.statement).comments_before "" (fun x1 x2 x3 ->
          let c1 =
            match (x1, x2, x3) with
            | x0, x1, x2 -> x0
          in
          let out1 =
            match (x1, x2, x3) with
            | x0, x1, x2 -> x1
          in
          str_pretty "// " c1 out1;
          string_pretty
            (match (x1, x2, x3) with
            | x0, x1, x2 -> x2)
            c1 out1;
          fmt_ctx_newline c1 out1;
          ();
          ());
      safety_comment c out self;
      (fun x4 c2 out2 -> ()) () c out;
      let x5 = (self : Generated_LlbcAst.statement).kind in
      let x19 =
        match x5 with
        | Assign (x6, x7) ->
            place_pretty x6 c out;
            str_pretty " = " c out;
            rvalue_pretty x7 c out;
            ();
            ()
        | SetDiscriminant (x8, x9) ->
            str_pretty "@discriminant(" c out;
            place_pretty x8 c out;
            str_pretty ") = " c out;
            variant_id_pretty x9 c out;
            ();
            ()
        | StorageLive x10 ->
            str_pretty "storage_live(" c out;
            local_id_pretty x10 c out;
            str_pretty ")" c out;
            ();
            ()
        | StorageDead x11 ->
            str_pretty "storage_dead(" c out;
            local_id_pretty x11 c out;
            str_pretty ")" c out;
            ();
            ()
        | PlaceMention x12 ->
            str_pretty "_ = " c out;
            place_pretty x12 c out;
            ();
            ()
        | Borrowck x13 ->
            borrowck_statement_pretty x13 c out;
            ();
            ()
        | Drop (place, fn_ptr, kind, on_unwind) ->
            let kind1 =
              match kind with
              | Precise -> "drop"
              | Conditional -> "conditional_drop"
            in
            str_pretty kind1 c out;
            str_pretty "[" c out;
            fn_ptr_pretty fn_ptr c out;
            str_pretty "] " c out;
            place_pretty place c out;
            unwind_block c out on_unwind;
            (fun x20 c3 out3 -> ()) () c out;
            ();
            ()
        | DropEmptyBox (place1, on_unwind1) ->
            str_pretty "drop_empty_box " c out;
            place_pretty place1 c out;
            unwind_block c out on_unwind1;
            (fun x21 c4 out4 -> ()) () c out;
            ();
            ()
        | Assert (assert1, on_failure, on_unwind2) ->
            let assert2 = assert1 in
            let on_failure1 = on_failure in
            assertion_pretty assert2 c out;
            str_pretty " else " c out;
            let x22 =
              match on_failure1 with
              | AbortPanic ->
                  str_pretty "panic(" c out;
                  call_pretty assert2.call c out;
                  str_pretty ")" c out;
                  ();
                  ()
              | _ ->
                  abort_kind_pretty on_failure1 c out;
                  ();
                  ()
            in
            (fun x23 c5 out5 -> ()) x22 c out;
            unwind_block c out on_unwind2;
            (fun x24 c6 out6 -> ()) () c out;
            ();
            ()
        | InlineAsm (asm, fallthrough, labels, on_unwind3) ->
            let fallthrough1 = fallthrough in
            let labels1 = labels in
            inline_asm_pretty asm c out;
            let () =
              match
                (fun o ->
                  match o with
                  | Some _ -> true
                  | _ -> false)
                  fallthrough1
              with
              | false ->
                  let () =
                    match
                      (fun xs ->
                        match xs with
                        | [] -> true
                        | _ -> false)
                        ((fun x26 -> x26) ((fun x25 -> x25) labels1))
                    with
                    | false ->
                        str_pretty " {" c out;
                        let x27 = fmt_ctx_increase_indent c in
                        let () =
                          match fallthrough1 with
                          | Some x28 ->
                              let target = x28 in
                              fmt_ctx_newline x27 out;
                              str_pretty "fallthrough => {" x27 out;
                              let x29 = fmt_ctx_increase_indent x27 in
                              llbc_block_pretty target x29 out;
                              fmt_ctx_newline x27 out;
                              str_pretty "}" x27 out;
                              ()
                          | _ -> ()
                        in
                        let x31 = (fun x30 -> x30) labels1 in
                        let x33 = (fun x32 -> x32) x31 in
                        let x34 =
                          (let module I = IdxPrims (BranchId) in
                          I.index_slice_slice_iter_enumerated)
                            x33
                        in
                        let x40 =
                         fun x36 x37 x38 ->
                          let c7 =
                            match (x36, x37, x38) with
                            | x0, x1, x2 -> x0
                          in
                          let out7 =
                            match (x36, x37, x38) with
                            | x0, x1, x2 -> x1
                          in
                          let x39 =
                            match (x36, x37, x38) with
                            | x0, x1, x2 -> x2
                          in
                          fmt_ctx_newline c7 out7;
                          str_pretty "label " c7 out7;
                          usize_pretty
                            (branch_id_index
                               (match x39 with
                               | x0, x1 -> x0))
                            c7 out7;
                          str_pretty " => {" c7 out7;
                          llbc_block_pretty
                            (match x39 with
                            | x0, x1 -> x1)
                            (fmt_ctx_increase_indent c7)
                            out7;
                          fmt_ctx_newline c7 out7;
                          str_pretty "}" c7 out7;
                          ();
                          ()
                        in
                        fmt_ctx_join_with x27 out x34 "" x40;
                        fmt_ctx_newline c out;
                        str_pretty "}" c out;
                        ()
                    | _ -> ()
                  in
                  ()
              | _ ->
                  str_pretty " {" c out;
                  let x41 = fmt_ctx_increase_indent c in
                  let () =
                    match fallthrough1 with
                    | Some x42 ->
                        let target1 = x42 in
                        fmt_ctx_newline x41 out;
                        str_pretty "fallthrough => {" x41 out;
                        let x43 = fmt_ctx_increase_indent x41 in
                        llbc_block_pretty target1 x43 out;
                        fmt_ctx_newline x41 out;
                        str_pretty "}" x41 out;
                        ()
                    | _ -> ()
                  in
                  let x45 = (fun x44 -> x44) labels1 in
                  let x47 = (fun x46 -> x46) x45 in
                  let x48 =
                    (let module I = IdxPrims (BranchId) in
                    I.index_slice_slice_iter_enumerated)
                      x47
                  in
                  let x54 =
                   fun x50 x51 x52 ->
                    let c8 =
                      match (x50, x51, x52) with
                      | x0, x1, x2 -> x0
                    in
                    let out8 =
                      match (x50, x51, x52) with
                      | x0, x1, x2 -> x1
                    in
                    let x53 =
                      match (x50, x51, x52) with
                      | x0, x1, x2 -> x2
                    in
                    fmt_ctx_newline c8 out8;
                    str_pretty "label " c8 out8;
                    usize_pretty
                      (branch_id_index
                         (match x53 with
                         | x0, x1 -> x0))
                      c8 out8;
                    str_pretty " => {" c8 out8;
                    llbc_block_pretty
                      (match x53 with
                      | x0, x1 -> x1)
                      (fmt_ctx_increase_indent c8)
                      out8;
                    fmt_ctx_newline c8 out8;
                    str_pretty "}" c8 out8;
                    ();
                    ()
                  in
                  fmt_ctx_join_with x41 out x48 "" x54;
                  fmt_ctx_newline c out;
                  str_pretty "}" c out;
                  ()
            in
            unwind_block c out on_unwind3;
            (fun x55 c9 out9 -> ()) () c out;
            ();
            ()
        | Call (call, dest, on_unwind4) ->
            place_pretty dest c out;
            str_pretty " = " c out;
            call_pretty call c out;
            unwind_block c out on_unwind4;
            (fun x56 c10 out10 -> ()) () c out;
            ();
            ()
        | Switch (data, branches) ->
            let data1 = data in
            let branches1 = branches in
            let x57 = data1.scrutinee in
            let x60 =
              match x57 with
              | SwitchValue x58 ->
                  let discr = x58 in
                  let x61 = switch_data_as_if data1 in
                  let x63 =
                    match x61 with
                    | Some x62 ->
                        str_pretty "if " c out;
                        operand_pretty discr c out;
                        str_pretty " {" c out;
                        llbc_block_pretty
                          ((let module I = IdxPrims (BranchId) in
                           I.index_vec_index)
                             branches1
                             (match x62 with
                             | x0, x1 -> x0))
                          (fmt_ctx_increase_indent c)
                          out;
                        fmt_ctx_newline c out;
                        str_pretty "} else {" c out;
                        llbc_block_pretty
                          ((let module I = IdxPrims (BranchId) in
                           I.index_vec_index)
                             branches1
                             (match x62 with
                             | x0, x1 -> x1))
                          (fmt_ctx_increase_indent c)
                          out;
                        fmt_ctx_newline c out;
                        str_pretty "}" c out;
                        ();
                        ()
                    | _ ->
                        str_pretty "switch " c out;
                        operand_pretty x58 c out;
                        str_pretty " {" c out;
                        let c11 = fmt_ctx_increase_indent c in
                        switch_arms c11 out data1 branches1 (fun x65 x66 x67 ->
                            constant_expr_pretty
                              (match (x65, x66, x67) with
                              | x0, x1, x2 -> x2)
                              (match (x65, x66, x67) with
                              | x0, x1, x2 -> x0)
                              (match (x65, x66, x67) with
                              | x0, x1, x2 -> x1);
                            ();
                            ());
                        (fun x68 c12 out11 -> ()) () c11 out;
                        fmt_ctx_newline c out;
                        str_pretty "}" c out;
                        ();
                        ()
                  in
                  x63
              | SwitchDiscriminant x59 ->
                  str_pretty "match " c out;
                  place_pretty x59 c out;
                  str_pretty " {" c out;
                  let c13 = fmt_ctx_increase_indent c in
                  switch_arms c13 out data1 branches1 (fun x70 x71 x72 ->
                      constant_expr_format_as_match_pattern
                        (match (x70, x71, x72) with
                        | x0, x1, x2 -> x2)
                        (match (x70, x71, x72) with
                        | x0, x1, x2 -> x0)
                        (match (x70, x71, x72) with
                        | x0, x1, x2 -> x1);
                      ());
                  (fun x73 c14 out12 -> ()) () c13 out;
                  fmt_ctx_newline c out;
                  str_pretty "}" c out;
                  ();
                  ()
            in
            x60
        | Loop x14 ->
            str_pretty "loop {" c out;
            llbc_block_pretty x14 (fmt_ctx_increase_indent c) out;
            fmt_ctx_newline c out;
            str_pretty "}" c out;
            ();
            ()
        | Break x15 ->
            str_pretty "break " c out;
            usize_pretty x15 c out;
            ();
            ()
        | Continue x16 ->
            str_pretty "continue " c out;
            usize_pretty x16 c out;
            ();
            ()
        | Panic (call1, on_unwind5) ->
            str_pretty "panic(" c out;
            call_pretty call1 c out;
            str_pretty ")" c out;
            unwind_block c out on_unwind5;
            (fun x74 c15 out13 -> ()) () c out;
            ();
            ()
        | UnwindTerminate (x17, x18) ->
            abort_kind_pretty (AbortUnwindTerminate x17) c out;
            ();
            ()
        | UnwindResume ->
            str_pretty "unwind_continue" c out;
            ();
            ()
        | Return ->
            str_pretty "return" c out;
            ();
            ()
        | UndefinedBehavior ->
            abort_kind_pretty AbortUndefinedBehavior c out;
            ();
            ()
        | Nop -> failwith "unreachable"
      in
      (fun x75 c16 out14 -> ()) x19 c out;
      ();
      ()
  | _ ->
      fmt_ctx_join_with c out
        ((List.mapi (fun i x78 -> (i, x78)))
           ((fun x77 -> x77)
              ((fun x76 -> x76)
                 (self : Generated_LlbcAst.statement).comments_before)))
        ""
        (fun x80 x81 x82 ->
          let c17 =
            match (x80, x81, x82) with
            | x0, x1, x2 -> x0
          in
          let out15 =
            match (x80, x81, x82) with
            | x0, x1, x2 -> x1
          in
          let x83 =
            match (x80, x81, x82) with
            | x0, x1, x2 -> x2
          in
          let () =
            match
              (match x83 with
              | x0, x1 -> x0)
              > 0
            with
            | false -> ()
            | _ ->
                fmt_ctx_newline c17 out15;
                ()
          in
          str_pretty "// " c17 out15;
          string_pretty
            (match x83 with
            | x0, x1 -> x1)
            c17 out15;
          ();
          ());
      ();
      ()

and pp_llbc_statement (env : fmt_ctx) (fmt : Format.formatter)
    (x : Generated_LlbcAst.statement) : unit =
  llbc_statement_pretty x env fmt

and switch_scrutinee_pretty : switch_scrutinee -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | SwitchValue x ->
      operand_pretty x c out;
      ();
      ()
  | SwitchDiscriminant x1 ->
      place_pretty x1 c out;
      ();
      ()

and pp_switch_scrutinee (env : fmt_ctx) (fmt : Format.formatter)
    (x : switch_scrutinee) : unit =
  switch_scrutinee_pretty x env fmt

and terminator_pretty : terminator -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with c out (self : terminator).comments_before ""
    (fun x31 x32 x33 ->
      let c6 =
        match (x31, x32, x33) with
        | x0, x1, x2 -> x0
      in
      let out6 =
        match (x31, x32, x33) with
        | x0, x1, x2 -> x1
      in
      fmt_ctx_newline c6 out6;
      str_pretty "// " c6 out6;
      string_pretty
        (match (x31, x32, x33) with
        | x0, x1, x2 -> x2)
        c6 out6;
      ();
      ());
  fmt_ctx_newline c out;
  safety_comment c out self;
  (fun x34 c7 out7 -> ()) () c out;
  (fun x1 x2 ->
    let c1 =
      match (x1, x2) with
      | x0, x1 -> x0
    in
    let out1 =
      match (x1, x2) with
      | x0, x1 -> x1
    in
    let x3 = (self : terminator).kind in
    match x3 with
    | Goto target ->
        str_pretty "goto bb" c1 out1;
        ullbc_block_id_pretty target c1 out1;
        ();
        ()
    | Switch (data, branches) ->
        let data1 = data in
        let branches1 = branches in
        let x6 = switch_data_as_if data1 in
        let x8 =
          match x6 with
          | Some x7 ->
              str_pretty "if " c1 out1;
              switch_scrutinee_pretty data1.scrutinee c1 out1;
              str_pretty " -> bb" c1 out1;
              ullbc_block_id_pretty
                ((let module I = IdxPrims (BranchId) in
                 I.index_vec_index)
                   branches1
                   (match x7 with
                   | x0, x1 -> x0))
                c1 out1;
              str_pretty " else -> bb" c1 out1;
              ullbc_block_id_pretty
                ((let module I = IdxPrims (BranchId) in
                 I.index_vec_index)
                   branches1
                   (match x7 with
                   | x0, x1 -> x1))
                c1 out1;
              ();
              ()
          | _ ->
              let x9 = data1.scrutinee in
              let x12 =
                match x9 with
                | SwitchValue x10 ->
                    str_pretty "switch " c1 out1;
                    operand_pretty x10 c1 out1;
                    ();
                    ()
                | SwitchDiscriminant x11 ->
                    str_pretty "match " c1 out1;
                    place_pretty x11 c1 out1;
                    ();
                    ()
              in
              (fun x13 c2 out2 -> ()) x12 c1 out1;
              str_pretty " -> " c1 out1;
              fmt_ctx_join_with c1 out1 data1.branches ", " (fun x15 x16 x17 ->
                  let c3 =
                    match (x15, x16, x17) with
                    | x0, x1, x2 -> x0
                  in
                  let out3 =
                    match (x15, x16, x17) with
                    | x0, x1, x2 -> x1
                  in
                  let x18 =
                    match (x15, x16, x17) with
                    | x0, x1, x2 -> x2
                  in
                  constant_expr_format_as_match_pattern
                    (match x18 with
                    | x0, x1 -> x0)
                    c3 out3;
                  (fun x19 c4 out4 -> ()) () c3 out3;
                  str_pretty ": bb" c3 out3;
                  ullbc_block_id_pretty
                    ((let module I = IdxPrims (BranchId) in
                     I.index_vec_index)
                       branches1
                       (match x18 with
                       | x0, x1 -> x1))
                    c3 out3;
                  ();
                  ());
              let x21 =
                match data1.fallback with
                | Some x20 ->
                    let () =
                      match
                        (fun xs ->
                          match xs with
                          | [] -> true
                          | _ -> false)
                          data1.branches
                      with
                      | false ->
                          str_pretty ", " c1 out1;
                          ()
                      | _ -> ()
                    in
                    str_pretty "otherwise: bb" c1 out1;
                    ullbc_block_id_pretty
                      ((let module I = IdxPrims (BranchId) in
                       I.index_vec_index)
                         branches1 x20)
                      c1 out1;
                    ();
                    ()
                | _ ->
                    ();
                    ()
              in
              x21
        in
        x8
    | Call (call, dest, target1, on_unwind) ->
        place_pretty dest c1 out1;
        str_pretty " = " c1 out1;
        call_pretty call c1 out1;
        str_pretty " -> bb" c1 out1;
        ullbc_block_id_pretty target1 c1 out1;
        str_pretty " (unwind: bb" c1 out1;
        ullbc_block_id_pretty on_unwind c1 out1;
        str_pretty ")" c1 out1;
        ();
        ()
    | Drop (kind, place, fn_ptr, target2, on_unwind1) ->
        let kind1 =
          match kind with
          | Precise -> "drop"
          | Conditional -> "conditional_drop"
        in
        str_pretty kind1 c1 out1;
        str_pretty "[" c1 out1;
        fn_ptr_pretty fn_ptr c1 out1;
        str_pretty "] " c1 out1;
        place_pretty place c1 out1;
        str_pretty " -> bb" c1 out1;
        ullbc_block_id_pretty target2 c1 out1;
        str_pretty " (unwind: bb" c1 out1;
        ullbc_block_id_pretty on_unwind1 c1 out1;
        str_pretty ")" c1 out1;
        ();
        ()
    | DropEmptyBox (place1, target3, on_unwind2) ->
        str_pretty "drop_empty_box " c1 out1;
        place_pretty place1 c1 out1;
        str_pretty " -> bb" c1 out1;
        ullbc_block_id_pretty target3 c1 out1;
        str_pretty " (unwind: bb" c1 out1;
        ullbc_block_id_pretty on_unwind2 c1 out1;
        str_pretty ")" c1 out1;
        ();
        ()
    | InlineAsm (asm, fallthrough, labels, on_unwind3) ->
        let fallthrough1 = fallthrough in
        inline_asm_pretty asm c1 out1;
        str_pretty " -> " c1 out1;
        let () =
          match fallthrough1 with
          | Some x22 ->
              str_pretty "fallthrough: bb" c1 out1;
              ullbc_block_id_pretty x22 c1 out1;
              str_pretty ", " c1 out1;
              ()
          | _ -> ()
        in
        fmt_ctx_join_with c1 out1
          ((let module I = IdxPrims (BranchId) in
           I.index_slice_slice_iter_enumerated)
             ((fun x24 -> x24) ((fun x23 -> x23) labels)))
          ""
          (fun x26 x27 x28 ->
            let c5 =
              match (x26, x27, x28) with
              | x0, x1, x2 -> x0
            in
            let out5 =
              match (x26, x27, x28) with
              | x0, x1, x2 -> x1
            in
            let x29 =
              match (x26, x27, x28) with
              | x0, x1, x2 -> x2
            in
            str_pretty "label " c5 out5;
            usize_pretty
              (branch_id_index
                 (match x29 with
                 | x0, x1 -> x0))
              c5 out5;
            str_pretty ": bb" c5 out5;
            ullbc_block_id_pretty
              (match x29 with
              | x0, x1 -> x1)
              c5 out5;
            str_pretty ", " c5 out5;
            ();
            ());
        str_pretty "unwind: bb" c1 out1;
        ullbc_block_id_pretty on_unwind3 c1 out1;
        ();
        ()
    | TAssert (assert1, target4, on_unwind4) ->
        str_pretty "assert " c1 out1;
        assertion_pretty assert1 c1 out1;
        str_pretty " -> bb" c1 out1;
        ullbc_block_id_pretty target4 c1 out1;
        str_pretty " (unwind: bb" c1 out1;
        ullbc_block_id_pretty on_unwind4 c1 out1;
        str_pretty ")" c1 out1;
        ();
        ()
    | Panic (call1, on_unwind5) ->
        str_pretty "panic(" c1 out1;
        call_pretty call1 c1 out1;
        str_pretty ") -> (unwind: bb" c1 out1;
        ullbc_block_id_pretty on_unwind5 c1 out1;
        str_pretty ")" c1 out1;
        ();
        ()
    | UnwindTerminate (x4, x5) ->
        abort_kind_pretty (AbortUnwindTerminate x4) c1 out1;
        ();
        ()
    | UnwindResume ->
        str_pretty "unwind_continue" c1 out1;
        ();
        ()
    | Return ->
        str_pretty "return" c1 out1;
        ();
        ()
    | UndefinedBehavior ->
        abort_kind_pretty AbortUndefinedBehavior c1 out1;
        ();
        ())
    (match (c, out) with
    | x0, x1 -> x0)
    (match (c, out) with
    | x0, x1 -> x1);
  (fun x35 c8 out8 -> ()) () c out;
  ();
  ()

and pp_terminator (env : fmt_ctx) (fmt : Format.formatter) (x : terminator) :
    unit =
  terminator_pretty x env fmt

and trait_param_pretty : trait_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  let depth = fmt_ctx_binder_depth c in
  trait_clause_id_format_as_required self.clause_id c out;
  (fun x c1 out1 -> ()) () c out;
  let () =
    match depth > 1 with
    | false -> ()
    | _ ->
        str_pretty "_" c out;
        usize_pretty (depth - 1) c out;
        ()
  in
  str_pretty ": " c out;
  region_binder_trait_decl_ref_format_as_pred self.trait c out;
  (fun x1 c2 out2 -> ()) () c out;
  ();
  ()

and pp_trait_param (env : fmt_ctx) (fmt : Format.formatter) (x : trait_param) :
    unit =
  trait_param_pretty x env fmt

and trait_decl_pretty : trait_decl -> fmt_ctx -> output -> unit =
 fun self c out ->
  let c1 = fmt_ctx_set_generics c (self : trait_decl).generics in
  item_meta_item_intro (self : trait_decl).item_meta c1 out
    (fun x1 x2 ->
      let c2 =
        match (x1, x2) with
        | x0, x1 -> x0
      in
      let out1 =
        match (x1, x2) with
        | x0, x1 -> x1
      in
      let x3 = self.impl_restriction in
      let x5 =
        match x3 with
        | Unrestricted ->
            ();
            ()
        | Restricted x4 ->
            str_pretty "impl(in " c2 out1;
            name_pretty x4 c2 out1;
            str_pretty ") " c2 out1;
            ();
            ()
      in
      (fun x6 c3 out2 -> ()) x5 c2 out1;
      let () =
        match (self : trait_decl).is_unsafe with
        | false -> ()
        | _ ->
            str_pretty "unsafe " c2 out1;
            ()
      in
      let () =
        match self.is_auto with
        | false -> ()
        | _ ->
            str_pretty "auto " c2 out1;
            ()
      in
      str_pretty "trait" c2 out1;
      ();
      ())
    (IdTraitDecl (self : trait_decl).def_id);
  let any_item =
    match
      (fun xs ->
        match xs with
        | [] -> true
        | _ -> false)
        ((fun x8 -> x8) ((fun x7 -> x7) (self : trait_decl).implied_clauses))
    with
    | false -> true
    | _ ->
        let any_item1 =
          match
            (let module I = IdxPrims (AssocConstId) in
            I.indexed_map_is_empty)
              (self : trait_decl).consts
          with
          | false -> true
          | _ ->
              let any_item2 =
                match
                  (let module I = IdxPrims (AssocTypeId) in
                  I.indexed_map_is_empty)
                    (self : trait_decl).types
                with
                | false -> true
                | _ ->
                    not
                      ((let module I = IdxPrims (TraitMethodId) in
                       I.indexed_map_is_empty)
                         (self : trait_decl).methods)
              in
              any_item2
        in
        any_item1
  in
  generic_params_pretty_bracketed (self : trait_decl).generics c1 out;
  (fun x9 c4 out3 -> ()) () c1 out;
  generic_params_pretty_where (self : trait_decl).generics c1 out;
  (fun x10 c5 out4 -> ()) () c1 out;
  let x11 =
    match any_item with
    | false ->
        ();
        ()
    | _ ->
        fmt_ctx_newline c1 out;
        str_pretty "{" c1 out;
        let c6 = fmt_ctx_increase_indent c1 in
        fmt_ctx_join_with c6 out
          ((fun x14 -> x14)
             ((fun x13 -> x13)
                ((fun x12 -> x12) (self : trait_decl).implied_clauses)))
          ""
          (fun x16 x17 x18 ->
            let c7 =
              match (x16, x17, x18) with
              | x0, x1, x2 -> x0
            in
            let out5 =
              match (x16, x17, x18) with
              | x0, x1, x2 -> x1
            in
            let clause =
              match (x16, x17, x18) with
              | x0, x1, x2 -> x2
            in
            fmt_ctx_newline c7 out5;
            str_pretty "proof " c7 out5;
            trait_clause_id_format_as_implied clause.clause_id c7 out5;
            (fun x19 c8 out6 -> ()) () c7 out5;
            str_pretty ": " c7 out5;
            region_binder_trait_decl_ref_format_as_pred clause.trait c7 out5;
            (fun x20 c9 out7 -> ()) () c7 out5;
            ();
            ());
        fmt_ctx_join_with c6 out
          ((let module I = IdxPrims (AssocConstId) in
           I.indexed_map_iter)
             (self : trait_decl).consts)
          ""
          (fun x22 x23 x24 ->
            let c10 =
              match (x22, x23, x24) with
              | x0, x1, x2 -> x0
            in
            let out8 =
              match (x22, x23, x24) with
              | x0, x1, x2 -> x1
            in
            let assoc_const =
              match (x22, x23, x24) with
              | x0, x1, x2 -> x2
            in
            fmt_ctx_newline c10 out8;
            str_pretty "const " c10 out8;
            trait_item_name_pretty (assoc_const : trait_assoc_const).name c10
              out8;
            str_pretty " : " c10 out8;
            ty_pretty (assoc_const : trait_assoc_const).ty c10 out8;
            ();
            ());
        fmt_ctx_join_with c6 out
          ((let module I = IdxPrims (AssocTypeId) in
           I.indexed_map_iter)
             (self : trait_decl).types)
          ""
          (fun x26 x27 x28 ->
            let out9 =
              match (x26, x27, x28) with
              | x0, x1, x2 -> x1
            in
            let assoc_ty =
              match (x26, x27, x28) with
              | x0, x1, x2 -> x2
            in
            let c11 =
              fmt_ctx_push_params
                (match (x26, x27, x28) with
                | x0, x1, x2 -> x0)
                assoc_ty.binder_params
            in
            let implied_clauses =
              ((assoc_ty : _ binder).binder_value : trait_assoc_ty)
                .implied_clauses
            in
            let has_clauses =
              generic_params_has_predicates assoc_ty.binder_params
            in
            fmt_ctx_newline c11 out9;
            str_pretty "type " c11 out9;
            trait_item_name_pretty
              (binder_trait_assoc_ty_name assoc_ty)
              c11 out9;
            let () =
              match generic_params_has_explicits assoc_ty.binder_params with
              | false -> ()
              | _ ->
                  str_pretty "<" c11 out9;
                  generic_params_pretty_params assoc_ty.binder_params c11 out9;
                  (fun x29 c12 out10 -> ()) () c11 out9;
                  str_pretty ">" c11 out9;
                  ()
            in
            let x30 =
              ((assoc_ty : _ binder).binder_value : trait_assoc_ty).default
            in
            let () =
              match x30 with
              | Some x31 ->
                  str_pretty " = " c11 out9;
                  ty_pretty (x31 : trait_assoc_ty_impl).value c11 out9;
                  ()
              | _ -> ()
            in
            let x32 =
              match has_clauses with
              | false ->
                  let x35 =
                    match
                      (fun xs1 ->
                        match xs1 with
                        | [] -> true
                        | _ -> false)
                        ((fun x34 -> x34) ((fun x33 -> x33) implied_clauses))
                    with
                    | false ->
                        fmt_ctx_newline c11 out9;
                        str_pretty "where" c11 out9;
                        let x36 = fmt_ctx_increase_indent c11 in
                        let x37 = assoc_ty.binder_params in
                        generic_params_pretty_clauses x37 x36 out9 true true;
                        (fun x38 c13 out11 -> ()) () x36 out9;
                        let x40 = (fun x39 -> x39) implied_clauses in
                        let x42 = (fun x41 -> x41) x40 in
                        let x44 = (fun x43 -> x43) x42 in
                        let x46 = (List.mapi (fun i x45 -> (i, x45))) x44 in
                        let x54 =
                         fun x48 x49 x50 ->
                          let c14 =
                            match (x48, x49, x50) with
                            | x0, x1, x2 -> x0
                          in
                          let out12 =
                            match (x48, x49, x50) with
                            | x0, x1, x2 -> x1
                          in
                          let x51 =
                            match (x48, x49, x50) with
                            | x0, x1, x2 -> x2
                          in
                          let clause1 =
                            match x51 with
                            | x0, x1 -> x1
                          in
                          let () =
                            match has_clauses with
                            | false ->
                                let () =
                                  match
                                    (match x51 with
                                    | x0, x1 -> x0)
                                    > 0
                                  with
                                  | false -> ()
                                  | _ ->
                                      str_pretty "," c14 out12;
                                      ()
                                in
                                ()
                            | _ ->
                                str_pretty "," c14 out12;
                                ()
                          in
                          fmt_ctx_newline c14 out12;
                          str_pretty "proof " c14 out12;
                          trait_clause_id_format_as_implied clause1.clause_id
                            c14 out12;
                          (fun x52 c15 out13 -> ()) () c14 out12;
                          str_pretty ": " c14 out12;
                          region_binder_trait_decl_ref_format_as_pred
                            clause1.trait c14 out12;
                          (fun x53 c16 out14 -> ()) () c14 out12;
                          ();
                          ()
                        in
                        fmt_ctx_join_with x36 out9 x46 "" x54;
                        str_pretty ";" c11 out9;
                        ();
                        ()
                    | _ ->
                        ();
                        ()
                  in
                  x35
              | _ ->
                  fmt_ctx_newline c11 out9;
                  str_pretty "where" c11 out9;
                  let x55 = fmt_ctx_increase_indent c11 in
                  let x56 = assoc_ty.binder_params in
                  generic_params_pretty_clauses x56 x55 out9 true true;
                  (fun x57 c17 out15 -> ()) () x55 out9;
                  let x59 = (fun x58 -> x58) implied_clauses in
                  let x61 = (fun x60 -> x60) x59 in
                  let x63 = (fun x62 -> x62) x61 in
                  let x65 = (List.mapi (fun i1 x64 -> (i1, x64))) x63 in
                  let x73 =
                   fun x67 x68 x69 ->
                    let c18 =
                      match (x67, x68, x69) with
                      | x0, x1, x2 -> x0
                    in
                    let out16 =
                      match (x67, x68, x69) with
                      | x0, x1, x2 -> x1
                    in
                    let x70 =
                      match (x67, x68, x69) with
                      | x0, x1, x2 -> x2
                    in
                    let clause2 =
                      match x70 with
                      | x0, x1 -> x1
                    in
                    let () =
                      match has_clauses with
                      | false ->
                          let () =
                            match
                              (match x70 with
                              | x0, x1 -> x0)
                              > 0
                            with
                            | false -> ()
                            | _ ->
                                str_pretty "," c18 out16;
                                ()
                          in
                          ()
                      | _ ->
                          str_pretty "," c18 out16;
                          ()
                    in
                    fmt_ctx_newline c18 out16;
                    str_pretty "proof " c18 out16;
                    trait_clause_id_format_as_implied clause2.clause_id c18
                      out16;
                    (fun x71 c19 out17 -> ()) () c18 out16;
                    str_pretty ": " c18 out16;
                    region_binder_trait_decl_ref_format_as_pred clause2.trait
                      c18 out16;
                    (fun x72 c20 out18 -> ()) () c18 out16;
                    ();
                    ()
                  in
                  fmt_ctx_join_with x55 out9 x65 "" x73;
                  str_pretty ";" c11 out9;
                  ();
                  ()
            in
            x32);
        fmt_ctx_join_with c6 out
          ((let module I = IdxPrims (TraitMethodId) in
           I.indexed_map_iter)
             (self : trait_decl).methods)
          ""
          (fun x75 x76 x77 ->
            let c21 =
              match (x75, x76, x77) with
              | x0, x1, x2 -> x0
            in
            let out19 =
              match (x75, x76, x77) with
              | x0, x1, x2 -> x1
            in
            let method1 =
              match (x75, x76, x77) with
              | x0, x1, x2 -> x2
            in
            fmt_ctx_join_with c21 out19
              (((method1 : _ binder).binder_value : trait_method).item_meta
                : item_meta)
                .attr_info
                .attributes "" (fun x79 x80 x81 ->
                let c22 =
                  match (x79, x80, x81) with
                  | x0, x1, x2 -> x0
                in
                let out20 =
                  match (x79, x80, x81) with
                  | x0, x1, x2 -> x1
                in
                let attr =
                  match (x79, x80, x81) with
                  | x0, x1, x2 -> x2
                in
                match attribute_is_doc_comment attr with
                | false ->
                    fmt_ctx_newline c22 out20;
                    attribute_pretty attr c22 out20;
                    ();
                    ()
                | _ ->
                    ();
                    ());
            fmt_ctx_newline c21 out19;
            str_pretty "fn " c21 out19;
            trait_item_name_pretty (binder_trait_method_name method1) c21 out19;
            binder_pretty_with method1 c21 out19 (fun x83 x84 x85 ->
                let c23 =
                  match (x83, x84, x85) with
                  | x0, x1, x2 -> x0
                in
                let out21 =
                  match (x83, x84, x85) with
                  | x0, x1, x2 -> x1
                in
                let x86 =
                  (match (x83, x84, x85) with
                   | x0, x1, x2 -> x2
                    : trait_method)
                    .default
                in
                match x86 with
                | None ->
                    str_pretty ";" c23 out21;
                    ();
                    ()
                | Some x87 ->
                    str_pretty " = " c23 out21;
                    fun_decl_ref_pretty x87 c23 out21;
                    ();
                    ());
            (fun x88 c24 out22 -> ()) () c21 out19;
            ();
            ());
        let x89 = (self : trait_decl).vtable in
        let x91 =
          match x89 with
          | None ->
              fmt_ctx_newline c6 out;
              str_pretty "non-dyn-compatible" c6 out;
              ();
              ()
          | Some x90 ->
              fmt_ctx_newline c6 out;
              str_pretty "vtable: " c6 out;
              type_decl_ref_pretty x90 c6 out;
              ();
              ()
        in
        (fun x92 c25 out23 -> ()) x91 c6 out;
        fmt_ctx_newline c1 out;
        str_pretty "}" c1 out;
        ();
        ()
  in
  x11

and pp_trait_decl (env : fmt_ctx) (fmt : Format.formatter) (x : trait_decl) :
    unit =
  trait_decl_pretty x env fmt

and trait_decl_id_pretty : trait_decl_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_id_pretty (IdTraitDecl self) c out;
  ();
  ()

and pp_trait_decl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_id) : unit =
  trait_decl_id_pretty x env fmt

and trait_decl_ref_pretty : trait_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  trait_decl_id_pretty (self : trait_decl_ref).id c out;
  generic_args_pretty (self : trait_decl_ref).generics c out;
  ();
  ()

and pp_trait_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_decl_ref) : unit =
  trait_decl_ref_pretty x env fmt

and trait_impl_pretty : trait_impl -> fmt_ctx -> output -> unit =
 fun self c out ->
  let trait_id = (self.impl_trait : trait_decl_ref).id in
  str_pretty "// Full name: " c out;
  name_full_name ((self : trait_impl).item_meta : item_meta).name c out;
  (fun x c1 out1 -> ()) () c out;
  fmt_ctx_newline c out;
  unsafe_to_comments c out (IdTraitImpl (self : trait_impl).def_id);
  (fun x1 c2 out2 -> ()) () c out;
  let c3 = fmt_ctx_set_generics c (self : trait_impl).generics in
  let any_item =
    match
      (fun xs ->
        match xs with
        | [] -> true
        | _ -> false)
        ((fun x3 -> x3) ((fun x2 -> x2) (self : trait_impl).implied_trait_refs))
    with
    | false -> true
    | _ ->
        let any_item1 =
          match
            (let module I = IdxPrims (AssocConstId) in
            I.indexed_map_is_empty)
              (self : trait_impl).consts
          with
          | false -> true
          | _ ->
              let any_item2 =
                match
                  (let module I = IdxPrims (AssocTypeId) in
                  I.indexed_map_is_empty)
                    (self : trait_impl).types
                with
                | false -> true
                | _ ->
                    not
                      ((let module I = IdxPrims (TraitMethodId) in
                       I.indexed_map_is_empty)
                         (self : trait_impl).methods)
              in
              any_item2
        in
        any_item1
  in
  let () =
    match (self : trait_impl).is_unsafe with
    | false -> ()
    | _ ->
        str_pretty "unsafe " c3 out;
        ()
  in
  str_pretty "impl" c3 out;
  generic_params_pretty_bracketed (self : trait_impl).generics c3 out;
  (fun x4 c4 out3 -> ()) () c3 out;
  let x5 = trait_impl_short_name c3 (self : trait_impl).def_id in
  let () =
    match x5 with
    | Some x6 ->
        str_pretty " \"" c3 out;
        name_pretty x6 c3 out;
        str_pretty "\"" c3 out;
        ()
    | _ -> ()
  in
  str_pretty " " c3 out;
  let () =
    match self.is_negative with
    | false -> ()
    | _ ->
        str_pretty "!" c3 out;
        ()
  in
  trait_decl_ref_format_as_impl self.impl_trait c3 out;
  (fun x7 c5 out4 -> ()) () c3 out;
  generic_params_pretty_where (self : trait_impl).generics c3 out;
  (fun x8 c6 out5 -> ()) () c3 out;
  let () =
    match generic_params_has_predicates (self : trait_impl).generics with
    | false ->
        str_pretty " " c3 out;
        ()
    | _ ->
        fmt_ctx_newline c3 out;
        ()
  in
  str_pretty "{" c3 out;
  let c7 = fmt_ctx_increase_indent c3 in
  let () =
    match any_item with
    | false -> ()
    | _ ->
        fmt_ctx_join_with c7 out
          ((let module I = IdxPrims (TraitClauseId) in
           I.index_slice_slice_iter_enumerated)
             ((fun x10 -> x10)
                ((fun x9 -> x9) (self : trait_impl).implied_trait_refs)))
          ""
          (fun x12 x13 x14 ->
            let c8 =
              match (x12, x13, x14) with
              | x0, x1, x2 -> x0
            in
            let out6 =
              match (x12, x13, x14) with
              | x0, x1, x2 -> x1
            in
            let x15 =
              match (x12, x13, x14) with
              | x0, x1, x2 -> x2
            in
            fmt_ctx_newline c8 out6;
            poly_trait_ref_trait_proof
              (match x15 with
              | x0, x1 -> x1)
              (match x15 with
              | x0, x1 -> x0)
              c8 out6;
            (fun x16 c9 out7 -> ()) () c8 out6;
            ();
            ());
        fmt_ctx_join_with c7 out
          ((let module I = IdxPrims (AssocConstId) in
           I.indexed_map_iter_enumerated)
             (self : trait_impl).consts)
          ""
          (fun x18 x19 x20 ->
            let c10 =
              match (x18, x19, x20) with
              | x0, x1, x2 -> x0
            in
            let out8 =
              match (x18, x19, x20) with
              | x0, x1, x2 -> x1
            in
            let x21 =
              match (x18, x19, x20) with
              | x0, x1, x2 -> x2
            in
            fmt_ctx_newline c10 out8;
            str_pretty "const " c10 out8;
            fmt_ctx_assoc_const_name c10 out8 trait_id
              (match x21 with
              | x0, x1 -> x0);
            (fun x22 c11 out9 -> ()) () c10 out8;
            str_pretty " = " c10 out8;
            global_decl_ref_pretty
              (match x21 with
              | x0, x1 -> x1)
              c10 out8;
            ();
            ());
        fmt_ctx_join_with c7 out
          ((let module I = IdxPrims (AssocTypeId) in
           I.indexed_map_iter_enumerated)
             (self : trait_impl).types)
          ""
          (fun x24 x25 x26 ->
            let out10 =
              match (x24, x25, x26) with
              | x0, x1, x2 -> x1
            in
            let x27 =
              match (x24, x25, x26) with
              | x0, x1, x2 -> x2
            in
            let assoc_ty =
              match x27 with
              | x0, x1 -> x1
            in
            let c12 =
              fmt_ctx_push_params
                (match (x24, x25, x26) with
                | x0, x1, x2 -> x0)
                assoc_ty.binder_params
            in
            let implied_trait_refs =
              ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl)
                .implied_trait_refs
            in
            let has_clauses =
              generic_params_has_predicates assoc_ty.binder_params
            in
            fmt_ctx_newline c12 out10;
            str_pretty "type " c12 out10;
            fmt_ctx_assoc_type_name c12 out10 trait_id
              (match x27 with
              | x0, x1 -> x0);
            (fun x28 c13 out11 -> ()) () c12 out10;
            let () =
              match generic_params_has_explicits assoc_ty.binder_params with
              | false -> ()
              | _ ->
                  str_pretty "<" c12 out10;
                  generic_params_pretty_params assoc_ty.binder_params c12 out10;
                  (fun x29 c14 out12 -> ()) () c12 out10;
                  str_pretty ">" c12 out10;
                  ()
            in
            str_pretty " = " c12 out10;
            ty_pretty
              ((assoc_ty : _ binder).binder_value : trait_assoc_ty_impl).value
              c12 out10;
            let x30 =
              match has_clauses with
              | false ->
                  let x33 =
                    match
                      (fun xs1 ->
                        match xs1 with
                        | [] -> true
                        | _ -> false)
                        ((fun x32 -> x32) ((fun x31 -> x31) implied_trait_refs))
                    with
                    | false ->
                        fmt_ctx_newline c12 out10;
                        str_pretty "where" c12 out10;
                        let x34 = fmt_ctx_increase_indent c12 in
                        let x35 = assoc_ty.binder_params in
                        generic_params_pretty_clauses x35 x34 out10 true true;
                        (fun x36 c15 out13 -> ()) () x34 out10;
                        let x38 = (fun x37 -> x37) implied_trait_refs in
                        let x40 = (fun x39 -> x39) x38 in
                        let x41 =
                          (let module I = IdxPrims (TraitClauseId) in
                          I.index_slice_slice_iter_enumerated)
                            x40
                        in
                        let x43 = (List.mapi (fun i x42 -> (i, x42))) x41 in
                        let x50 =
                         fun x45 x46 x47 ->
                          let c16 =
                            match (x45, x46, x47) with
                            | x0, x1, x2 -> x0
                          in
                          let out14 =
                            match (x45, x46, x47) with
                            | x0, x1, x2 -> x1
                          in
                          let x48 =
                            match (x45, x46, x47) with
                            | x0, x1, x2 -> x2
                          in
                          let () =
                            match has_clauses with
                            | false ->
                                let () =
                                  match
                                    (match x48 with
                                    | x0, x1 -> x0)
                                    > 0
                                  with
                                  | false -> ()
                                  | _ ->
                                      str_pretty "," c16 out14;
                                      ()
                                in
                                ()
                            | _ ->
                                str_pretty "," c16 out14;
                                ()
                          in
                          fmt_ctx_newline c16 out14;
                          poly_trait_ref_trait_proof
                            (match
                               match x48 with
                               | x0, x1 -> x1
                             with
                            | x0, x1 -> x1)
                            (match
                               match x48 with
                               | x0, x1 -> x1
                             with
                            | x0, x1 -> x0)
                            c16 out14;
                          (fun x49 c17 out15 -> ()) () c16 out14;
                          ();
                          ()
                        in
                        fmt_ctx_join_with x34 out10 x43 "" x50;
                        str_pretty ";" c12 out10;
                        ();
                        ()
                    | _ ->
                        ();
                        ()
                  in
                  x33
              | _ ->
                  fmt_ctx_newline c12 out10;
                  str_pretty "where" c12 out10;
                  let x51 = fmt_ctx_increase_indent c12 in
                  let x52 = assoc_ty.binder_params in
                  generic_params_pretty_clauses x52 x51 out10 true true;
                  (fun x53 c18 out16 -> ()) () x51 out10;
                  let x55 = (fun x54 -> x54) implied_trait_refs in
                  let x57 = (fun x56 -> x56) x55 in
                  let x58 =
                    (let module I = IdxPrims (TraitClauseId) in
                    I.index_slice_slice_iter_enumerated)
                      x57
                  in
                  let x60 = (List.mapi (fun i1 x59 -> (i1, x59))) x58 in
                  let x67 =
                   fun x62 x63 x64 ->
                    let c19 =
                      match (x62, x63, x64) with
                      | x0, x1, x2 -> x0
                    in
                    let out17 =
                      match (x62, x63, x64) with
                      | x0, x1, x2 -> x1
                    in
                    let x65 =
                      match (x62, x63, x64) with
                      | x0, x1, x2 -> x2
                    in
                    let () =
                      match has_clauses with
                      | false ->
                          let () =
                            match
                              (match x65 with
                              | x0, x1 -> x0)
                              > 0
                            with
                            | false -> ()
                            | _ ->
                                str_pretty "," c19 out17;
                                ()
                          in
                          ()
                      | _ ->
                          str_pretty "," c19 out17;
                          ()
                    in
                    fmt_ctx_newline c19 out17;
                    poly_trait_ref_trait_proof
                      (match
                         match x65 with
                         | x0, x1 -> x1
                       with
                      | x0, x1 -> x1)
                      (match
                         match x65 with
                         | x0, x1 -> x1
                       with
                      | x0, x1 -> x0)
                      c19 out17;
                    (fun x66 c20 out18 -> ()) () c19 out17;
                    ();
                    ()
                  in
                  fmt_ctx_join_with x51 out10 x60 "" x67;
                  str_pretty ";" c12 out10;
                  ();
                  ()
            in
            x30);
        fmt_ctx_join_with c7 out
          ((let module I = IdxPrims (TraitMethodId) in
           I.indexed_map_iter_enumerated)
             (self : trait_impl).methods)
          ""
          (fun x69 x70 x71 ->
            let c21 =
              match (x69, x70, x71) with
              | x0, x1, x2 -> x0
            in
            let out19 =
              match (x69, x70, x71) with
              | x0, x1, x2 -> x1
            in
            let x72 =
              match (x69, x70, x71) with
              | x0, x1, x2 -> x2
            in
            fmt_ctx_newline c21 out19;
            str_pretty "fn " c21 out19;
            fmt_ctx_method_name c21 out19 trait_id
              (match x72 with
              | x0, x1 -> x0);
            (fun x73 c22 out20 -> ()) () c21 out19;
            binder_pretty_with
              (match x72 with
              | x0, x1 -> x1)
              c21 out19
              (fun x75 x76 x77 ->
                let c23 =
                  match (x75, x76, x77) with
                  | x0, x1, x2 -> x0
                in
                let out21 =
                  match (x75, x76, x77) with
                  | x0, x1, x2 -> x1
                in
                str_pretty " = " c23 out21;
                fun_decl_ref_pretty
                  (match (x75, x76, x77) with
                  | x0, x1, x2 -> x2)
                  c23 out21;
                ();
                ());
            (fun x78 c24 out22 -> ()) () c21 out19;
            ();
            ());
        ()
  in
  let x79 = (self : trait_impl).vtable in
  let x82 =
    match x79 with
    | NotDynCompatible ->
        fmt_ctx_newline c7 out;
        str_pretty "non-dyn-compatible" c7 out;
        ();
        ()
    | Lazy ->
        fmt_ctx_newline c7 out;
        str_pretty "vtable: lazy" c7 out;
        ();
        ()
    | VTableInstance x80 ->
        fmt_ctx_newline c7 out;
        str_pretty "vtable: " c7 out;
        global_decl_ref_pretty x80 c7 out;
        ();
        ()
    | UnknownVTable x81 ->
        fmt_ctx_newline c7 out;
        str_pretty "vtable: unknown // " c7 out;
        string_pretty x81 c7 out;
        ();
        ()
  in
  (fun x83 c25 out23 -> ()) x82 c7 out;
  fmt_ctx_newline c3 out;
  str_pretty "}" c3 out;
  ();
  ()

and pp_trait_impl (env : fmt_ctx) (fmt : Format.formatter) (x : trait_impl) :
    unit =
  trait_impl_pretty x env fmt

and trait_impl_id_pretty : trait_impl_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_id_pretty (IdTraitImpl self) c out;
  ();
  ()

and pp_trait_impl_id (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_id) : unit =
  trait_impl_id_pretty x env fmt

and trait_impl_ref_pretty : trait_impl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  trait_impl_id_pretty (self : trait_impl_ref).id c out;
  generic_args_pretty (self : trait_impl_ref).generics c out;
  ();
  ()

and pp_trait_impl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_impl_ref) : unit =
  trait_impl_ref_pretty x env fmt

and trait_item_name_pretty : trait_item_name -> fmt_ctx -> output -> unit =
 fun self c out ->
  ustr_pretty self c out;
  ();
  ()

and pp_trait_item_name (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_item_name) : unit =
  trait_item_name_pretty x env fmt

and trait_ref_pretty : trait_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x2 = ((fun x1 -> x1) ((fun x -> x) self) : trait_ref_contents).kind in
  match x2 with
  | TraitImpl x3 ->
      trait_impl_ref_pretty x3 c out;
      ();
      ()
  | Clause (x4, x5) ->
      de_bruijn_var_trait_clause_id_pretty x4 c out;
      region_args_pretty x5 c out;
      ();
      ()
  | ParentClause (x6, x7, x8) ->
      trait_ref_pretty x6 c out;
      str_pretty "::" c out;
      trait_clause_id_format_as_implied x7 c out;
      (fun x10 c1 out1 -> ()) () c out;
      region_args_pretty x8 c out;
      ();
      ()
  | ItemClause (trait_ref, type_id, generics, clause_id, clause_args) ->
      let trait_ref1 = trait_ref in
      trait_ref_pretty trait_ref1 c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_type_name c out (trait_ref_trait_id trait_ref1) type_id;
      (fun x11 c2 out2 -> ()) () c out;
      generic_args_pretty generics c out;
      str_pretty "::" c out;
      trait_clause_id_format_as_implied clause_id c out;
      (fun x12 c3 out3 -> ()) () c out;
      region_args_pretty clause_args c out;
      ();
      ()
  | Self ->
      str_pretty "Self" c out;
      ();
      ()
  | BuiltinOrAuto (builtin_data, parent_trait_refs, types, vtable) ->
      let types1 = types in
      str_pretty "{built_in impl " c out;
      trait_decl_ref_format_as_impl
        ((fun x16 -> x16) ((fun x15 -> x15) self)).trait_decl_ref c out;
      (fun x17 c4 out4 -> ()) () c out;
      let () =
        match
          (let module I = IdxPrims (AssocTypeId) in
          I.indexed_map_is_empty)
            types1
        with
        | false ->
            str_pretty " where " c out;
            fmt_ctx_join_with c out
              ((let module I = IdxPrims (AssocTypeId) in
               I.indexed_map_iter_indexed)
                 types1)
              ", "
              (fun x19 x20 x21 ->
                let c5 =
                  match (x19, x20, x21) with
                  | x0, x1, x2 -> x0
                in
                let out5 =
                  match (x19, x20, x21) with
                  | x0, x1, x2 -> x1
                in
                let x22 =
                  match (x19, x20, x21) with
                  | x0, x1, x2 -> x2
                in
                fmt_ctx_assoc_type_name c5 out5
                  (((fun x14 -> x14) ((fun x13 -> x13) self)).trait_decl_ref
                    : trait_decl_ref)
                    .id
                  (match x22 with
                  | x0, x1 -> x0);
                (fun x23 c6 out6 -> ()) () c5 out5;
                str_pretty "  = " c5 out5;
                ty_pretty
                  (match x22 with
                   | x0, x1 -> x1
                    : trait_assoc_ty_impl)
                    .value c5 out5;
                ();
                ());
            ()
        | _ -> ()
      in
      str_pretty "}" c out;
      ();
      ()
  | Dyn ->
      trait_decl_ref_pretty
        ((fun x25 -> x25) ((fun x24 -> x24) self)).trait_decl_ref c out;
      ();
      ()
  | UnknownTrait x9 ->
      str_pretty "UNKNOWN(" c out;
      string_pretty x9 c out;
      str_pretty ")" c out;
      ();
      ()

and pp_trait_ref (env : fmt_ctx) (fmt : Format.formatter) (x : trait_ref) : unit
    =
  trait_ref_pretty x env fmt

and trait_type_constraint_pretty :
    trait_type_constraint -> fmt_ctx -> output -> unit =
 fun self c out ->
  trait_ref_pretty self.trait_ref c out;
  str_pretty "::" c out;
  fmt_ctx_assoc_type_name c out (trait_ref_trait_id self.trait_ref) self.type_id;
  (fun x c1 out1 -> ()) () c out;
  str_pretty " = " c out;
  ty_pretty (self : trait_type_constraint).ty c out;
  ();
  ()

and pp_trait_type_constraint (env : fmt_ctx) (fmt : Format.formatter)
    (x : trait_type_constraint) : unit =
  trait_type_constraint_pretty x env fmt

and ty_pretty : ty -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = ty_kind self in
  match x with
  | TScalar x1 ->
      scalar_type_pretty x1 c out;
      ();
      ()
  | TArray (x2, x3, x4) ->
      str_pretty "[" c out;
      ty_pretty x2 c out;
      str_pretty "; " c out;
      constant_expr_pretty x3 c out;
      str_pretty "]" c out;
      ();
      ()
  | TSlice (x5, x6) ->
      str_pretty "[" c out;
      ty_pretty x5 c out;
      str_pretty "]" c out;
      ();
      ()
  | TAdt x7 -> (
      let k =
       fun () ->
        match type_decl_ref_is_str x7 with
        | false ->
            type_decl_ref_pretty x7 c out;
            ();
            ()
        | _ ->
            str_pretty "str" c out;
            ();
            ()
      in
      match type_decl_ref_is_tuple x7 with
      | false -> k ()
      | _ -> (
          let x24 = fmt_ctx_get_crate c in
          match x24 with
          | Some x25 ->
              let fields = ty_as_tuple_fields self x25 in
              str_pretty "(" c out;
              (fmt_ctx_list ty_pretty) c out ", " fields;
              let () =
                match List.length fields = 1 with
                | false -> ()
                | _ ->
                    str_pretty "," c out;
                    ()
              in
              str_pretty ")" c out;
              ();
              ()
          | _ -> k ()))
  | TRef (x8, x9, x10) ->
      str_pretty "&" c out;
      region_pretty x8 c out;
      str_pretty " " c out;
      let () =
        match x10 with
        | RMut ->
            str_pretty "mut " c out;
            ()
        | _ -> ()
      in
      ty_pretty x9 c out;
      ();
      ()
  | TRawPtr (x11, x12) ->
      let kind =
        match x12 with
        | RMut -> "mut"
        | RShared -> "const"
      in
      str_pretty "*" c out;
      str_pretty kind c out;
      str_pretty " " c out;
      ty_pretty x11 c out;
      ();
      ()
  | TFnDef x13 ->
      (region_binder_pretty_as_for fn_ptr_pretty) x13 c out;
      ()
  | TFnPtr x14 ->
      region_binder_fun_sig_pretty x14 c out;
      ();
      ()
  | TDynTrait x15 ->
      str_pretty "(dyn " c out;
      dyn_predicate_pretty x15 c out;
      str_pretty ")" c out;
      ();
      ()
  | TPattern (x16, x17) ->
      ty_pretty x16 c out;
      str_pretty " is " c out;
      type_pattern_pretty x17 c out;
      ();
      ()
  | TNever ->
      str_pretty "!" c out;
      ();
      ()
  | TVar x18 ->
      de_bruijn_var_type_var_id_pretty x18 c out;
      ();
      ()
  | TTraitType (x19, x20, x21) ->
      let trait_ref = x19 in
      trait_ref_pretty trait_ref c out;
      str_pretty "::" c out;
      fmt_ctx_assoc_type_name c out (trait_ref_trait_id trait_ref) x20;
      (fun x26 c1 out1 -> ()) () c out;
      generic_args_pretty x21 c out;
      ();
      ()
  | TPtrMetadata x22 ->
      str_pretty "PtrMetadata<" c out;
      ty_pretty x22 c out;
      str_pretty ">" c out;
      ();
      ()
  | TError x23 ->
      str_pretty "type_error(\"" c out;
      string_pretty x23 c out;
      str_pretty "\")" c out;
      ();
      ()

and pp_ty (env : fmt_ctx) (fmt : Format.formatter) (x : ty) : unit =
  ty_pretty x env fmt

and type_pattern_pretty : type_pattern -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Range (x, x1) ->
      constant_expr_pretty x c out;
      str_pretty "..=" c out;
      constant_expr_pretty x1 c out;
      ();
      ()
  | OrPattern x2 ->
      str_pretty "(" c out;
      (fmt_ctx_list type_pattern_pretty) c out " | " x2;
      str_pretty ")" c out;
      ();
      ()
  | NotNull ->
      str_pretty "!null" c out;
      ();
      ()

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
    (fun x6 x7 ->
      str_pretty keyword
        (match (x6, x7) with
        | x0, x1 -> x0)
        (match (x6, x7) with
        | x0, x1 -> x1);
      ();
      ())
    (IdType (self : type_decl).def_id);
  let c1 =
    fmt_ctx_set_current_type
      (fmt_ctx_set_generics c (self : type_decl).generics)
      (self : type_decl).def_id
  in
  let nl_or_space =
   fun x9 x10 ->
    let c2 =
      match (x9, x10) with
      | x0, x1 -> x0
    in
    let out1 =
      match (x9, x10) with
      | x0, x1 -> x1
    in
    match generic_params_has_predicates (self : type_decl).generics with
    | false ->
        str_pretty " " c2 out1;
        ();
        ()
    | _ ->
        fmt_ctx_newline c2 out1;
        ();
        ()
  in
  generic_params_pretty_bracketed (self : type_decl).generics c1 out;
  (fun x56 c13 out12 -> ()) () c1 out;
  generic_params_pretty_where (self : type_decl).generics c1 out;
  (fun x57 c14 out13 -> ()) () c1 out;
  let x58 = (self : type_decl).kind in
  let x64 =
    match x58 with
    | Struct x59 ->
        let fields = x59 in
        nl_or_space
          (match (c1, out) with
          | x0, x1 -> x0)
          (match (c1, out) with
          | x0, x1 -> x1);
        (fun x65 c15 out14 -> ()) () c1 out;
        str_pretty "{" c1 out;
        let () =
          match
            (fun xs2 ->
              match xs2 with
              | [] -> true
              | _ -> false)
              ((fun x67 -> x67) ((fun x66 -> x66) fields))
          with
          | false ->
              fmt_ctx_join_with (fmt_ctx_increase_indent c1) out fields ""
                (fun x69 x70 x71 ->
                  let c16 =
                    match (x69, x70, x71) with
                    | x0, x1, x2 -> x0
                  in
                  let out15 =
                    match (x69, x70, x71) with
                    | x0, x1, x2 -> x1
                  in
                  fmt_ctx_newline c16 out15;
                  field_pretty
                    (match (x69, x70, x71) with
                    | x0, x1, x2 -> x2)
                    c16 out15;
                  str_pretty "," c16 out15;
                  ();
                  ());
              fmt_ctx_newline c1 out;
              ()
          | _ -> ()
        in
        str_pretty "}" c1 out;
        ();
        ()
    | Enum x60 ->
        nl_or_space
          (match (c1, out) with
          | x0, x1 -> x0)
          (match (c1, out) with
          | x0, x1 -> x1);
        (fun x72 c17 out16 -> ()) () c1 out;
        str_pretty "{" c1 out;
        fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x60 ""
          (fun x74 x75 x76 ->
            let c18 =
              match (x74, x75, x76) with
              | x0, x1, x2 -> x0
            in
            let out17 =
              match (x74, x75, x76) with
              | x0, x1, x2 -> x1
            in
            fmt_ctx_newline c18 out17;
            variant_pretty
              (match (x74, x75, x76) with
              | x0, x1, x2 -> x2)
              c18 out17;
            str_pretty "," c18 out17;
            ();
            ());
        fmt_ctx_newline c1 out;
        str_pretty "}" c1 out;
        ();
        ()
    | Union x61 ->
        nl_or_space
          (match (c1, out) with
          | x0, x1 -> x0)
          (match (c1, out) with
          | x0, x1 -> x1);
        (fun x77 c19 out18 -> ()) () c1 out;
        str_pretty "{" c1 out;
        fmt_ctx_join_with (fmt_ctx_increase_indent c1) out x61 ""
          (fun x79 x80 x81 ->
            let c20 =
              match (x79, x80, x81) with
              | x0, x1, x2 -> x0
            in
            let out19 =
              match (x79, x80, x81) with
              | x0, x1, x2 -> x1
            in
            fmt_ctx_newline c20 out19;
            field_pretty
              (match (x79, x80, x81) with
              | x0, x1, x2 -> x2)
              c20 out19;
            str_pretty "," c20 out19;
            ();
            ());
        fmt_ctx_newline c1 out;
        str_pretty "}" c1 out;
        ();
        ()
    | Opaque ->
        ();
        ()
    | Alias x62 ->
        str_pretty " = " c1 out;
        ty_pretty x62 c1 out;
        ();
        ()
    | TDeclError x63 ->
        str_pretty " = ERROR(" c1 out;
        string_pretty x63 c1 out;
        str_pretty ")" c1 out;
        ();
        ()
  in
  (fun x82 c21 out20 -> ()) x64 c1 out;
  let x83 =
    match fmt_ctx_include_layouts c1 with
    | false ->
        ();
        ()
    | _ ->
        (fun x12 x13 ->
          let out2 =
            match (x12, x13) with
            | x0, x1 -> x1
          in
          let x14 = (self : type_decl).kind in
          let layout_type_id =
            match x14 with
            | Alias x15 ->
                option_unwrap_or
                  (option_map (ty_as_adt x15) (fun x17 ->
                       (match x17 with
                        | x0 -> x0
                         : type_decl_ref)
                         .id))
                  (self : type_decl).def_id
            | _ -> (self : type_decl).def_id
          in
          let c3 =
            fmt_ctx_set_current_type
              (match (x12, x13) with
              | x0, x1 -> x0)
              layout_type_id
          in
          let pretty_layout =
           fun x19 x20 x21 ->
            let c4 =
              match (x19, x20, x21) with
              | x0, x1, x2 -> x0
            in
            let out3 =
              match (x19, x20, x21) with
              | x0, x1, x2 -> x1
            in
            str_pretty ":" c4 out3;
            layout_pretty
              (match (x19, x20, x21) with
              | x0, x1, x2 -> x2)
              (fmt_ctx_increase_indent (fmt_ctx_set_line_prefix c4 "// "))
              out3;
            (fun x22 c5 out4 -> ()) () c4 out3;
            ();
            ()
          in
          let x24 =
            match List.length ((fun x23 -> x23) self.layout) with
            | 0 ->
                fmt_ctx_newline c3 out2;
                str_pretty "// layout: none" c3 out2;
                ();
                ()
            | 1 ->
                fmt_ctx_join_with c3 out2
                  ((fun xs1 ->
                     (fun xs f -> List.map f xs) xs1 (fun p ->
                         match p with
                         | x0, x1 -> x1))
                     ((fun x25 -> x25) self.layout))
                  ""
                  (fun x27 x28 x29 ->
                    let c6 =
                      match (x27, x28, x29) with
                      | x0, x1, x2 -> x0
                    in
                    let out5 =
                      match (x27, x28, x29) with
                      | x0, x1, x2 -> x1
                    in
                    fmt_ctx_newline c6 out5;
                    str_pretty "// layout" c6 out5;
                    pretty_layout
                      (match
                         ( c6,
                           out5,
                           match (x27, x28, x29) with
                           | x0, x1, x2 -> x2 )
                       with
                      | x0, x1, x2 -> x0)
                      (match
                         ( c6,
                           out5,
                           match (x27, x28, x29) with
                           | x0, x1, x2 -> x2 )
                       with
                      | x0, x1, x2 -> x1)
                      (match
                         ( c6,
                           out5,
                           match (x27, x28, x29) with
                           | x0, x1, x2 -> x2 )
                       with
                      | x0, x1, x2 -> x2);
                    (fun x30 c7 out6 -> ()) () c6 out5;
                    ();
                    ());
                ();
                ()
            | _ ->
                fmt_ctx_join_with c3 out2
                  ((List.mapi (fun i x33 -> (i, x33)))
                     ((fun x32 -> x32) ((fun x31 -> x31) self.layout)))
                  ""
                  (fun x35 x36 x37 ->
                    let c8 =
                      match (x35, x36, x37) with
                      | x0, x1, x2 -> x0
                    in
                    let out7 =
                      match (x35, x36, x37) with
                      | x0, x1, x2 -> x1
                    in
                    let x38 =
                      match (x35, x36, x37) with
                      | x0, x1, x2 -> x2
                    in
                    let () =
                      match
                        (match x38 with
                        | x0, x1 -> x0)
                        > 0
                      with
                      | false -> ()
                      | _ ->
                          str_pretty "\n" c8 out7;
                          ()
                    in
                    fmt_ctx_newline c8 out7;
                    str_pretty "// layout for target `" c8 out7;
                    string_pretty
                      (match
                         match x38 with
                         | x0, x1 -> x1
                       with
                      | x0, x1 -> x0)
                      c8 out7;
                    str_pretty "`" c8 out7;
                    pretty_layout
                      (match
                         ( c8,
                           out7,
                           match
                             match x38 with
                             | x0, x1 -> x1
                           with
                           | x0, x1 -> x1 )
                       with
                      | x0, x1, x2 -> x0)
                      (match
                         ( c8,
                           out7,
                           match
                             match x38 with
                             | x0, x1 -> x1
                           with
                           | x0, x1 -> x1 )
                       with
                      | x0, x1, x2 -> x1)
                      (match
                         ( c8,
                           out7,
                           match
                             match x38 with
                             | x0, x1 -> x1
                           with
                           | x0, x1 -> x1 )
                       with
                      | x0, x1, x2 -> x2);
                    (fun x39 c9 out8 -> ()) () c8 out7;
                    ();
                    ());
                ();
                ()
          in
          (fun x40 c10 out9 -> ()) x24 c3 out2;
          fmt_ctx_join_with c3 out2 self.monomorphic_layouts ""
            (fun x42 x43 x44 ->
              let x45 =
                match (x42, x43, x44) with
                | x0, x1, x2 -> x2
              in
              let layouts =
                match x45 with
                | x0, x1 -> x1
              in
              fmt_ctx_join_with
                (match (x42, x43, x44) with
                | x0, x1, x2 -> x0)
                (match (x42, x43, x44) with
                | x0, x1, x2 -> x1)
                ((fun x48 -> x48) ((fun x47 -> x47) layouts))
                ""
                (fun x50 x51 x52 ->
                  let c11 =
                    match (x50, x51, x52) with
                    | x0, x1, x2 -> x0
                  in
                  let out10 =
                    match (x50, x51, x52) with
                    | x0, x1, x2 -> x1
                  in
                  let x53 =
                    match (x50, x51, x52) with
                    | x0, x1, x2 -> x2
                  in
                  fmt_ctx_newline c11 out10;
                  str_pretty "// layout of `" c11 out10;
                  ty_pretty
                    (ty_kind_into_ty
                       (TAdt
                          (type_decl_ref_new (self : type_decl).def_id
                             ((fun x46 -> x46)
                                (match x45 with
                                | x0, x1 -> x0))
                             (option_ref_copied
                                (type_source_as_builtin (self : type_decl).src)))))
                    c11 out10;
                  str_pretty "`" c11 out10;
                  let () =
                    match List.length ((fun x54 -> x54) layouts) <> 1 with
                    | false -> ()
                    | _ ->
                        str_pretty " for target `" c11 out10;
                        string_pretty
                          (match x53 with
                          | x0, x1 -> x0)
                          c11 out10;
                        str_pretty "`" c11 out10;
                        ()
                  in
                  pretty_layout
                    (match
                       ( c11,
                         out10,
                         match x53 with
                         | x0, x1 -> x1 )
                     with
                    | x0, x1, x2 -> x0)
                    (match
                       ( c11,
                         out10,
                         match x53 with
                         | x0, x1 -> x1 )
                     with
                    | x0, x1, x2 -> x1)
                    (match
                       ( c11,
                         out10,
                         match x53 with
                         | x0, x1 -> x1 )
                     with
                    | x0, x1, x2 -> x2);
                  (fun x55 c12 out11 -> ()) () c11 out10;
                  ();
                  ());
              ();
              ());
          ();
          ())
          (match (c1, out) with
          | x0, x1 -> x0)
          (match (c1, out) with
          | x0, x1 -> x1);
        (fun x84 c22 out21 -> ()) () c1 out;
        ();
        ()
  in
  x83

and pp_type_decl (env : fmt_ctx) (fmt : Format.formatter) (x : type_decl) : unit
    =
  type_decl_pretty x env fmt

and type_decl_id_pretty : type_decl_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  item_id_pretty (IdType self) c out;
  ();
  ()

and pp_type_decl_id (env : fmt_ctx) (fmt : Format.formatter) (x : type_decl_id)
    : unit =
  type_decl_id_pretty x env fmt

and type_decl_ref_pretty : type_decl_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  type_decl_id_pretty (self : type_decl_ref).id c out;
  generic_args_pretty (self : type_decl_ref).generics c out;
  ();
  ()

and pp_type_decl_ref (env : fmt_ctx) (fmt : Format.formatter)
    (x : type_decl_ref) : unit =
  type_decl_ref_pretty x env fmt

and type_param_pretty : type_param -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty (self : type_param).name c out;
  ();
  ()

and pp_type_param (env : fmt_ctx) (fmt : Format.formatter) (x : type_param) :
    unit =
  type_param_pretty x env fmt

and unop_pretty : unop -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | Not ->
      str_pretty "~" c out;
      ();
      ()
  | Neg x ->
      overflow_mode_pretty x c out;
      str_pretty ".-" c out;
      ();
      ()
  | Cast x1 ->
      cast_kind_pretty x1 c out;
      ();
      ()
  | VTableLookup (x2, x3) ->
      let field = x3 in
      str_pretty "vtable_lookup<" c out;
      let x4 = vtable_field_name c x2 field in
      let x6 =
        match x4 with
        | None ->
            v_table_field_pretty field c out;
            ();
            ()
        | Some x5 ->
            string_pretty x5 c out;
            ();
            ()
      in
      (fun x7 c1 out1 -> ()) x6 c out;
      str_pretty ">" c out;
      ();
      ()

and pp_unop (env : fmt_ctx) (fmt : Format.formatter) (x : unop) : unit =
  unop_pretty x env fmt

and v_table_field_pretty : v_table_field -> fmt_ctx -> output -> unit =
 fun self c out ->
  match self with
  | VTableSize ->
      str_pretty "size" c out;
      ();
      ()
  | VTableAlign ->
      str_pretty "align" c out;
      ();
      ()
  | VTableDrop ->
      str_pretty "drop" c out;
      ();
      ()
  | VTableMethod (x, x1) ->
      str_pretty "method_" c out;
      trait_method_id_pretty x c out;
      ();
      ()
  | VTableSuperTrait x2 ->
      str_pretty "super_trait_" c out;
      trait_clause_id_pretty x2 c out;
      ();
      ()

and pp_v_table_field (env : fmt_ctx) (fmt : Format.formatter)
    (x : v_table_field) : unit =
  v_table_field_pretty x env fmt

and variant_pretty : variant -> fmt_ctx -> output -> unit =
 fun self c out ->
  string_pretty self.variant_name c out;
  match
    (fun xs ->
      match xs with
      | [] -> true
      | _ -> false)
      ((fun x1 -> x1) ((fun x -> x) self.fields))
  with
  | false ->
      str_pretty " { " c out;
      (fmt_ctx_list field_pretty) c out ", " self.fields;
      str_pretty " }" c out;
      ();
      ()
  | _ ->
      ();
      ()

and pp_variant (env : fmt_ctx) (fmt : Format.formatter) (x : variant) : unit =
  variant_pretty x env fmt

and rustc_extern_abi_rust_name : rustc_extern_abi -> string =
 fun self ->
  match self with
  | RustcExternAbiC unwind ->
      let x =
        match unwind with
        | false -> "C"
        | _ -> "C-unwind"
      in
      x
  | RustcExternAbiSystem unwind1 ->
      let x1 =
        match unwind1 with
        | false -> "system"
        | _ -> "system-unwind"
      in
      x1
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
  | RustcExternAbiAapcs unwind2 ->
      let x2 =
        match unwind2 with
        | false -> "aapcs"
        | _ -> "aapcs-unwind"
      in
      x2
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
  | RustcExternAbiCdecl unwind3 ->
      let x3 =
        match unwind3 with
        | false -> "cdecl"
        | _ -> "cdecl-unwind"
      in
      x3
  | RustcExternAbiStdcall unwind4 ->
      let x4 =
        match unwind4 with
        | false -> "stdcall"
        | _ -> "stdcall-unwind"
      in
      x4
  | RustcExternAbiFastcall unwind5 ->
      let x5 =
        match unwind5 with
        | false -> "fastcall"
        | _ -> "fastcall-unwind"
      in
      x5
  | RustcExternAbiThiscall unwind6 ->
      let x6 =
        match unwind6 with
        | false -> "thiscall"
        | _ -> "thiscall-unwind"
      in
      x6
  | RustcExternAbiVectorcall unwind7 ->
      let x7 =
        match unwind7 with
        | false -> "vectorcall"
        | _ -> "vectorcall-unwind"
      in
      x7
  | RustcExternAbiSysV64 unwind8 ->
      let x8 =
        match unwind8 with
        | false -> "sysv64"
        | _ -> "sysv64-unwind"
      in
      x8
  | RustcExternAbiWin64 unwind9 ->
      let x9 =
        match unwind9 with
        | false -> "win64"
        | _ -> "win64-unwind"
      in
      x9

and fmt_ctx_assoc_item_name :
    fmt_ctx -> output -> trait_decl_id -> assoc_item_id -> unit =
 fun self out trait_id item_id ->
  match item_id with
  | AssocIdType x ->
      fmt_ctx_assoc_type_name self out trait_id x;
      ()
  | AssocIdMethod x1 ->
      fmt_ctx_method_name self out trait_id x1;
      ()
  | AssocIdConst x2 ->
      fmt_ctx_assoc_const_name self out trait_id x2;
      ()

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
    let c1 =
      match (x1, x2) with
      | x0, x1 -> x0
    in
    let out1 =
      match (x1, x2) with
      | x0, x1 -> x1
    in
    match var with
    | Bound (x3, x4) ->
        str_pretty prefix c1 out1;
        str_pretty "Bound(" c1 out1;
        usize_pretty (de_bruijn_id_index x3) c1 out1;
        str_pretty ", " c1 out1;
        pp x4 c1 out1;
        str_pretty ")" c1 out1;
        ();
        ()
    | Free x5 ->
        str_pretty prefix c1 out1;
        str_pretty "Free(" c1 out1;
        pp x5 c1 out1;
        str_pretty ")" c1 out1;
        ();
        ()
  in
  let x6 =
    match fmt_ctx_binder_depth c = 0 with
    | false ->
        let x7 = fmt_ctx_bound_param c var find in
        let x9 =
          match x7 with
          | None ->
              str_pretty "missing(" c out;
              raw
                (match (c, out) with
                | x0, x1 -> x0)
                (match (c, out) with
                | x0, x1 -> x1);
              (fun x10 c2 out2 -> ()) () c out;
              str_pretty ")" c out;
              ();
              ()
          | Some x8 ->
              let depth =
                match x8 with
                | x0, x1, x2 -> x2
              in
              let x11 =
                name
                  (match
                     match x8 with
                     | x0, x1, x2 -> x0
                   with
                  | x0 -> x0)
              in
              let x13 =
                match x11 with
                | None ->
                    str_pretty prefix c out;
                    pp
                      (match x8 with
                      | x0, x1, x2 -> x1)
                      c out;
                    let x14 =
                      match depth > 0 with
                      | false ->
                          ();
                          ()
                      | _ ->
                          str_pretty "_" c out;
                          usize_pretty depth c out;
                          ();
                          ()
                    in
                    x14
                | Some x12 ->
                    str_pretty x12 c out;
                    ();
                    ()
              in
              x13
        in
        x9
    | _ ->
        raw
          (match (c, out) with
          | x0, x1 -> x0)
          (match (c, out) with
          | x0, x1 -> x1);
        ()
  in
  x6

and trait_ref_trait_id : trait_ref -> trait_decl_id =
 fun self ->
  (((fun x1 -> x1) ((fun x -> x) self)).trait_decl_ref : trait_decl_ref).id

and fmt_ctx_method_name :
    fmt_ctx -> output -> trait_decl_id -> trait_method_id -> unit =
 fun self out trait_id method_id ->
  let x = fmt_ctx_get_crate self in
  let k =
   fun () ->
    str_pretty "@TraitMethod" self out;
    trait_method_id_pretty method_id self out;
    ();
    ()
  in
  match x with
  | Some x1 -> (
      let x2 =
        (let module I = IdxPrims (TraitDeclId) in
        I.indexed_map_get)
          x1.assoc_item_names trait_id
      in
      let k1 = fun () -> k () in
      match x2 with
      | Some x3 -> (
          let x5 =
            (let module I = IdxPrims (TraitMethodId) in
            I.index_vec_get)
              ((fun x4 -> x4) (x3 : assoc_item_names).methods)
              method_id
          in
          match x5 with
          | Some x6 ->
              trait_item_name_pretty x6 self out;
              ();
              ()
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
  let name_is_full =
    match
      (fun o ->
        match o with
        | None -> true
        | _ -> false)
        short_name
    with
    | false -> false
    | _ ->
        not
          ((fun xs f -> List.exists f xs)
             ((fun x -> x) (self : item_meta).name)
             (fun x2 ->
               let elem =
                 match x2 with
                 | x0 -> x0
               in
               let k = fun () -> false in
               match elem with
               | PeImpl x3 -> (
                   let k1 = fun () -> k () in
                   match x3 with
                   | ImplElemTrait (impl_id, impl_trait, is_negative) -> (
                       match
                         (fun o1 ->
                           match o1 with
                           | Some _ -> true
                           | _ -> false)
                           (trait_impl_short_name c impl_id)
                       with
                       | false -> k1 ()
                       | _ -> true)
                   | _ -> k1 ())
               | _ -> k ()))
  in
  let () =
    match name_is_full with
    | false ->
        str_pretty "// Full name: " c out;
        name_full_name (self : item_meta).name c out;
        (fun x4 c1 out1 -> ()) () c out;
        fmt_ctx_newline c out;
        ()
    | _ -> ()
  in
  unsafe_to_comments c out id;
  (fun x5 c2 out2 -> ()) () c out;
  fmt_ctx_join_with c out (self : item_meta).attr_info.attributes ""
    (fun x7 x8 x9 ->
      let c3 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x0
      in
      let out3 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x1
      in
      let attr =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x2
      in
      match attribute_is_doc_comment attr with
      | false ->
          attribute_pretty attr c3 out3;
          fmt_ctx_newline c3 out3;
          ();
          ()
      | _ ->
          ();
          ());
  let x10 = self.lang_item in
  let () =
    match x10 with
    | Some x11 ->
        str_pretty "#[lang_item(" c out;
        rustc_lang_item_pretty x11 c out;
        str_pretty ")]" c out;
        fmt_ctx_newline c out;
        ()
    | _ -> ()
  in
  let x12 = self.diagnostic_item in
  let () =
    match x12 with
    | Some x13 ->
        str_pretty "#[diagnostic_item(\"" c out;
        string_pretty x13 c out;
        str_pretty "\")]" c out;
        fmt_ctx_newline c out;
        ()
    | _ -> ()
  in
  let () =
    match (self : item_meta).attr_info.public with
    | false -> ()
    | _ ->
        str_pretty "pub " c out;
        ()
  in
  let () =
    match self.is_extern with
    | false -> ()
    | _ ->
        str_pretty "extern " c out;
        ()
  in
  keyword
    (match (c, out) with
    | x0, x1 -> x0)
    (match (c, out) with
    | x0, x1 -> x1);
  (fun x14 c4 out4 -> ()) () c out;
  str_pretty " " c out;
  name_pretty (option_unwrap_or short_name (self : item_meta).name) c out;
  ();
  ()

and generic_params_pretty_bracketed :
    generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  match generic_params_has_explicits self with
  | false ->
      ();
      ()
  | _ ->
      str_pretty "<" c out;
      generic_params_pretty_params self c out;
      (fun x c1 out1 -> ()) () c out;
      str_pretty ">" c out;
      ();
      ()

and generic_params_pretty_where : generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  match generic_params_has_predicates self with
  | false ->
      ();
      ()
  | _ ->
      fmt_ctx_newline c out;
      str_pretty "where" c out;
      let c1 = fmt_ctx_increase_indent c in
      generic_params_pretty_clauses self c1 out true true;
      (fun x c2 out1 -> ()) () c1 out;
      str_pretty "," c out;
      ();
      ()

and rustc_extern_abi_is_rust : rustc_extern_abi -> bool =
 fun self ->
  match self with
  | RustcExternAbiRust -> true
  | _ -> false

and region_binder_pretty_params :
    'a0. 'a0 region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  (fmt_ctx_list region_param_pretty) c out ", " self.binder_regions;
  match
    (fun xs ->
      match xs with
      | [] -> true
      | _ -> false)
      (self : _ region_binder).outlives
  with
  | false ->
      let () =
        match
          (fun xs1 ->
            match xs1 with
            | [] -> true
            | _ -> false)
            ((fun x1 -> x1) ((fun x -> x) self.binder_regions))
        with
        | false ->
            str_pretty " " c out;
            ()
        | _ -> ()
      in
      str_pretty "where " c out;
      fmt_ctx_join_with c out (self : _ region_binder).outlives ", "
        (fun x3 x4 x5 ->
          let c1 =
            match (x3, x4, x5) with
            | x0, x1, x2 -> x0
          in
          let out1 =
            match (x3, x4, x5) with
            | x0, x1, x2 -> x1
          in
          (region_binder_pretty_as_for outlives_pred_pretty)
            (match (x3, x4, x5) with
            | x0, x1, x2 -> x2)
            c1 out1;
          (fun x6 c2 out2 -> ()) () c1 out1;
          ();
          ());
      ();
      ()
  | _ ->
      ();
      ()

and region_binder_pretty_as_for :
    'a0.
    ('a0 -> fmt_ctx -> Format.formatter -> unit) ->
    'a0 region_binder ->
    fmt_ctx ->
    output ->
    unit =
 fun pp self c out ->
  region_binder_pretty_as_for_with self c out (fun x1 x2 x3 ->
      pp
        (match (x1, x2, x3) with
        | x0, x1, x2 -> x2)
        (match (x1, x2, x3) with
        | x0, x1, x2 -> x0)
        (match (x1, x2, x3) with
        | x0, x1, x2 -> x1);
      ();
      ());
  ()

and generic_args_has_explicits : generic_args -> bool =
 fun self ->
  let k = fun () -> true in
  match
    (fun xs ->
      match xs with
      | [] -> true
      | _ -> false)
      ((fun x1 -> x1) ((fun x -> x) (self : generic_args).regions))
  with
  | false -> k ()
  | _ -> (
      match
        (fun xs1 ->
          match xs1 with
          | [] -> true
          | _ -> false)
          ((fun x3 -> x3) ((fun x2 -> x2) (self : generic_args).types))
      with
      | false -> k ()
      | _ ->
          not
            ((fun xs2 ->
               match xs2 with
               | [] -> true
               | _ -> false)
               ((fun x5 -> x5)
                  ((fun x4 -> x4) (self : generic_args).const_generics))))

and generic_args_pretty_explicits : generic_args -> fmt_ctx -> output -> unit =
 fun self c out ->
  let has_regions =
    not
      ((fun xs ->
         match xs with
         | [] -> true
         | _ -> false)
         ((fun x1 -> x1) ((fun x -> x) (self : generic_args).regions)))
  in
  let has_types =
    not
      ((fun xs1 ->
         match xs1 with
         | [] -> true
         | _ -> false)
         ((fun x3 -> x3) ((fun x2 -> x2) (self : generic_args).types)))
  in
  (fmt_ctx_list region_pretty) c out ", " (self : generic_args).regions;
  let () =
    match has_regions with
    | false -> ()
    | _ ->
        let () =
          match has_types with
          | false -> ()
          | _ ->
              str_pretty ", " c out;
              ()
        in
        ()
  in
  (fmt_ctx_list ty_pretty) c out ", " (self : generic_args).types;
  let () =
    match has_regions with
    | false ->
        let () =
          match has_types with
          | false -> ()
          | _ ->
              let x4 = (self : generic_args).const_generics in
              let x6 = (fun x5 -> x5) x4 in
              let x8 = (fun x7 -> x7) x6 in
              let x9 =
                (fun xs2 ->
                  match xs2 with
                  | [] -> true
                  | _ -> false)
                  x8
              in
              let () =
                match x9 with
                | false ->
                    str_pretty ", " c out;
                    ()
                | _ -> ()
              in
              ()
        in
        ()
    | _ ->
        let x10 = (self : generic_args).const_generics in
        let x12 = (fun x11 -> x11) x10 in
        let x14 = (fun x13 -> x13) x12 in
        let x15 =
          (fun xs3 ->
            match xs3 with
            | [] -> true
            | _ -> false)
            x14
        in
        let () =
          match x15 with
          | false ->
              str_pretty ", " c out;
              ()
          | _ -> ()
        in
        ()
  in
  (fmt_ctx_list constant_expr_pretty)
    c out ", " (self : generic_args).const_generics;
  ();
  ()

and generic_args_has_implicits : generic_args -> bool =
 fun self ->
  not
    ((fun xs ->
       match xs with
       | [] -> true
       | _ -> false)
       ((fun x1 -> x1) ((fun x -> x) self.trait_refs)))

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
      let c2 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x1
      in
      let v =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x2
      in
      fmt_ctx_newline c2 out1;
      str_pretty "let " c2 out1;
      let () =
        match v.is_mutable with
        | false -> ()
        | _ ->
            str_pretty "mut " c2 out1;
            ()
      in
      local_id_pretty (v : local).index c2 out1;
      str_pretty ": " c2 out1;
      ty_pretty v.local_ty c2 out1;
      str_pretty "; // " c2 out1;
      let () =
        match local_id_is_zero (v : local).index with
        | false ->
            let () =
              match
                locals_is_return_or_arg (self : _ gexpr_body).locals
                  (v : local).index
              with
              | false ->
                  let () =
                    match
                      (fun o ->
                        match o with
                        | Some _ -> true
                        | _ -> false)
                        (v : local).name
                    with
                    | false ->
                        str_pretty "anonymous local" c2 out1;
                        ()
                    | _ ->
                        str_pretty "local" c2 out1;
                        ()
                  in
                  ()
              | _ ->
                  str_pretty "arg #" c2 out1;
                  usize_pretty (local_id_index (v : local).index) c2 out1;
                  ()
            in
            ()
        | _ ->
            str_pretty "return" c2 out1;
            ()
      in
      let x4 = v.drop_flag_for in
      let () =
        match x4 with
        | Some x5 ->
            str_pretty "; drop flag for " c2 out1;
            place_pretty x5 c2 out1;
            ()
        | _ -> ()
      in
      fmt_ctx_join_with (fmt_ctx_increase_indent c2)
        out1 v.borrowck_constraints "" (fun x7 x8 x9 ->
          let c3 =
            match (x7, x8, x9) with
            | x0, x1, x2 -> x0
          in
          let out2 =
            match (x7, x8, x9) with
            | x0, x1, x2 -> x1
          in
          fmt_ctx_newline c3 out2;
          str_pretty "where " c3 out2;
          place_type_constraint_pretty
            (match (x7, x8, x9) with
            | x0, x1, x2 -> x2)
            c3 out2;
          str_pretty ";" c3 out2;
          ();
          ());
      ();
      ());
  pretty_body
    (match (c1, out, (self : _ gexpr_body).body) with
    | x0, x1, x2 -> x0)
    (match (c1, out, (self : _ gexpr_body).body) with
    | x0, x1, x2 -> x1)
    (match (c1, out, (self : _ gexpr_body).body) with
    | x0, x1, x2 -> x2);
  (fun x10 c4 out3 -> ()) () c1 out;
  ();
  ()

and generic_params_has_predicates : generic_params -> bool =
 fun self ->
  let k = fun () -> true in
  match
    (fun xs ->
      match xs with
      | [] -> true
      | _ -> false)
      ((fun x1 -> x1) ((fun x -> x) self.trait_clauses))
  with
  | false -> k ()
  | _ -> (
      match
        (fun xs1 ->
          match xs1 with
          | [] -> true
          | _ -> false)
          (self : generic_params).outlives
      with
      | false -> k ()
      | _ ->
          not
            ((fun xs2 ->
               match xs2 with
               | [] -> true
               | _ -> false)
               ((fun x3 -> x3) ((fun x2 -> x2) self.trait_type_constraints))))

and builtin_path_elem_is_rust_name : builtin_path_elem -> bool =
 fun self ->
  match self with
  | PeTuple x -> true
  | PeStr -> true
  | PeDropGlue -> true
  | _ -> false

and trait_impl_short_name : fmt_ctx -> trait_impl_id -> name option =
 fun c impl_id ->
  let x = fmt_ctx_short_name c (IdTraitImpl impl_id) in
  match x with
  | Some x1 ->
      let name = x1 in
      bool_then_some
        ((fun xs1 f -> List.exists f xs1)
           ((fun xs n -> List.filteri (fun i _ -> i < n) xs)
              ((fun x2 -> x2) name)
              1)
           (fun x4 ->
             match
               match x4 with
               | x0 -> x0
             with
             | PeIdent (x5, x6) -> true
             | _ -> false))
        name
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
  let x = ty_as_adt sub_ty in
  match x with
  | None ->
      pp sub c out;
      str_pretty "." c out;
      field_id_pretty field_id c out;
      ();
      ()
  | Some x1 ->
      let tref = x1 in
      let x3 =
        match variant_id with
        | None ->
            pp sub c out;
            str_pretty "." c out;
            ();
            ()
        | Some x2 ->
            str_pretty "(" c out;
            pp sub c out;
            str_pretty " as variant " c out;
            fmt_ctx_enum_variant c out (tref : type_decl_ref).id x2;
            (fun x4 c1 out1 -> ()) () c out;
            str_pretty ")." c out;
            ();
            ()
      in
      (fun x5 c2 out2 -> ()) x3 c out;
      fmt_ctx_field_name c out (tref : type_decl_ref).id variant_id field_id;
      (fun x6 c3 out3 -> ()) () c out;
      ();
      ()

and ty_as_adt : ty -> type_decl_ref option =
 fun self -> ty_kind_as_adt (ty_kind self)

and fmt_ctx_enum_variant :
    fmt_ctx -> output -> type_decl_id -> variant_id -> unit =
 fun self out type_id variant_id ->
  type_decl_id_pretty type_id self out;
  str_pretty "::" self out;
  fmt_ctx_enum_variant_name self out type_id variant_id;
  (fun x c out1 -> ()) () self out;
  ();
  ()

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
  let x = fmt_ctx_get_crate self in
  let k =
   fun () ->
    str_pretty "@AssocConst" self out;
    assoc_const_id_pretty const_id self out;
    ();
    ()
  in
  match x with
  | Some x1 -> (
      let x2 =
        (let module I = IdxPrims (TraitDeclId) in
        I.indexed_map_get)
          x1.assoc_item_names trait_id
      in
      let k1 = fun () -> k () in
      match x2 with
      | Some x3 -> (
          let x5 =
            (let module I = IdxPrims (AssocConstId) in
            I.index_vec_get)
              ((fun x4 -> x4) (x3 : assoc_item_names).consts)
              const_id
          in
          match x5 with
          | Some x6 ->
              trait_item_name_pretty x6 self out;
              ();
              ()
          | _ -> k1 ())
      | _ -> k1 ())
  | _ -> k ()

and fmt_ctx_enum_variant_name :
    fmt_ctx -> output -> type_decl_id -> variant_id -> unit =
 fun self out type_id variant_id ->
  let x = fmt_ctx_get_crate self in
  let k =
   fun () ->
    str_pretty "@Variant" self out;
    variant_id_pretty variant_id self out;
    ();
    ()
  in
  match x with
  | Some x1 -> (
      let x2 =
        (let module I = IdxPrims (TypeDeclId) in
        I.indexed_map_get)
          x1.type_decls type_id
      in
      match x2 with
      | Some x3 ->
          let x4 = (x3 : type_decl).kind in
          let x8 =
            match x4 with
            | Struct x5 ->
                str_pretty "_" self out;
                ();
                ()
            | Enum x6 ->
                string_pretty
                  ((let module I = IdxPrims (VariantId) in
                   I.index_vec_index)
                     x6 variant_id)
                    .variant_name
                  self out;
                ();
                ()
            | Union x7 ->
                str_pretty "_" self out;
                ();
                ()
            | _ ->
                str_pretty "@Variant" self out;
                variant_id_pretty variant_id self out;
                ();
                ()
          in
          x8
      | _ -> k ())
  | _ -> k ()

and fmt_ctx_field_name :
    fmt_ctx -> output -> type_decl_id -> variant_id option -> field_id -> unit =
 fun self out type_id opt_variant_id field_id ->
  let x = fmt_ctx_get_crate self in
  let k =
   fun () ->
    field_id_pretty field_id self out;
    ();
    ()
  in
  match x with
  | Some x1 -> (
      let x2 =
        (let module I = IdxPrims (TypeDeclId) in
        I.indexed_map_get)
          x1.type_decls type_id
      in
      match x2 with
      | Some x3 ->
          let x4 = (x3 : type_decl).kind in
          let x8 =
            match x4 with
            | Struct x5 ->
                let fields = x5 in
                let x9 =
                  (let module I = IdxPrims (FieldId) in
                  I.index_vec_index)
                    fields field_id
                in
                let x10 = x9.field_name in
                string_pretty x10 self out;
                ();
                ()
            | Enum x6 ->
                let variants = x6 in
                let x12 =
                  match opt_variant_id with
                  | Some x11 ->
                      string_pretty
                        ((let module I = IdxPrims (FieldId) in
                         I.index_vec_index)
                           ((let module I = IdxPrims (VariantId) in
                            I.index_vec_index)
                              variants x11)
                             .fields
                           field_id)
                          .field_name
                        self out;
                      ();
                      ()
                  | _ ->
                      field_id_pretty field_id self out;
                      ();
                      ()
                in
                x12
            | Union x7 ->
                let fields1 = x7 in
                let x13 =
                  (let module I = IdxPrims (FieldId) in
                  I.index_vec_index)
                    fields1 field_id
                in
                let x14 = x13.field_name in
                string_pretty x14 self out;
                ();
                ()
            | _ ->
                field_id_pretty field_id self out;
                ();
                ()
          in
          x8
      | _ -> k ())
  | _ -> k ()

and lifetime_mutability_is_mutable : lifetime_mutability -> bool =
 fun self ->
  match self with
  | LtMutable -> true
  | _ -> false

and operand_ty : operand -> ty =
 fun self ->
  let x5 =
    match self with
    | Copy (x, x1) ->
        let place = x in
        let x6 = place_ty place in
        x6
    | Read x2 ->
        let place1 = x2 in
        let x7 = place_ty place1 in
        x7
    | Move x3 ->
        let place2 = x3 in
        let x8 = place_ty place2 in
        x8
    | Constant x4 -> constant_expr_ty x4
  in
  x5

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
    (fun x4 -> x4)
      ((fun xs f -> List.filter f xs)
         ((fun x1 -> x1)
            ((fun x -> x) (on_unwind : Generated_LlbcAst.block).statements))
         (fun x3 ->
           llbc_statement_is_printed
             (match x3 with
             | x0 -> x0)
             c))
  in
  let x5 =
    match
      (fun xs1 ->
        match xs1 with
        | [] -> true
        | _ -> false)
        statements
    with
    | false ->
        fmt_ctx_newline c out;
        str_pretty "↳⚡ " c out;
        fmt_ctx_join_with
          (fmt_ctx_increase_indent c)
          out
          ((List.mapi (fun i x8 -> (i, x8)))
             ((fun x7 -> x7) ((fun x6 -> x6) statements)))
          ""
          (fun x10 x11 x12 ->
            let c1 =
              match (x10, x11, x12) with
              | x0, x1, x2 -> x0
            in
            let out1 =
              match (x10, x11, x12) with
              | x0, x1, x2 -> x1
            in
            let x13 =
              match (x10, x11, x12) with
              | x0, x1, x2 -> x2
            in
            let () =
              match
                (match x13 with
                | x0, x1 -> x0)
                > 0
              with
              | false -> ()
              | _ ->
                  fmt_ctx_newline c1 out1;
                  ()
            in
            (ref_pretty llbc_statement_pretty)
              (match x13 with
              | x0, x1 -> x1)
              c1 out1;
            ();
            ());
        ();
        ()
    | _ ->
        ();
        ()
  in
  x5

and switch_data_as_if : switch_data -> (branch_id * branch_id) option =
 fun self ->
  let x = self.scrutinee in
  match x with
  | SwitchValue x1 -> (
      let x2 = ty_kind (operand_ty x1) in
      let x4 =
        match x2 with
        | TScalar x3 ->
            let x5 =
              match x3 with
              | TBool -> true
              | _ -> false
            in
            x5
        | _ -> false
      in
      let k = fun x6 -> x6 in
      match x4 with
      | false -> k None
      | _ -> (
          let branch_for =
           fun x8 ->
            option_or
              ((fun xs f -> List.find_map f xs)
                 ((fun x10 -> x10) ((fun x9 -> x9) self.branches))
                 (fun x12 ->
                   let x13 =
                     match x12 with
                     | x0 -> x0
                   in
                   let x14 =
                     constant_expr_kind
                       (match x13 with
                       | x0, x1 -> x0)
                   in
                   let k1 = fun () -> None in
                   match x14 with
                   | CBool x15 -> (
                       match
                         x15
                         =
                         match x8 with
                         | x0 -> x0
                       with
                       | false -> k1 ()
                       | _ ->
                           Some
                             (match x13 with
                             | x0, x1 -> x1))
                   | _ -> k1 ()))
              self.fallback
          in
          let x16 =
            ( branch_for
                (match true with
                | x0 -> x0),
              branch_for
                (match false with
                | x0 -> x0) )
          in
          let k2 = fun () -> k None in
          match
            match x16 with
            | x0, x1 -> x0
          with
          | Some x17 -> (
              match
                match x16 with
                | x0, x1 -> x1
              with
              | Some x18 -> Some (x17, x18)
              | _ -> k2 ())
          | _ -> k2 ()))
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
       ((fun x1 -> x1) ((fun x -> x) branches)))
    ""
    (fun x3 x4 x5 ->
      let c1 =
        match (x3, x4, x5) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x3, x4, x5) with
        | x0, x1, x2 -> x1
      in
      let x6 =
        match (x3, x4, x5) with
        | x0, x1, x2 -> x2
      in
      let branch_id =
        match x6 with
        | x0, x1 -> x0
      in
      let cases =
        (fun x11 -> x11)
          ((fun xs f -> List.filter f xs)
             ((fun x8 -> x8) ((fun x7 -> x7) data.branches))
             (fun x10 ->
               (fun a b -> a = b)
                 (match
                    match x10 with
                    | x0 -> x0
                  with
                 | x0, x1 -> x1)
                 branch_id))
      in
      fmt_ctx_newline c1 out1;
      fmt_ctx_join_with c1 out1 cases " | " (fun x13 x14 x15 ->
          let c2 =
            match (x13, x14, x15) with
            | x0, x1, x2 -> x0
          in
          let out2 =
            match (x13, x14, x15) with
            | x0, x1, x2 -> x1
          in
          pretty_case
            (match
               ( c2,
                 out2,
                 match
                   match (x13, x14, x15) with
                   | x0, x1, x2 -> x2
                 with
                 | x0, x1 -> x0 )
             with
            | x0, x1, x2 -> x0)
            (match
               ( c2,
                 out2,
                 match
                   match (x13, x14, x15) with
                   | x0, x1, x2 -> x2
                 with
                 | x0, x1 -> x0 )
             with
            | x0, x1, x2 -> x1)
            (match
               ( c2,
                 out2,
                 match
                   match (x13, x14, x15) with
                   | x0, x1, x2 -> x2
                 with
                 | x0, x1 -> x0 )
             with
            | x0, x1, x2 -> x2);
          (fun x16 c3 out3 -> ()) () c2 out2;
          ();
          ());
      let () =
        match (fun a1 b1 -> a1 = b1) data.fallback (Some branch_id) with
        | false ->
            let () =
              match
                (fun xs1 ->
                  match xs1 with
                  | [] -> true
                  | _ -> false)
                  cases
              with
              | false -> ()
              | _ ->
                  let x17 =
                    (fun xs2 ->
                      match xs2 with
                      | [] -> true
                      | _ -> false)
                      cases
                  in
                  let () =
                    match x17 with
                    | false ->
                        str_pretty " | " c1 out1;
                        ()
                    | _ -> ()
                  in
                  str_pretty "_" c1 out1;
                  ()
            in
            ()
        | _ ->
            let x18 =
              (fun xs3 ->
                match xs3 with
                | [] -> true
                | _ -> false)
                cases
            in
            let () =
              match x18 with
              | false ->
                  str_pretty " | " c1 out1;
                  ()
              | _ -> ()
            in
            str_pretty "_" c1 out1;
            ()
      in
      str_pretty " => {" c1 out1;
      llbc_block_pretty
        (match x6 with
        | x0, x1 -> x1)
        (fmt_ctx_increase_indent c1)
        out1;
      fmt_ctx_newline c1 out1;
      str_pretty "}," c1 out1;
      ();
      ());
  ();
  ()

and trait_clause_id_format_as_required :
    trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "TraitClause" c out;
  trait_clause_id_pretty self c out;
  ();
  ()

and region_binder_trait_decl_ref_format_as_pred :
    trait_decl_ref region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  region_binder_pretty_as_for_with self c out (fun x1 x2 x3 ->
      let c1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x1
      in
      str_pretty "(" c1 out1;
      trait_decl_ref_format_as_pred
        (match (x1, x2, x3) with
        | x0, x1, x2 -> x2)
        c1 out1;
      (fun x4 c2 out2 -> ()) () c1 out1;
      str_pretty ")" c1 out1;
      ();
      ());
  ()

and name_full_name : name -> fmt_ctx -> output -> unit =
 fun self c out ->
  fmt_ctx_join_with (fmt_ctx_no_generics c) out
    ((fun x -> x) self)
    "::"
    (fun x2 x3 x4 ->
      let c1 =
        match (x2, x3, x4) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x2, x3, x4) with
        | x0, x1, x2 -> x1
      in
      let elem =
        match (x2, x3, x4) with
        | x0, x1, x2 -> x2
      in
      let x6 =
        match elem with
        | PeImpl x5 ->
            impl_elem_pretty x5 c1 out1;
            ();
            ()
        | _ ->
            path_elem_pretty elem c1 out1;
            ();
            ()
      in
      (fun x7 c2 out2 -> ()) x6 c1 out1;
      ();
      ());
  ();
  ()

and unsafe_to_comments : fmt_ctx -> output -> item_id -> unit =
 fun c out id ->
  let k =
   fun () ->
    ();
    ()
  in
  match fmt_ctx_include_safety c with
  | false -> k ()
  | _ -> (
      let x = fmt_ctx_get_crate c in
      let k1 = fun () -> k () in
      match x with
      | Some x1 -> (
          let tr = x1 in
          let x2 = translated_crate_get_item tr id in
          match x2 with
          | Some x3 ->
              let item = x3 in
              let x5 =
                match item with
                | ItemFun x4 ->
                    let x6 =
                      match fun_decl_is_unsafe_to_call x4 tr with
                      | false -> false
                      | _ -> true
                    in
                    x6
                | _ -> false
              in
              let x8 =
                match item with
                | ItemGlobal x7 ->
                    let x9 =
                      match global_decl_is_unsafe_to_access x7 tr with
                      | false -> false
                      | _ -> true
                    in
                    x9
                | _ -> false
              in
              let x11 =
                match item with
                | ItemTraitDecl x10 ->
                    let x12 =
                      match trait_decl_is_unsafe_to_implement x10 tr with
                      | false -> false
                      | _ -> true
                    in
                    x12
                | _ -> false
              in
              fmt_ctx_join_with c out
                ((fun xs f -> List.filter f xs)
                   ((fun x13 -> x13)
                      [
                        ("declare", item_ref_is_unsafe_to_declare item tr);
                        ("call", x5);
                        ("access", x8);
                        ("implement", x11);
                      ])
                   (fun x15 ->
                     match
                       match x15 with
                       | x0 -> x0
                     with
                     | x0, x1 -> x1))
                ""
                (fun x17 x18 x19 ->
                  let c1 =
                    match (x17, x18, x19) with
                    | x0, x1, x2 -> x0
                  in
                  let out1 =
                    match (x17, x18, x19) with
                    | x0, x1, x2 -> x1
                  in
                  str_pretty "// unsafe to " c1 out1;
                  (ref_pretty str_pretty)
                    (match
                       match (x17, x18, x19) with
                       | x0, x1, x2 -> x2
                     with
                    | x0, x1 -> x0)
                    c1 out1;
                  fmt_ctx_newline c1 out1;
                  ();
                  ());
              ();
              ()
          | _ -> k1 ())
      | _ -> k1 ())

and trait_decl_ref_format_as_impl : trait_decl_ref -> fmt_ctx -> output -> unit
    =
 fun self c out ->
  let x = trait_decl_ref_split_self self in
  let self_ty =
    match x with
    | x0, x1 -> x0
  in
  let pred =
    match x with
    | x0, x1 -> x1
  in
  let x2 =
    match self_ty with
    | None ->
        trait_decl_ref_pretty pred c out;
        ();
        ()
    | Some x1 ->
        trait_decl_ref_pretty pred c out;
        str_pretty " for " c out;
        ty_pretty x1 c out;
        ();
        ()
  in
  x2

and trait_clause_id_format_as_implied :
    trait_clause_id -> fmt_ctx -> output -> unit =
 fun self c out ->
  str_pretty "ImpliedClause" c out;
  trait_clause_id_pretty self c out;
  ();
  ()

and fmt_ctx_assoc_type_name :
    fmt_ctx -> output -> trait_decl_id -> assoc_type_id -> unit =
 fun self out trait_id type_id ->
  let x = fmt_ctx_get_crate self in
  let k =
   fun () ->
    str_pretty "@AssocType" self out;
    assoc_type_id_pretty type_id self out;
    ();
    ()
  in
  match x with
  | Some x1 -> (
      let x2 =
        (let module I = IdxPrims (TraitDeclId) in
        I.indexed_map_get)
          x1.assoc_item_names trait_id
      in
      let k1 = fun () -> k () in
      match x2 with
      | Some x3 -> (
          let x5 =
            (let module I = IdxPrims (AssocTypeId) in
            I.index_vec_get)
              ((fun x4 -> x4) (x3 : assoc_item_names).types)
              type_id
          in
          match x5 with
          | Some x6 ->
              trait_item_name_pretty x6 self out;
              ();
              ()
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
  let x = fmt_ctx_get_crate c in
  match x with
  | Some x1 -> (
      let x2 =
        (let module I = IdxPrims (TypeDeclId) in
        I.indexed_map_get)
          x1.type_decls (vtable : type_decl_ref).id
      in
      let k = fun x4 -> x4 in
      match x2 with
      | Some x3 -> (
          let decl = x3 in
          let x5 = (decl : type_decl).kind in
          let k1 = fun x7 -> k x7 in
          match x5 with
          | Struct x6 -> (
              let x8 = (decl : type_decl).src in
              let k2 = fun x9 -> k1 x9 in
              match x8 with
              | VTableType (dyn_predicate, field_map, supertrait_map) -> (
                  let x14 =
                    (fun xs f -> List.find_opt f xs)
                      ((let module I = IdxPrims (FieldId) in
                       I.index_slice_slice_iter_enumerated)
                         ((fun x11 -> x11) ((fun x10 -> x10) field_map)))
                      (fun x13 ->
                        (fun a b -> a = b)
                          (match
                             match x13 with
                             | x0 -> x0
                           with
                          | x0, x1 -> x1)
                          field)
                  in
                  match x14 with
                  | Some x15 ->
                      option_map
                        ((let module I = IdxPrims (FieldId) in
                         I.index_vec_get)
                           ((fun x16 -> x16) x6)
                           (match x15 with
                           | x0, x1 -> x0))
                        (fun x18 ->
                          (match x18 with
                          | x0 -> x0)
                            .field_name)
                  | _ -> k2 None)
              | _ -> k2 None)
          | _ -> k1 None)
      | _ -> k None)
  | _ -> None

and fmt_ctx_short_name : fmt_ctx -> item_id -> name option =
 fun self id ->
  let x = fmt_ctx_get_crate self in
  match x with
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
  match
    (fun xs ->
      match xs with
      | [] -> true
      | _ -> false)
      ((fun x1 -> x1) ((fun x -> x) (self : generic_params).regions))
  with
  | false -> k ()
  | _ -> (
      match
        (fun xs1 ->
          match xs1 with
          | [] -> true
          | _ -> false)
          ((fun x3 -> x3) ((fun x2 -> x2) (self : generic_params).types))
      with
      | false -> k ()
      | _ ->
          not
            ((fun xs2 ->
               match xs2 with
               | [] -> true
               | _ -> false)
               ((fun x5 -> x5)
                  ((fun x4 -> x4) (self : generic_params).const_generics))))

and generic_params_pretty_params : generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  let has_regions =
    not
      ((fun xs ->
         match xs with
         | [] -> true
         | _ -> false)
         ((fun x1 -> x1) ((fun x -> x) (self : generic_params).regions)))
  in
  let has_types =
    not
      ((fun xs1 ->
         match xs1 with
         | [] -> true
         | _ -> false)
         ((fun x3 -> x3) ((fun x2 -> x2) (self : generic_params).types)))
  in
  (fmt_ctx_list region_param_pretty) c out ", " (self : generic_params).regions;
  let () =
    match has_regions with
    | false -> ()
    | _ ->
        let () =
          match has_types with
          | false -> ()
          | _ ->
              str_pretty ", " c out;
              ()
        in
        ()
  in
  (fmt_ctx_list type_param_pretty) c out ", " (self : generic_params).types;
  let () =
    match has_regions with
    | false ->
        let () =
          match has_types with
          | false -> ()
          | _ ->
              let x4 = (self : generic_params).const_generics in
              let x6 = (fun x5 -> x5) x4 in
              let x8 = (fun x7 -> x7) x6 in
              let x9 =
                (fun xs2 ->
                  match xs2 with
                  | [] -> true
                  | _ -> false)
                  x8
              in
              let () =
                match x9 with
                | false ->
                    str_pretty ", " c out;
                    ()
                | _ -> ()
              in
              ()
        in
        ()
    | _ ->
        let x10 = (self : generic_params).const_generics in
        let x12 = (fun x11 -> x11) x10 in
        let x14 = (fun x13 -> x13) x12 in
        let x15 =
          (fun xs3 ->
            match xs3 with
            | [] -> true
            | _ -> false)
            x14
        in
        let () =
          match x15 with
          | false ->
              str_pretty ", " c out;
              ()
          | _ -> ()
        in
        ()
  in
  (fmt_ctx_list const_generic_param_pretty)
    c out ", " (self : generic_params).const_generics;
  ();
  ()

and generic_params_pretty_clauses :
    generic_params -> fmt_ctx -> output -> bool -> bool -> unit =
 fun self c out first multiline ->
  let sep =
    match multiline with
    | false -> ", "
    | _ -> ","
  in
  let n_trait_clauses =
    List.length ((fun x1 -> x1) ((fun x -> x) self.trait_clauses))
  in
  fmt_ctx_join_with c out
    ((List.mapi (fun i x5 -> (i, x5)))
       ((fun x4 -> x4) ((fun x3 -> x3) ((fun x2 -> x2) self.trait_clauses))))
    ""
    (fun x7 x8 x9 ->
      let c1 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x1
      in
      let x10 =
        match (x7, x8, x9) with
        | x0, x1, x2 -> x2
      in
      let () =
        match first with
        | false ->
            str_pretty sep c1 out1;
            ()
        | _ ->
            let () =
              match
                (match x10 with
                | x0, x1 -> x0)
                > 0
              with
              | false -> ()
              | _ ->
                  str_pretty sep c1 out1;
                  ()
            in
            ()
      in
      let () =
        match multiline with
        | false -> ()
        | _ ->
            fmt_ctx_newline c1 out1;
            ()
      in
      trait_param_pretty
        (match x10 with
        | x0, x1 -> x1)
        c1 out1;
      ();
      ());
  fmt_ctx_join_with c out
    ((List.mapi (fun i1 x13 -> (i1, x13)))
       ((fun x12 -> x12) ((fun x11 -> x11) (self : generic_params).outlives)))
    ""
    (fun x15 x16 x17 ->
      let c2 =
        match (x15, x16, x17) with
        | x0, x1, x2 -> x0
      in
      let out2 =
        match (x15, x16, x17) with
        | x0, x1, x2 -> x1
      in
      let x18 =
        match (x15, x16, x17) with
        | x0, x1, x2 -> x2
      in
      let i2 =
        match x18 with
        | x0, x1 -> x0
      in
      let () =
        match first with
        | false ->
            str_pretty sep c2 out2;
            ()
        | _ ->
            let () =
              match n_trait_clauses + i2 > 0 with
              | false -> ()
              | _ ->
                  str_pretty sep c2 out2;
                  ()
            in
            ()
      in
      let () =
        match multiline with
        | false -> ()
        | _ ->
            fmt_ctx_newline c2 out2;
            ()
      in
      str_pretty "Outlives" c2 out2;
      usize_pretty i2 c2 out2;
      str_pretty ": (" c2 out2;
      (region_binder_pretty_as_for outlives_pred_pretty)
        (match x18 with
        | x0, x1 -> x1)
        c2 out2;
      (fun x19 c3 out3 -> ()) () c2 out2;
      str_pretty ")" c2 out2;
      ();
      ());
  fmt_ctx_join_with c out
    ((List.mapi (fun i3 x23 -> (i3, x23)))
       ((fun x22 -> x22)
          ((fun x21 -> x21) ((fun x20 -> x20) self.trait_type_constraints))))
    ""
    (fun x25 x26 x27 ->
      let c4 =
        match (x25, x26, x27) with
        | x0, x1, x2 -> x0
      in
      let out4 =
        match (x25, x26, x27) with
        | x0, x1, x2 -> x1
      in
      let x28 =
        match (x25, x26, x27) with
        | x0, x1, x2 -> x2
      in
      let i4 =
        match x28 with
        | x0, x1 -> x0
      in
      let () =
        match first with
        | false ->
            str_pretty sep c4 out4;
            ()
        | _ ->
            let () =
              match
                n_trait_clauses
                + List.length (self : generic_params).outlives
                + i4
                > 0
              with
              | false -> ()
              | _ ->
                  str_pretty sep c4 out4;
                  ()
            in
            ()
      in
      let () =
        match multiline with
        | false -> ()
        | _ ->
            fmt_ctx_newline c4 out4;
            ()
      in
      str_pretty "TypeConstraint" c4 out4;
      usize_pretty i4 c4 out4;
      str_pretty ": " c4 out4;
      (region_binder_pretty_as_for trait_type_constraint_pretty)
        (match x28 with
        | x0, x1 -> x1)
        c4 out4;
      (fun x29 c5 out5 -> ()) () c4 out4;
      ();
      ());
  ();
  ()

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
  (fun x c2 out1 -> ()) () c1 out;
  pretty_inner
    (match (c1, out, (self : _ region_binder).binder_value) with
    | x0, x1, x2 -> x0)
    (match (c1, out, (self : _ region_binder).binder_value) with
    | x0, x1, x2 -> x1)
    (match (c1, out, (self : _ region_binder).binder_value) with
    | x0, x1, x2 -> x2);
  (fun x1 c3 out2 -> ()) () c1 out;
  ();
  ()

and bool_then_some : 'a0. bool -> 'a0 -> 'a0 option =
 fun self t ->
  match self with
  | false -> None
  | _ -> Some t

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
      let x =
        match is_mut with
        | false -> not is_safe
        | _ -> true
      in
      x
  | NamedConst -> false
  | AnonConst -> false
  | VTableGlobal -> false

and trait_decl_is_unsafe_to_implement : trait_decl -> translated_crate -> bool =
 fun self _krate -> (self : trait_decl).is_unsafe

and option_map : 'a0 'a1. 'a0 option -> ('a0 -> 'a1) -> 'a1 option =
 fun self f ->
  match self with
  | None -> None
  | Some x ->
      Some
        (f
           (match x with
           | x0 -> x0))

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

and llbc_statement_is_printed : Generated_LlbcAst.statement -> fmt_ctx -> bool =
 fun self c ->
  let hidden =
    match fmt_ctx_hide_storage_statements c with
    | false -> false
    | _ ->
        let hidden1 =
          match
            llbc_statement_kind_is_storage_live
              (self : Generated_LlbcAst.statement).kind
          with
          | false ->
              llbc_statement_kind_is_storage_dead
                (self : Generated_LlbcAst.statement).kind
          | _ -> true
        in
        hidden1
  in
  match hidden with
  | false ->
      let x =
        match
          llbc_statement_kind_is_nop (self : Generated_LlbcAst.statement).kind
        with
        | false -> false
        | _ ->
            (fun xs ->
              match xs with
              | [] -> true
              | _ -> false)
              (self : Generated_LlbcAst.statement).comments_before
      in
      not x
  | _ -> false

and de_bruijn_id_index : de_bruijn_id -> int = fun self -> (fun x -> x) self

and region_is_erased : region -> bool =
 fun self ->
  match self with
  | RErased -> true
  | _ -> false

and region_binder_pretty_for :
    'a0. 'a0 region_binder -> fmt_ctx -> output -> unit =
 fun self c out ->
  let has_params =
    match
      (fun xs ->
        match xs with
        | [] -> true
        | _ -> false)
        ((fun x1 -> x1) ((fun x -> x) self.binder_regions))
    with
    | false -> true
    | _ ->
        not
          ((fun xs1 ->
             match xs1 with
             | [] -> true
             | _ -> false)
             (self : _ region_binder).outlives)
  in
  match has_params with
  | false ->
      ();
      ()
  | _ ->
      str_pretty "for<" c out;
      region_binder_pretty_params self c out;
      (fun x2 c1 out1 -> ()) () c out;
      str_pretty "> " c out;
      ();
      ()

and variant_layout_pretty_variant :
    variant_layout -> fmt_ctx -> output -> variant_id -> unit =
 fun self c out variant_id ->
  str_pretty "{" c out;
  let c1 = fmt_ctx_increase_indent c in
  fmt_ctx_join_with c1 out
    ((let module I = IdxPrims (FieldId) in
     I.index_slice_slice_iter_enumerated)
       ((fun x1 -> x1) ((fun x -> x) self.field_offsets)))
    ""
    (fun x3 x4 x5 ->
      let c2 =
        match (x3, x4, x5) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x3, x4, x5) with
        | x0, x1, x2 -> x1
      in
      let x6 =
        match (x3, x4, x5) with
        | x0, x1, x2 -> x2
      in
      fmt_ctx_newline c2 out1;
      str_pretty "offset of " c2 out1;
      fmt_ctx_current_field_name c2 out1 variant_id
        (match x6 with
        | x0, x1 -> x0);
      (fun x7 c3 out2 -> ()) () c2 out1;
      str_pretty ": " c2 out1;
      offset_expr_pretty
        (match x6 with
        | x0, x1 -> x1)
        c2 out1;
      str_pretty "," c2 out1;
      ();
      ());
  fmt_ctx_newline c1 out;
  str_pretty "inhabited: " c1 out;
  inhabited_predicate_pretty (self : variant_layout).inhabited c1 out;
  str_pretty "," c1 out;
  fmt_ctx_newline c1 out;
  str_pretty "tagger: [" c1 out;
  fmt_ctx_join_with c1 out self.tagger ", " (fun x9 x10 x11 ->
      let c4 =
        match (x9, x10, x11) with
        | x0, x1, x2 -> x0
      in
      let out3 =
        match (x9, x10, x11) with
        | x0, x1, x2 -> x1
      in
      let x12 =
        match (x9, x10, x11) with
        | x0, x1, x2 -> x2
      in
      u64_pretty
        (match x12 with
        | x0, x1 -> x0)
        c4 out3;
      str_pretty " := " c4 out3;
      integer_value_pretty
        (match x12 with
        | x0, x1 -> x1)
        c4 out3;
      ();
      ());
  str_pretty "]," c1 out;
  fmt_ctx_newline c out;
  str_pretty "}" c out;
  ();
  ()

and constant_expr_format_as_match_pattern :
    constant_expr -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x = constant_expr_kind self in
  match x with
  | CDiscriminant (x1, x2) ->
      fmt_ctx_enum_variant c out (x1 : type_decl_ref).id x2;
      ()
  | _ ->
      constant_expr_pretty self c out;
      ();
      ()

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
  (fun x c2 out1 -> ()) () c1 out;
  pretty_inner
    (match (c1, out, (self : _ binder).binder_value) with
    | x0, x1, x2 -> x0)
    (match (c1, out, (self : _ binder).binder_value) with
    | x0, x1, x2 -> x1)
    (match (c1, out, (self : _ binder).binder_value) with
    | x0, x1, x2 -> x2);
  (fun x1 c3 out2 -> ()) () c1 out;
  ();
  ()

and poly_trait_ref_trait_proof :
    poly_trait_ref -> trait_clause_id -> fmt_ctx -> output -> unit =
 fun self id c out ->
  region_binder_pretty_as_for_with self c out (fun x1 x2 x3 ->
      let c1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x0
      in
      let out1 =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x1
      in
      let trait_ref =
        match (x1, x2, x3) with
        | x0, x1, x2 -> x2
      in
      str_pretty "proof " c1 out1;
      trait_clause_id_format_as_implied id c1 out1;
      (fun x4 c2 out2 -> ()) () c1 out1;
      str_pretty ": (" c1 out1;
      trait_decl_ref_format_as_pred
        ((fun x6 -> x6) ((fun x5 -> x5) trait_ref)).trait_decl_ref c1 out1;
      (fun x7 c3 out3 -> ()) () c1 out1;
      str_pretty ") = " c1 out1;
      trait_ref_pretty trait_ref c1 out1;
      ();
      ());
  ()

and item_ref_item_meta : item_ref -> item_meta =
 fun self ->
  let x5 =
    match self with
    | ItemType x -> (x : type_decl).item_meta
    | ItemFun x1 -> (x1 : fun_decl).item_meta
    | ItemGlobal x2 -> (x2 : global_decl).item_meta
    | ItemTraitDecl x3 -> (x3 : trait_decl).item_meta
    | ItemTraitImpl x4 -> (x4 : trait_impl).item_meta
  in
  x5

and item_meta_is_unsafe_to_declare : item_meta -> bool =
 fun self ->
  match self.is_extern with
  | false ->
      (fun xs f -> List.exists f xs)
        ((fun x1 -> x1) ((fun x -> x) (self : item_meta).attr_info.attributes))
        (fun x3 ->
          attribute_is_unsafe_to_apply
            (match x3 with
            | x0 -> x0))
  | _ -> true

and fun_decl_is_unsafe_to_declare : fun_decl -> translated_crate -> bool =
 fun self _krate ->
  let x1 =
    match (self : fun_decl).src with
    | GlobalInitializerFun x -> true
    | _ -> false
  in
  match x1 with
  | false -> item_meta_is_unsafe_to_declare (self : fun_decl).item_meta
  | _ -> false

and global_decl_is_unsafe_to_declare : global_decl -> translated_crate -> bool =
 fun self _krate ->
  item_meta_is_unsafe_to_declare (self : global_decl).item_meta

and trait_impl_is_unsafe_to_declare : trait_impl -> translated_crate -> bool =
 fun self _krate ->
  match (self : trait_impl).is_unsafe with
  | false -> item_meta_is_unsafe_to_declare (self : trait_impl).item_meta
  | _ -> true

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
  let self_ty =
    match x with
    | x0, x1 -> x0
  in
  let pred =
    match x with
    | x0, x1 -> x1
  in
  let x2 =
    match self_ty with
    | None ->
        trait_decl_ref_pretty pred c out;
        ();
        ()
    | Some x1 ->
        ty_pretty x1 c out;
        str_pretty ": " c out;
        trait_decl_ref_pretty pred c out;
        ();
        ()
  in
  x2

and generic_params_pretty_single_line :
    generic_params -> fmt_ctx -> output -> unit =
 fun self c out ->
  match generic_params_is_empty self with
  | false ->
      str_pretty "<" c out;
      generic_params_pretty_params self c out;
      (fun x c1 out1 -> ()) () c out;
      generic_params_pretty_clauses self c out
        (not (generic_params_has_explicits self))
        false;
      (fun x1 c2 out2 -> ()) () c out;
      str_pretty ">" c out;
      ();
      ()
  | _ ->
      ();
      ()

and type_decl_ref_new :
    type_decl_id -> generic_args -> builtin_adt option -> type_decl_ref =
 fun id generics builtin ->
  ({ id; generics = (fun x -> x) generics; builtin } : type_decl_ref)

and trait_ref_dyn_clause_id : trait_ref -> trait_clause_id =
 fun self ->
  let x2 = ((fun x1 -> x1) ((fun x -> x) self) : trait_ref_contents).kind in
  let k = fun () -> failwith "unreachable" in
  match x2 with
  | Clause (x3, x4) -> (
      match x3 with
      | Bound (x8, x9) -> x9
      | _ -> k ())
  | ParentClause (x5, x6, x7) -> trait_ref_dyn_clause_id x5
  | _ -> k ()

and trait_ref_dyn_clause_path : trait_ref -> fmt_ctx -> output -> unit =
 fun self c out ->
  let x2 = ((fun x1 -> x1) ((fun x -> x) self) : trait_ref_contents).kind in
  match x2 with
  | ParentClause (x3, x4, x5) ->
      trait_clause_id_format_as_implied x4 c out;
      (fun x6 c1 out1 -> ()) () c out;
      str_pretty "::" c out;
      trait_ref_dyn_clause_path x3 c out;
      (fun x7 c2 out2 -> ()) () c out;
      ();
      ()
  | _ ->
      ();
      ()

and generic_params_is_empty : generic_params -> bool =
 fun self -> generic_params_len self = 0

and generic_params_len : generic_params -> int =
 fun self ->
  List.length ((fun x1 -> x1) ((fun x -> x) (self : generic_params).regions))
  + List.length ((fun x3 -> x3) ((fun x2 -> x2) (self : generic_params).types))
  + List.length
      ((fun x5 -> x5) ((fun x4 -> x4) (self : generic_params).const_generics))
  + List.length ((fun x7 -> x7) ((fun x6 -> x6) self.trait_clauses))
  + List.length (self : generic_params).outlives
  + List.length ((fun x9 -> x9) ((fun x8 -> x8) self.trait_type_constraints))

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
      | RustcAttributeKindTargetFeature (features, attr_span, was_forced) -> (
          match was_forced with
          | false -> k1 ()
          | _ -> true)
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
