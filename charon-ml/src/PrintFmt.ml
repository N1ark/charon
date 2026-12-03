(** The pretty-printer. *)

open Values
open Meta
open Types
open Expressions
open GAst
open TypesUtils
open GAstUtils
open PrintUtils
include Generated_PrintFmt

let rec ty_to_string env ty = pp_to_string (fun fmt -> pp_ty env fmt ty)

and pp_match_pattern (env : fmt_env) (fmt : Format.formatter)
    (cv : constant_expr) : unit =
  match cv.kind with
  | CDiscriminant ({ id = type_id; _ }, variant_id) ->
      pp_adt_variant env type_id fmt variant_id
  | _ -> pp_constant_expr env fmt cv

and constant_expr_to_string env cv =
  pp_to_string (fun fmt -> pp_constant_expr env fmt cv)

(** Formats the projection of field [fid] of [sub], which has type [sub_ty]. *)
and pp_field_projection (env : fmt_env) (sub : string) (sub_ty : ty)
    (fmt : Format.formatter) (opt_variant_id : variant_id option)
    (fid : field_id) : unit =
  (* The type of the sub-place tells us which declaration the field comes
     from. *)
  let adt = ty_as_opt_adt sub_ty in
  let field_name =
    match
      Option.bind adt (fun adt ->
          adt_field_to_string env adt.id opt_variant_id fid)
    with
    | Some field_name -> field_name
    | None -> FieldId.to_string fid
  in
  match (opt_variant_id, adt) with
  | None, _ -> Format.fprintf fmt "%s.%s" sub field_name
  | Some variant_id, Some adt ->
      Format.fprintf fmt "(%s as variant %a).%s" sub
        (pp_adt_variant env adt.id)
        variant_id field_name
  | Some variant_id, None ->
      Format.fprintf fmt "(%s as variant %s).%s" sub
        (variant_id_to_pretty_string variant_id)
        field_name

and region_to_string env region = region_to_string_with ty_to_string env region

and trait_ref_to_string env (tr : trait_ref) =
  pp_to_string (fun fmt -> pp_trait_ref env fmt tr)

and pp_trait_decl_ref_as_impl (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref) : unit =
  match tr.generics.types with
  | self_ty :: types ->
      let generics = { tr.generics with types } in
      Format.fprintf fmt "%a for %a" (pp_trait_decl_ref env)
        { tr with generics } (pp_ty env) self_ty
  | [] -> pp_trait_decl_ref env fmt tr

and pp_trait_decl_ref_as_pred (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref) : unit =
  match tr.generics.types with
  | self_ty :: types ->
      let generics = { tr.generics with types } in
      Format.fprintf fmt "%a: %a" (pp_ty env) self_ty (pp_trait_decl_ref env)
        { tr with generics }
  | [] -> pp_trait_decl_ref env fmt tr

and pp_poly_trait_decl_ref_as_pred (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref region_binder) : unit =
  pp_region_binder ty_to_string
    (fun env fmt tr ->
      Format.fprintf fmt "(%a)" (pp_trait_decl_ref_as_pred env) tr)
    env fmt tr

and pp_trait_proof (env : fmt_env) (fmt : Format.formatter)
    (clause_id : trait_clause_id) (trait_ : trait_decl_ref region_binder)
    (value : trait_ref option) : unit =
  Format.fprintf fmt "proof %s: %a"
    (pp_to_string (trait_clause_id_format_as_implied clause_id env))
    (pp_poly_trait_decl_ref_as_pred env)
    trait_;
  match value with
  | None -> ()
  | Some value -> Format.fprintf fmt " = %a" (pp_trait_ref env) value

and pp_poly_trait_proof (env : fmt_env) (fmt : Format.formatter)
    (clause_id : trait_clause_id) (trait_ref : poly_trait_ref) : unit =
  pp_region_binder ty_to_string
    (fun env fmt trait_ref ->
      Format.fprintf fmt "proof %s: (%a) = %a"
        (pp_to_string (trait_clause_id_format_as_implied clause_id env))
        (pp_trait_decl_ref_as_pred env)
        trait_ref.trait_decl_ref (pp_trait_ref env) trait_ref)
    env fmt trait_ref

and name_to_string env n = pp_to_string (fun fmt -> pp_name env fmt n)

and pp_full_path_elem (env : fmt_env) (fmt : Format.formatter) (e : path_elem) :
    unit =
  match e with
  | PeImpl impl -> pp_impl_elem env fmt impl
  | _ -> pp_path_elem env fmt e

and pp_full_name (env : fmt_env) (fmt : Format.formatter) (n : name) : unit =
  let env = { env with generics = [] } in
  pp_sep_list "::" (pp_full_path_elem env) fmt n

and full_name_to_string env n = pp_to_string (fun fmt -> pp_full_name env fmt n)

and pp_raw_attribute (fmt : Format.formatter) (attr : raw_attribute) : unit =
  pp_string fmt attr.path;
  Option.iter (fun args -> Format.fprintf fmt "(%s)" args) attr.args

and pp_trait_param (env : fmt_env) (fmt : Format.formatter)
    (clause : trait_param) : unit =
  let clause_id = trait_clause_id_to_string_for_env env clause.clause_id in
  Format.fprintf fmt "%s: %a" clause_id
    (pp_poly_trait_decl_ref_as_pred env)
    clause.trait

and trait_param_to_string env clause =
  pp_to_string (fun fmt -> pp_trait_param env fmt clause)

and generic_params_to_strings (env : fmt_env) (generics : generic_params) :
    string list * string list =
  let ({ regions; types; const_generics; trait_clauses; _ } : generic_params) =
    generics
  in
  let regions = List.map (region_param_to_string env) regions in
  let types = List.map type_param_to_string types in
  let cgs =
    List.map (const_generic_param_to_string (ty_to_string env)) const_generics
  in
  let params = List.flatten [ regions; types; cgs ] in
  let trait_clauses = List.map (trait_param_to_string env) trait_clauses in
  (params, trait_clauses)

and pp_adt_variant (env : fmt_env) (def_id : TypeDeclId.id)
    (fmt : Format.formatter) (variant_id : VariantId.id) : unit =
  match find_type_decl env def_id with
  | None ->
      Format.fprintf fmt "%s::%s"
        (type_decl_id_to_pretty_string def_id)
        (variant_id_to_pretty_string variant_id)
  | Some def -> begin
      match def.kind with
      | Enum variants ->
          let variant = VariantId.nth variants variant_id in
          Format.fprintf fmt "%a::%s" (pp_type_decl_id env) def_id
            variant.variant_name
      | _ -> raise (Failure "Unreachable")
    end

and adt_field_names (env : fmt_env) (def_id : TypeDeclId.id)
    (opt_variant_id : VariantId.id option) : string list option =
  match find_type_decl env def_id with
  | None -> None
  | Some { kind = Opaque; _ } -> None
  | Some def ->
      let fields = type_decl_get_fields def opt_variant_id in
      Some (List.map (fun f -> f.field_name) fields)

let pp_field (env : fmt_env) (fmt : Format.formatter) (f : field) : unit =
  Format.fprintf fmt "%s: %s" f.field_name (ty_to_string env f.field_ty)

let pp_variant (env : fmt_env) (fmt : Format.formatter) (v : variant) : unit =
  if v.fields = [] then pp_string fmt v.variant_name
  else
    Format.fprintf fmt "%s { %a }" v.variant_name
      (pp_sep_list ", " (pp_field env))
      v.fields

let pp_trait_type_constraint (env : fmt_env) (fmt : Format.formatter)
    (ttc : trait_type_constraint) : unit =
  let { trait_ref; type_id; ty } = ttc in
  let type_name =
    assoc_type_id_to_string env trait_ref.trait_decl_ref.id type_id
  in
  Format.fprintf fmt "%s::%s = %s"
    (trait_ref_to_string env trait_ref)
    type_name (ty_to_string env ty)

let trait_type_constraint_to_string env ttc =
  pp_to_string (fun fmt -> pp_trait_type_constraint env fmt ttc)

let generic_clauses_to_strings (env : fmt_env) (generics : generic_params) :
    string list =
  let _, trait_clauses = generic_params_to_strings env generics in
  let outlives =
    List.mapi
      (fun i rb ->
        "Outlives" ^ string_of_int i ^ ": ("
        ^ region_binder_to_string ty_to_string
            (outlives_to_string_with ty_to_string)
            env rb
        ^ ")")
      generics.outlives
  in
  let trait_type_constraints =
    List.mapi
      (fun i rb ->
        "TypeConstraint" ^ string_of_int i ^ ": "
        ^ region_binder_to_string ty_to_string trait_type_constraint_to_string
            env rb)
      generics.trait_type_constraints
  in
  List.concat [ trait_clauses; outlives; trait_type_constraints ]

(** Helper to format "where" clauses *)
let pp_clauses (indent : string) (indent_incr : string) (fmt : Format.formatter)
    (clauses : string list) : unit =
  match clauses with
  | [] -> ()
  | clauses ->
      Format.fprintf fmt "\n%swhere\n" indent;
      pp_sep_list "\n"
        (fun fmt clause ->
          Format.fprintf fmt "%s%s," (indent ^ indent_incr) clause)
        fmt clauses

let clauses_to_string indent indent_incr clauses =
  pp_to_string (fun fmt -> pp_clauses indent indent_incr fmt clauses)

let pp_assoc_ty_clauses (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (clauses : string list) : unit =
  match clauses with
  | [] -> ()
  | clauses ->
      Format.fprintf fmt "\n%swhere" indent;
      List.iteri
        (fun i clause ->
          let sep = if i + 1 = List.length clauses then ";" else "," in
          Format.fprintf fmt "\n%s%s%s" (indent ^ indent_incr) clause sep)
        clauses

let assoc_ty_clauses_to_string indent indent_incr clauses =
  pp_to_string (fun fmt -> pp_assoc_ty_clauses indent indent_incr fmt clauses)

(** Helper to format "where" clauses *)
let predicates_and_trait_clauses_to_string (env : fmt_env) (indent : string)
    (indent_incr : string) (generics : generic_params) : string list * string =
  let params, _ = generic_params_to_strings env generics in
  let clauses = generic_clauses_to_strings env generics in
  (* Split between the inherited clauses and the local clauses *)
  let clauses = clauses_to_string indent indent_incr clauses in
  (params, clauses)

let pp_generic_params_single_line (env : fmt_env) (fmt : Format.formatter)
    (generics : generic_params) : unit =
  let params, _ = generic_params_to_strings env generics in
  let all = params @ generic_clauses_to_strings env generics in
  if all <> [] then Format.fprintf fmt "<%a>" (pp_sep_list ", " pp_string) all

let generic_params_to_string_single_line env generics =
  pp_to_string (fun fmt -> pp_generic_params_single_line env fmt generics)

(** Print a built-in attribute the way it is written in the source. *)
let pp_rustc_attribute_kind (fmt : Format.formatter)
    (kind : rustc_attribute_kind) : unit =
  match kind with
  | RustcAttributeKindAutomaticallyDerived ->
      pp_string fmt "automatically_derived"
  | RustcAttributeKindCold -> pp_string fmt "cold"
  | RustcAttributeKindDeprecated (deprecation, _, _) ->
      pp_string fmt "deprecated";
      let since =
        match deprecation.since with
        | RustcDeprecatedSinceRustcVersion v ->
            Some (Printf.sprintf "%d.%d.%d" v.major v.minor v.patch)
        | RustcDeprecatedSinceFuture -> Some "future"
        | RustcDeprecatedSinceNonStandard since -> Some since
        | RustcDeprecatedSinceUnspecified | RustcDeprecatedSinceErr -> None
      in
      let since = Option.map (fun since -> "since = \"" ^ since ^ "\"") since in
      let note =
        Option.map
          (fun (note : rustc_ident) -> "note = \"" ^ note.name ^ "\"")
          deprecation.note
      in
      let args = List.filter_map (fun x -> x) [ since; note ] in
      if args <> [] then Format.fprintf fmt "(%s)" (String.concat ", " args)
  | RustcAttributeKindExportName (name, _) ->
      Format.fprintf fmt "export_name = \"%s\"" name
  | RustcAttributeKindFundamental -> pp_string fmt "fundamental"
  | RustcAttributeKindIgnore (_, reason) ->
      pp_string fmt "ignore";
      Option.iter (fun reason -> Format.fprintf fmt " = \"%s\"" reason) reason
  | RustcAttributeKindInline (inline, _) -> (
      match inline with
      | RustcInlineAttrNone -> pp_string fmt "inline"
      | RustcInlineAttrHint -> pp_string fmt "inline(hint)"
      | RustcInlineAttrAlways -> pp_string fmt "inline(always)"
      | RustcInlineAttrNever -> pp_string fmt "inline(never)"
      | RustcInlineAttrForce _ -> pp_string fmt "rustc_force_inline")
  | RustcAttributeKindLinkSection name ->
      Format.fprintf fmt "link_section = \"%s\"" name
  | RustcAttributeKindLinkage (linkage, _) ->
      let linkage =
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
      Format.fprintf fmt "linkage = \"%s\"" linkage
  | RustcAttributeKindMayDangle _ -> pp_string fmt "may_dangle"
  | RustcAttributeKindNaked _ -> pp_string fmt "naked"
  | RustcAttributeKindNoLink -> pp_string fmt "no_link"
  | RustcAttributeKindNoMangle _ -> pp_string fmt "no_mangle"
  | RustcAttributeKindNonExhaustive _ -> pp_string fmt "non_exhaustive"
  | RustcAttributeKindOptimize (optimize, _) -> (
      match optimize with
      | RustcOptimizeAttrDefault -> pp_string fmt "optimize(default)"
      | RustcOptimizeAttrDoNotOptimize -> pp_string fmt "optimize(none)"
      | RustcOptimizeAttrSpeed -> pp_string fmt "optimize(speed)"
      | RustcOptimizeAttrSize -> pp_string fmt "optimize(size)")
  | RustcAttributeKindRustcAlign (align, _) ->
      Format.fprintf fmt "rustc_align(%d)" align
  | RustcAttributeKindRustcAllocator -> pp_string fmt "rustc_allocator"
  | RustcAttributeKindRustcAllocatorZeroed ->
      pp_string fmt "rustc_allocator_zeroed"
  | RustcAttributeKindRustcAllocatorZeroedVariant name ->
      Format.fprintf fmt "rustc_allocator_zeroed_variant = \"%s\"" name
  | RustcAttributeKindRustcDeallocator -> pp_string fmt "rustc_deallocator"
  | RustcAttributeKindRustcIntrinsic llvm ->
      pp_string fmt "rustc_intrinsic";
      Option.iter (fun llvm -> Format.fprintf fmt "(llvm = \"%s\")" llvm) llvm
  | RustcAttributeKindRustcNoWritable -> pp_string fmt "rustc_no_writable"
  | RustcAttributeKindRustcNonnullOptimizationGuaranteed ->
      pp_string fmt "rustc_nonnull_optimization_guaranteed"
  | RustcAttributeKindRustcReallocator -> pp_string fmt "rustc_reallocator"
  | RustcAttributeKindRustcTestEntrypointMarker -> pp_string fmt "test"
  | RustcAttributeKindShouldPanic reason ->
      pp_string fmt "should_panic";
      Option.iter
        (fun reason -> Format.fprintf fmt "(expected = \"%s\")" reason)
        reason
  | RustcAttributeKindTargetFeature (features, _, was_forced) ->
      let features = List.map (fun (feature, _) -> feature) features in
      let key = if was_forced then "force" else "enable" in
      Format.fprintf fmt "target_feature(%s = \"%s\")" key
        (String.concat "," features)
  | RustcAttributeKindTrackCaller _ -> pp_string fmt "track_caller"

let pp_maybe_assoc_item_id (env : fmt_env) (fmt : Format.formatter)
    (id : maybe_assoc_item_id) : unit =
  match id with
  | ItemFree id -> pp_item_id env fmt id
  | ItemAssoc (trait_id, item_id) ->
      Format.fprintf fmt "%a::%s" (pp_trait_decl_id env) trait_id
        (match item_id with
        | AssocIdMethod id -> trait_method_id_to_string env trait_id id
        | AssocIdConst id -> assoc_const_id_to_string env trait_id id
        | AssocIdType id -> assoc_type_id_to_string env trait_id id)

let pp_attribute_unindented (env : fmt_env) (fmt : Format.formatter)
    (attr : attribute) : unit =
  match attr with
  | AttrOpaque -> pp_string fmt "#[charon::opaque]"
  | AttrExclude -> pp_string fmt "#[charon::exclude]"
  | AttrRename name -> Format.fprintf fmt "#[charon::rename(\"%s\")]" name
  | AttrVariantsPrefix prefix ->
      Format.fprintf fmt "#[charon::variants_prefix(\"%s\")]" prefix
  | AttrVariantsSuffix suffix ->
      Format.fprintf fmt "#[charon::variants_suffix(\"%s\")]" suffix
  | AttrTransparent -> pp_string fmt "#[charon::transparent]"
  | AttrIsContract (kind, id) ->
      let target =
        pp_to_string (fun fmt -> pp_maybe_assoc_item_id env fmt id)
      in
      Format.fprintf fmt "#[charon::contract(kind = %S, for = %S)]" kind target
  | AttrHasContract (kind, contract) ->
      Format.fprintf fmt "#[charon::has_contract(kind = %S, contract = %a)]"
        kind (pp_item_id env) (IdFun contract)
  | AttrDocComment comment ->
      let lines = String.split_on_char '\n' comment in
      pp_sep_list "\n" pp_string fmt (List.map (fun line -> "///" ^ line) lines)
  | AttrBuiltin kind -> Format.fprintf fmt "#[%a]" pp_rustc_attribute_kind kind
  | AttrUnknown attr -> Format.fprintf fmt "#[%a]" pp_raw_attribute attr

let pp_attribute (env : fmt_env) (indent : string) (fmt : Format.formatter)
    (attr : attribute) : unit =
  (* An attribute may span several lines: the caller indents the first line, we
     indent the subsequent ones ourselves. *)
  let attr = pp_to_string (fun fmt -> pp_attribute_unindented env fmt attr) in
  pp_sep_list ("\n" ^ indent) pp_string fmt (String.split_on_char '\n' attr)

let pp_item_intro (env : fmt_env) (indent : string) (keyword : string)
    (id : item_id) (fmt : Format.formatter) (meta : item_meta) : unit =
  let full_name = full_name_to_string env meta.name in
  let name, full_name_comment =
    match has_short_name env id with
    | Some short_name ->
        (name_to_string env short_name, "// Full name: " ^ full_name ^ "\n")
    | None ->
        let shortens =
          List.exists
            (function
              | PeImpl (ImplElemTrait (impl_id, _, _)) ->
                  Option.is_some (trait_impl_short_name env impl_id)
              | _ -> false)
            meta.name
        in
        if shortens then
          (name_to_string env meta.name, "// Full name: " ^ full_name ^ "\n")
        else (full_name, "")
  in
  let attributes =
    List.filter_map
      (fun attr ->
        (* Doc-comments are long and don't affect the semantics; skip them. *)
        match attr with
        | AttrDocComment _ -> None
        | _ ->
            Some
              (indent
              ^ pp_to_string (fun fmt -> pp_attribute env indent fmt attr)
              ^ "\n"))
      meta.attr_info.attributes
    |> String.concat ""
  in
  let lang_item =
    match meta.lang_item with
    | None -> ""
    | Some id ->
        let id = show_rustc_lang_item id in
        (* The derived printer includes the generated OCaml module and variant prefix. *)
        let prefix = "Generated_Types.RustcLangItem" in
        assert (String.starts_with ~prefix id);
        let id =
          String.sub id (String.length prefix)
            (String.length id - String.length prefix)
        in
        indent ^ "#[lang_item(" ^ id ^ ")]\n"
  in
  let diagnostic_item =
    match meta.diagnostic_item with
    | None -> ""
    | Some id -> indent ^ "#[diagnostic_item(\"" ^ id ^ "\")]\n"
  in
  let public = if meta.attr_info.public then "pub " else "" in
  let extern = if meta.is_extern then "extern " else "" in
  Format.fprintf fmt "%s%s%s%s%s%s%s%s %s" full_name_comment attributes
    lang_item diagnostic_item indent public extern keyword name

let item_intro_to_string env indent keyword id meta =
  pp_to_string (fun fmt -> pp_item_intro env indent keyword id fmt meta)

let pp_type_decl (env : fmt_env) (fmt : Format.formatter) (def : type_decl) :
    unit =
  let keyword =
    match def.kind with
    | Struct _ -> "struct"
    | Union _ -> "union"
    | Enum _ -> "enum"
    | Alias _ -> "type"
    | Opaque | TDeclError _ -> "opaque type"
  in
  let intro =
    item_intro_to_string env "" keyword (IdType def.def_id) def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env "" tab_incr def.generics
  in
  let params =
    if params <> [] then "<" ^ String.concat ", " params ^ ">" else ""
  in
  let nl_or_space = if clauses = "" then " " else "\n" in
  match def.kind with
  | Struct fields ->
      Format.fprintf fmt "%s%s%s%s{" intro params clauses nl_or_space;
      if fields <> [] then (
        pp_string fmt "\n";
        List.iter
          (fun field -> Format.fprintf fmt "  %a,\n" (pp_field env) field)
          fields);
      pp_string fmt "}"
  | Enum variants ->
      Format.fprintf fmt "%s%s%s%s{\n" intro params clauses nl_or_space;
      List.iter
        (fun variant -> Format.fprintf fmt "  %a,\n" (pp_variant env) variant)
        variants;
      pp_string fmt "}"
  | Union fields ->
      Format.fprintf fmt "%s%s%s%s{\n" intro params clauses nl_or_space;
      List.iter
        (fun field -> Format.fprintf fmt "  %a,\n" (pp_field env) field)
        fields;
      pp_string fmt "}"
  | Alias ty ->
      Format.fprintf fmt "%s%s%s = %s" intro params clauses
        (ty_to_string env ty)
  | Opaque -> Format.fprintf fmt "%s%s%s" intro params clauses
  | TDeclError err ->
      Format.fprintf fmt "%s%s%s = ERROR(%s)" intro params clauses err

let local_id_to_pretty_string (id : local_id) : string =
  "_" ^ LocalId.to_string id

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

let local_id_to_string (env : fmt_env) (id : LocalId.id) : string =
  match List.find_opt (fun (i, _) -> i = id) env.locals with
  | None -> local_id_to_pretty_string id
  | Some (_, None) -> local_id_to_pretty_string id
  | Some (_, Some name) -> name

let rec pp_projection_elem (env : fmt_env) (subplace : place)
    (fmt : Format.formatter) (pe : projection_elem) : unit =
  let sub = place_to_string env subplace in
  match pe with
  | Deref -> Format.fprintf fmt "(*%s)" sub
  | ProjIndex (off, from_end) ->
      let idx_pre = if from_end then "-" else "" in
      Format.fprintf fmt "%s[%s%s]" sub idx_pre (operand_to_string env off)
  | Subslice (from, to_, from_end) ->
      let to_ =
        if from_end then "-" ^ operand_to_string env to_
        else operand_to_string env to_
      in
      Format.fprintf fmt "%s[%s..%s]" sub (operand_to_string env from) to_
  | Field (opt_variant_id, fid) ->
      pp_field_projection env sub subplace.ty fmt opt_variant_id fid
  | PtrMetadata -> Format.fprintf fmt "%s.metadata" sub
  | Offset (n, in_bounds, _, _) ->
      Format.fprintf fmt "%s.%s!(%s)" sub (offset_method in_bounds)
        (operand_to_string env n)

and pp_place (env : fmt_env) (fmt : Format.formatter) (p : place) : unit =
  match p.kind with
  | PlaceLocal var_id -> pp_string fmt (local_id_to_string env var_id)
  | PlaceProjection (subplace, pe) -> pp_projection_elem env subplace fmt pe
  | PlaceGlobal global_ref ->
      Format.fprintf fmt "%a%a" (pp_global_decl_id env) global_ref.id
        (pp_generic_args env) global_ref.generics

and place_to_string env p = pp_to_string (fun fmt -> pp_place env fmt p)

and pp_nullop (env : fmt_env) (fmt : Format.formatter) (op : nullop) : unit =
  match op with
  | UbChecks -> pp_string fmt "ub_checks"
  | ContractChecks -> pp_string fmt "contract_checks"
  | OverflowChecks -> pp_string fmt "overflow_checks"

and pp_unop (env : fmt_env) (fmt : Format.formatter) (unop : unop) : unit =
  match unop with
  | Not -> pp_string fmt "~"
  | Neg om -> Format.fprintf fmt "%a.-" pp_overflow_mode om
  | Cast cast_kind -> pp_cast_kind env fmt cast_kind
  | VTableLookup (vtable, field) ->
      Format.fprintf fmt "vtable_lookup<%s>"
        (vtable_field_to_string env vtable field)

(** The name of the field of the vtable struct that holds the entry. *)
and vtable_field_to_string (env : fmt_env) (vtable : type_decl_ref)
    (field : v_table_field) : string =
  let field_id =
    match find_type_decl env vtable.id with
    | Some { src = VTableType (_, field_map, _); _ } ->
        List.find_index (( = ) field) field_map
    | _ -> None
  in
  Option.fold field_id ~none:(show_v_table_field field) ~some:(fun field_id ->
      Option.value
        (adt_field_to_string env vtable.id None (FieldId.of_int field_id))
        ~default:(string_of_int field_id))

and pp_overflow_mode (fmt : Format.formatter) (mode : overflow_mode) : unit =
  match mode with
  | OWrap -> pp_string fmt "wrap"
  | OUB -> pp_string fmt "ub"
  | OPanic -> pp_string fmt "panic"

and pp_binop (fmt : Format.formatter) (binop : binop) : unit =
  match binop with
  | BitXor -> pp_string fmt "^"
  | BitAnd -> pp_string fmt "&"
  | BitOr -> pp_string fmt "|"
  | Eq -> pp_string fmt "=="
  | Lt -> pp_string fmt "<"
  | Le -> pp_string fmt "<="
  | Ne -> pp_string fmt "!="
  | Ge -> pp_string fmt ">="
  | Gt -> pp_string fmt ">"
  | Div om -> Format.fprintf fmt "%a./" pp_overflow_mode om
  | Rem om -> Format.fprintf fmt "%a.%%" pp_overflow_mode om
  | Add om -> Format.fprintf fmt "%a.+" pp_overflow_mode om
  | Sub om -> Format.fprintf fmt "%a.-" pp_overflow_mode om
  | Mul om -> Format.fprintf fmt "%a.*" pp_overflow_mode om
  | Shl om -> Format.fprintf fmt "%a.<<" pp_overflow_mode om
  | Shr om -> Format.fprintf fmt "%a.>>" pp_overflow_mode om
  | Cmp -> pp_string fmt "cmp"

and pp_operand (env : fmt_env) (fmt : Format.formatter) (op : operand) : unit =
  match op with
  | Read p -> Format.fprintf fmt "read %s" (place_to_string env p)
  | Copy (p, _) -> Format.fprintf fmt "copy %s" (place_to_string env p)
  | Move p -> Format.fprintf fmt "move %s" (place_to_string env p)
  | Constant cv ->
      Format.fprintf fmt "const %s" (constant_expr_to_string env cv)

and operand_to_string env op = pp_to_string (fun fmt -> pp_operand env fmt op)

and operand_ty (op : operand) : ty =
  match op with
  | Copy (p, _) | Read p | Move p -> p.ty
  | Constant cv -> cv.ty

and pp_aggregate (env : fmt_env) (agg : aggregate_kind) (fmt : Format.formatter)
    (fields : operand list) : unit =
  let fields = List.map (operand_to_string env) fields in
  match agg with
  | AggregatedAdt (tref, opt_variant_id, opt_field_id) ->
      if tref.builtin = Some TTuple then
        let trailing_comma = if List.length fields = 1 then "," else "" in
        Format.fprintf fmt "(%a%s)"
          (pp_sep_list ", " pp_string)
          fields trailing_comma
      else
        let def_id = tref.id in
        let pp_variant fmt =
          match opt_variant_id with
          | None -> pp_type_decl_id env fmt def_id
          | Some variant_id -> pp_adt_variant env def_id fmt variant_id
        in
        let fields =
          match adt_field_names env def_id opt_variant_id with
          | None ->
              fields
              |> List.mapi (fun i value ->
                     FieldId.to_string (FieldId.of_int i) ^ ": " ^ value)
          | Some field_names ->
              let field_names =
                match opt_field_id with
                | None -> field_names
                (* Only keep the selected field *)
                | Some field_id ->
                    [ List.nth field_names (FieldId.to_int field_id) ]
              in
              let fields = List.combine field_names fields in
              List.map (fun (field, value) -> field ^ ": " ^ value) fields
        in
        Format.fprintf fmt "%t { %a }" pp_variant
          (pp_sep_list ", " pp_string)
          fields
  | AggregatedArray (_ty, _cg, _) ->
      Format.fprintf fmt "[%a]" (pp_sep_list ", " pp_string) fields
  | AggregatedRawPtr (_, refk) ->
      let refk =
        match refk with
        | RShared -> "const"
        | RMut -> "mut "
      in
      Format.fprintf fmt "*%s (%a)" refk (pp_sep_list ", " pp_string) fields

and pp_rvalue (env : fmt_env) (fmt : Format.formatter) (rv : rvalue) : unit =
  match rv with
  | Use (op, NoRetag) -> Format.fprintf fmt "noretag %a" (pp_operand env) op
  | Use (op, YesRetag) -> pp_operand env fmt op
  | RvRef (p, bk, op) -> begin
      let p = place_to_string env p in
      let borrow_kind =
        match bk with
        | BShared -> "&"
        | BMut -> "&mut "
        | BTwoPhaseMut -> "&two-phase-mut "
        | BUniqueImmutable -> "&uniq "
        | BShallow -> "&shallow "
      in
      if ty_is_unit (operand_ty op) then Format.fprintf fmt "%s%s" borrow_kind p
      else
        Format.fprintf fmt "%s%s with_metadata(%s)" borrow_kind p
          (operand_to_string env op)
    end
  | RawPtr (p, pk, op) -> begin
      let p = place_to_string env p in
      let ptr_kind =
        match pk with
        | RShared -> "&raw const "
        | RMut -> "&raw mut "
      in
      if ty_is_unit (operand_ty op) then Format.fprintf fmt "%s%s" ptr_kind p
      else
        Format.fprintf fmt "%s%s with_metadata(%s)" ptr_kind p
          (operand_to_string env op)
    end
  | NullaryOp op -> pp_nullop env fmt op
  | UnaryOp (unop, op) ->
      Format.fprintf fmt "%a(%a)" (pp_unop env) unop (pp_operand env) op
  | BinaryOp (binop, op1, op2) ->
      Format.fprintf fmt "%a %a %a" (pp_operand env) op1 pp_binop binop
        (pp_operand env) op2
  | Discriminant p ->
      Format.fprintf fmt "@discriminant(%s)" (place_to_string env p)
  | Repeat (v, count, _, _) ->
      Format.fprintf fmt "[%s; %s]" (operand_to_string env v)
        (constant_expr_to_string env count)
  | Aggregate (akind, ops) -> pp_aggregate env akind fmt ops

let pp_fn_operand (env : fmt_env) (fmt : Format.formatter) (op : fn_operand) :
    unit =
  match op with
  | FnOpRegular func -> pp_fn_ptr env fmt func
  | FnOpDynamic (op, { regions }) ->
      Format.fprintf fmt "(%a)" (pp_operand env) op;
      if regions <> [] then
        Format.fprintf fmt "<%a>"
          (pp_sep_list ", " pp_string)
          (List.map (region_to_string env) regions)

let pp_call (env : fmt_env) (indent : string) (fmt : Format.formatter)
    (call : call) : unit =
  Format.fprintf fmt "%s%a(%a)" indent (pp_fn_operand env) call.func
    (pp_sep_list ", " (pp_operand env))
    call.args

let pp_assertion (env : fmt_env) (fmt : Format.formatter) (a : assertion) : unit
    =
  Format.fprintf fmt "assert(%s == %s)"
    (operand_to_string env a.cond)
    (Bool.to_string a.expected);
  Option.iter
    (fun (kind : builtin_assert_kind) ->
      let kind =
        match kind with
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
      Format.fprintf fmt " (%s)" kind)
    a.check_kind

let pp_place_type_constraint (env : fmt_env) (fmt : Format.formatter)
    (constraint_ : place_type_constraint) : unit =
  let { place; ty; variance } = constraint_ in
  let relation =
    match variance with
    | Covariant -> ":<"
    | Invariant -> ":="
    | Contravariant -> ":>"
    | Bivariant | VaUnknown -> assert false
  in
  Format.fprintf fmt "%a %s %s" (pp_place env) place relation
    (ty_to_string env ty)

let pp_borrowck_statement (env : fmt_env) (fmt : Format.formatter)
    (statement : borrowck_statement) : unit =
  match statement with
  | FakeRead place -> Format.fprintf fmt "fake_read(%a)" (pp_place env) place
  | SetType constraint_ ->
      Format.fprintf fmt "set %a" (pp_place_type_constraint env) constraint_
  | SetOutlives pred ->
      Format.fprintf fmt "set %s"
        (outlives_to_string_with ty_to_string env pred)

let pp_abort_kind (env : fmt_env) (fmt : Format.formatter) (a : abort_kind) :
    unit =
  match a with
  | AbortPanic -> pp_string fmt "panic"
  | AbortUndefinedBehavior -> pp_string fmt "undefined_behavior"
  | AbortUnwindTerminate Abi -> pp_string fmt "unwind_terminate(abi)"
  | AbortUnwindTerminate InCleanup ->
      pp_string fmt "unwind_terminate(in_cleanup)"

(** Print what happens when an assert statement fails. A panic calls the
    assert's [call]. *)
let pp_assert_on_failure (env : fmt_env) (asrt : assertion)
    (fmt : Format.formatter) (on_failure : abort_kind) : unit =
  match on_failure with
  | AbortPanic -> Format.fprintf fmt "panic(%a)" (pp_call env "") asrt.call
  | _ -> pp_abort_kind env fmt on_failure

let pp_locals (env : fmt_env) (indent : string) (fmt : Format.formatter)
    (locals : locals) : unit =
  let env = fmt_env_set_locals env locals in
  let pp_local_decl fmt var =
    let kind =
      if var.index = LocalId.zero then "return"
      else if LocalId.to_int var.index <= locals.arg_count then
        "arg #" ^ LocalId.to_string var.index
      else
        match var.name with
        | Some _ -> "local"
        | None -> "anonymous local"
    in
    let drop_flag_for =
      match var.drop_flag_for with
      | None -> ""
      | Some place -> "; drop flag for " ^ place_to_string env place
    in
    Format.fprintf fmt "%slet %s%s: %s; // %s%s" indent
      (if var.is_mutable then "mut " else "")
      (local_id_to_string env var.index)
      (ty_to_string env var.local_ty)
      kind drop_flag_for;
    List.iter
      (fun constraint_ ->
        Format.fprintf fmt "\n%s    where %a;" indent
          (pp_place_type_constraint env)
          constraint_)
      var.borrowck_constraints
  in
  pp_sep_list "\n" pp_local_decl fmt locals.locals

let pp_trait_decl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : trait_decl) : unit =
  let restriction =
    match def.impl_restriction with
    | Unrestricted -> ""
    | Restricted name -> "impl(in " ^ name_to_string env name ^ ") "
  in
  let safety = if def.is_unsafe then "unsafe " else "" in
  let auto = if def.is_auto then "auto " else "" in
  let keyword = restriction ^ safety ^ auto ^ "trait" in
  let intro =
    item_intro_to_string env indent keyword (IdTraitDecl def.def_id)
      def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  let indent1 = indent ^ indent_incr in
  let consts : trait_assoc_const list = AssocConstId.Map.values def.consts in
  let types = AssocTypeId.Map.values def.types in
  let methods = TraitMethodId.Map.values def.methods in
  Format.fprintf fmt "%s%s%s" intro params clauses;
  if def.implied_clauses <> [] || consts <> [] || types <> [] || methods <> []
  then (
    pp_string fmt "\n{\n";
    List.iter
      (fun clause ->
        Format.fprintf fmt "%s%a\n" indent1
          (fun fmt clause ->
            pp_trait_proof env fmt clause.clause_id clause.trait None)
          clause)
      def.implied_clauses;
    List.iter
      (fun (c : trait_assoc_const) ->
        Format.fprintf fmt "%sconst %s : %s\n" indent1 c.name
          (ty_to_string env c.ty))
      consts;
    List.iter
      (fun (bound_ty : trait_assoc_ty binder) ->
        let env = fmt_env_push_generics_and_preds env bound_ty.binder_params in
        let params =
          let params, _ =
            generic_params_to_strings env bound_ty.binder_params
          in
          if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
        in
        Format.fprintf fmt "%stype %s%s" indent1 bound_ty.binder_value.name
          params;
        Option.iter
          (fun (default : trait_assoc_ty_impl) ->
            Format.fprintf fmt " = %s" (ty_to_string env default.value))
          bound_ty.binder_value.default;
        let clauses =
          generic_clauses_to_strings env bound_ty.binder_params
          @ List.map
              (fun c ->
                pp_to_string (fun fmt ->
                    pp_trait_proof env fmt c.clause_id c.trait None))
              bound_ty.binder_value.implied_clauses
        in
        Format.fprintf fmt "%s\n"
          (assoc_ty_clauses_to_string indent1 indent_incr clauses))
      types;
    List.iter
      (fun (m : trait_method binder) ->
        let env = fmt_env_push_generics_and_preds env m.binder_params in
        List.iter
          (function
            | AttrDocComment _ -> ()
            | attr ->
                Format.fprintf fmt "%s%a\n" indent1
                  (pp_attribute_unindented env)
                  attr)
          m.binder_value.item_meta.attr_info.attributes;
        let params = generic_params_to_string_single_line env m.binder_params in
        Format.fprintf fmt "%sfn %s%s" indent1 m.binder_value.name params;
        (match m.binder_value.default with
        | Some default ->
            Format.fprintf fmt " = %a" (pp_fun_decl_ref env) default
        | None -> Format.fprintf fmt ";");
        Format.fprintf fmt "\n")
      methods;
    (match def.vtable with
    | Some vtb_ref ->
        Format.fprintf fmt "%svtable: %a\n" indent1 (pp_type_decl_ref env)
          vtb_ref
    | None -> Format.fprintf fmt "%snon-dyn-compatible\n" indent1);
    pp_string fmt "}")

let pp_trait_impl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : trait_impl) : unit =
  Format.fprintf fmt "%s// Full name: %s\n" indent
    (full_name_to_string env def.item_meta.name);
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  let short_name =
    match trait_impl_short_name env def.def_id with
    | Some short_name -> " \"" ^ name_to_string env short_name ^ "\""
    | None -> ""
  in
  let indent1 = indent ^ indent_incr in
  let trait_id = def.impl_trait.id in
  let unsafe = if def.is_unsafe then "unsafe " else "" in
  let negative = if def.is_negative then "!" else "" in
  Format.fprintf fmt "%s%simpl%s%s %s%a%s" indent unsafe params short_name
    negative
    (pp_trait_decl_ref_as_impl env)
    def.impl_trait clauses;
  pp_string fmt (if clauses = "" then " {" else "\n{");
  pp_string fmt "\n";
  List.iteri
    (fun i trait_ref ->
      Format.fprintf fmt "%s%a\n" indent1
        (fun fmt (clause_id, trait_ref) ->
          pp_poly_trait_proof env fmt clause_id trait_ref)
        (TraitClauseId.of_int i, trait_ref))
    def.implied_trait_refs;
  AssocConstId.Map.to_list def.consts
  |> List.iter (fun (const_id, gref) ->
         let name = assoc_const_id_to_string env trait_id const_id in
         Format.fprintf fmt "%sconst %s = %a\n" indent1 name
           (pp_global_decl_ref env) gref);
  AssocTypeId.Map.to_list def.types
  |> List.iter (fun (type_id, (bound_ty : trait_assoc_ty_impl binder)) ->
         let name = assoc_type_id_to_string env trait_id type_id in
         let env = fmt_env_push_generics_and_preds env bound_ty.binder_params in
         let params =
           let params, _ =
             generic_params_to_strings env bound_ty.binder_params
           in
           if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
         in
         let clauses =
           generic_clauses_to_strings env bound_ty.binder_params
           @ List.mapi
               (fun i trait_ref ->
                 pp_to_string (fun fmt ->
                     pp_poly_trait_proof env fmt (TraitClauseId.of_int i)
                       trait_ref))
               bound_ty.binder_value.implied_trait_refs
         in
         Format.fprintf fmt "%stype %s%s = %s%s\n" indent1 name params
           (ty_to_string env bound_ty.binder_value.value)
           (assoc_ty_clauses_to_string indent1 indent_incr clauses));
  TraitMethodId.Map.to_list def.methods
  |> List.iter (fun (method_id, (f : fun_decl_ref binder)) ->
         let name = trait_method_id_to_string env trait_id method_id in
         let env = fmt_env_push_generics_and_preds env f.binder_params in
         let params =
           generic_params_to_string_single_line env f.binder_params
         in
         Format.fprintf fmt "%sfn %s%s = %a\n" indent1 name params
           (pp_fun_decl_ref env) f.binder_value);
  (match def.vtable with
  | VTableInstance vtb_ref ->
      Format.fprintf fmt "%svtable: %a\n" indent1 (pp_global_decl_ref env)
        vtb_ref
  | Lazy -> Format.fprintf fmt "%svtable: lazy\n" indent1
  | UnknownVTable msg ->
      Format.fprintf fmt "%svtable: unknown // %s\n" indent1 msg
  | NotDynCompatible -> Format.fprintf fmt "%snon-dyn-compatible\n" indent1);
  pp_string fmt "}"

let pp_global_decl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : global_decl) : unit =
  let keyword =
    match def.global_kind with
    | Static (is_mut, is_safe, is_thread_local) ->
        let unsafe_ = if is_safe then "" else "unsafe " in
        let name = if is_thread_local then "thread_local" else "static" in
        let mut_ = if is_mut then " mut" else "" in
        unsafe_ ^ name ^ mut_
    | NamedConst | AnonConst -> "const"
    | VTableGlobal -> "vtable"
  in
  let intro =
    item_intro_to_string env indent keyword (IdGlobal def.def_id) def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params <> [] then "<" ^ String.concat ", " params ^ ">" else ""
  in
  let pp_metadata fmt (metadata : constant_expr) =
    if not (ty_is_unit metadata.ty) then
      Format.fprintf fmt " with_metadata(%a)" (pp_constant_expr env) metadata
  in
  Format.fprintf fmt "%s%s: %a%s%s= %a%a" intro params (pp_ty env) def.ty
    clauses
    (if clauses = "" then " " else "\n ")
    (pp_constant_expr env) def.value pp_metadata def.ptr_metadata

let pp_asm_register fmt (reg : asm_register) =
  match reg with
  | Explicit name -> Format.fprintf fmt "%S" name
  | Class name -> pp_string fmt name

let pp_asm_operand env fmt (operand : asm_operand) =
  match operand with
  | In (reg, value) ->
      Format.fprintf fmt "in(%a) %a" pp_asm_register reg (pp_operand env) value
  | Out (reg, late, place) -> (
      let op = if late then "lateout" else "out" in
      Format.fprintf fmt "%s(%a) " op pp_asm_register reg;
      match place with
      | Some place -> pp_place env fmt place
      | None -> pp_string fmt "_")
  | InOut (reg, late, value, place) -> (
      let op = if late then "inlateout" else "inout" in
      Format.fprintf fmt "%s(%a) %a => " op pp_asm_register reg (pp_operand env)
        value;
      match place with
      | Some place -> pp_place env fmt place
      | None -> pp_string fmt "_")
  | Const value -> Format.fprintf fmt "const %a" (pp_constant_expr env) value
  | SymFn value -> Format.fprintf fmt "sym %a" (pp_fn_ptr env) value
  | SymStatic value ->
      Format.fprintf fmt "sym %a" (pp_global_decl_ref env) value
  | Label branch ->
      Format.fprintf fmt "label(branch %d)" (BranchId.to_int branch)

let pp_print_inline_asm env fmt (asm : inline_asm) =
  let mac =
    match asm.kind with
    | Asm -> "asm"
    | NakedAsm -> "naked_asm"
  in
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
    asm.template;
  Format.fprintf fmt "%s!(%S" mac (Buffer.contents template);
  List.iter
    (fun operand -> Format.fprintf fmt ", %a" (pp_asm_operand env) operand)
    asm.operands;
  let options = asm.options in
  let flags =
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
    |> List.filter_map (fun (enabled, name) ->
           if enabled then Some name else None)
  in
  if flags <> [] then
    Format.fprintf fmt ", options(%s)" (String.concat ", " flags);
  pp_string fmt ")"

module Llbc = struct
  (** Pretty-printing for LLBC AST (generic functions) *)

  let pp_print_call = pp_call
  let pp_print_place = pp_place
  let pp_print_fn_ptr = pp_fn_ptr
  let pp_print_rvalue = pp_rvalue
  let pp_print_assertion = pp_assertion
  let pp_print_borrowck_statement = pp_borrowck_statement
  let pp_print_abort_kind = pp_abort_kind

  open LlbcAst

  let rec pp_statement (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (st : statement) : unit =
    List.iter
      (fun line -> Format.fprintf fmt "%s// %s\n" indent line)
      st.comments_before;
    match st.kind with
    | Nop -> ()
    | kind -> pp_statement_kind env indent indent_incr fmt kind

  and pp_unwind_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (on_unwind : block) : unit =
    let block =
      pp_to_string (fun fmt -> pp_block env "" indent_incr fmt on_unwind)
    in
    let lines =
      match List.rev (String.split_on_char '\n' block) with
      | "" :: lines -> List.rev lines
      | lines -> List.rev lines
    in
    match lines with
    | [] -> ()
    | first :: rest ->
        Format.fprintf fmt "\n%s↳⚡ %s" indent first;
        let indent = indent ^ indent_incr in
        List.iter (fun line -> Format.fprintf fmt "\n%s%s" indent line) rest

  and pp_branch_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (label : string) (block : block) : unit =
    let indent1 = indent ^ indent_incr in
    Format.fprintf fmt "\n%s%s => {\n%a%s}" indent label
      (pp_block env indent1 indent_incr)
      block indent

  and pp_statement_kind (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (st : statement_kind) : unit =
    match st with
    | Assign (p, rv) ->
        Format.fprintf fmt "%s%a = %a" indent (pp_print_place env) p
          (pp_print_rvalue env) rv
    | Borrowck statement ->
        Format.fprintf fmt "%s%a" indent
          (pp_print_borrowck_statement env)
          statement
    | SetDiscriminant (p, variant_id) ->
        Format.fprintf fmt "%s@discriminant(%s) = %s" indent
          (place_to_string env p)
          (VariantId.to_string variant_id)
    | StorageLive var_id ->
        Format.fprintf fmt "%sstorage_live(%s)" indent
          (local_id_to_string env var_id)
    | StorageDead var_id ->
        Format.fprintf fmt "%sstorage_dead(%s)" indent
          (local_id_to_string env var_id)
    | PlaceMention place ->
        Format.fprintf fmt "%s_ = %s" indent (place_to_string env place)
    | Drop (p, fn_ptr, kind, on_unwind) ->
        let kind =
          match kind with
          | Precise -> "drop"
          | Conditional -> "conditional_drop"
        in
        Format.fprintf fmt "%s%s[%a] %s%a" indent kind (pp_print_fn_ptr env)
          fn_ptr (place_to_string env p)
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | DropEmptyBox (p, on_unwind) ->
        Format.fprintf fmt "%sdrop_empty_box %s%a" indent
          (place_to_string env p)
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | Assert (asrt, on_failure, on_unwind) ->
        Format.fprintf fmt "%s%a else %a%a" indent (pp_print_assertion env) asrt
          (pp_assert_on_failure env asrt)
          on_failure
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | InlineAsm (asm, fallthrough, labels, on_unwind) ->
        Format.fprintf fmt "%s%a" indent (pp_print_inline_asm env) asm;
        if fallthrough = None && labels = [] then
          pp_unwind_block env indent indent_incr fmt on_unwind
        else
          let indent1 = indent ^ indent_incr in
          Format.fprintf fmt " {";
          Option.iter
            (fun target ->
              pp_branch_block env indent1 indent_incr fmt "fallthrough" target)
            fallthrough;
          List.iteri
            (fun i target ->
              pp_branch_block env indent1 indent_incr fmt
                ("label " ^ string_of_int i)
                target)
            labels;
          Format.fprintf fmt "\n%s}" indent;
          pp_unwind_block env indent indent_incr fmt on_unwind
    | Call (call, dest, on_unwind) ->
        Format.fprintf fmt "%s%a = %a%a" indent (pp_place env) dest
          (pp_print_call env "") call
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | Panic (call, on_unwind) ->
        Format.fprintf fmt "%spanic(%a)%a" indent (pp_print_call env "") call
          (pp_unwind_block env indent indent_incr)
          on_unwind
    | UndefinedBehavior ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          AbortUndefinedBehavior
    | UnwindTerminate (reason, _) ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          (AbortUnwindTerminate reason)
    | Return -> Format.fprintf fmt "%sreturn" indent
    | UnwindResume -> Format.fprintf fmt "%sunwind_continue" indent
    | Break i -> Format.fprintf fmt "%sbreak %d" indent i
    | Continue i -> Format.fprintf fmt "%scontinue %d" indent i
    | Nop -> Format.fprintf fmt "%snop" indent
    | Switch (data, branches) -> (
        let branch branch_id = List.nth branches (BranchId.to_int branch_id) in
        let pp_multiway keyword scrutinee pp_case =
          let indent1 = indent ^ indent_incr in
          let indent2 = indent1 ^ indent_incr in
          let cases_by_branch = switch_group_by_branch data in
          Format.fprintf fmt "%s%s %s {\n" indent keyword scrutinee;
          let first = ref true in
          List.iteri
            (fun i be ->
              let branch_id = BranchId.of_int i in
              let cases = BranchId.nth cases_by_branch branch_id in
              let cases =
                if cases = [] then "_"
                else
                  let cases =
                    pp_to_string (fun fmt ->
                        pp_sep_list " | " (pp_case env) fmt cases)
                  in
                  if data.fallback = Some branch_id then cases ^ " | _"
                  else cases
              in
              if !first then first := false else pp_string fmt "\n";
              Format.fprintf fmt "%s%s => {\n%a%s}," indent1 cases
                (pp_block env indent2 indent_incr)
                be indent1)
            branches;
          Format.fprintf fmt "\n%s}" indent
        in
        match (data.scrutinee, switch_as_if data) with
        | SwitchValue op, Some (then_branch, else_branch) ->
            let true_st = branch then_branch in
            let false_st = branch else_branch in
            let op = operand_to_string env op in
            let inner_indent = indent ^ indent_incr in
            Format.fprintf fmt "%sif %s {\n%a%s} else {\n%a%s}" indent op
              (pp_block env inner_indent indent_incr)
              true_st indent
              (pp_block env inner_indent indent_incr)
              false_st indent
        | SwitchValue op, None ->
            pp_multiway "switch" (operand_to_string env op) pp_constant_expr
        | SwitchDiscriminant place, None ->
            pp_multiway "match" (place_to_string env place) pp_match_pattern
        | SwitchDiscriminant _, Some _ -> assert false)
    | Loop loop_blk ->
        Format.fprintf fmt "%sloop {\n%a%s}" indent
          (pp_block env (indent ^ indent_incr) indent_incr)
          loop_blk indent

  and pp_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (b : block) : unit =
    List.iter
      (fun st ->
        pp_statement env indent indent_incr fmt st;
        match st.kind with
        | Nop -> ()
        | _ -> pp_string fmt "\n")
      b.statements
end

module Ullbc = struct
  let pp_print_call = pp_call
  let pp_print_place = pp_place
  let pp_print_rvalue = pp_rvalue
  let pp_print_assertion = pp_assertion
  let pp_print_borrowck_statement = pp_borrowck_statement
  let pp_print_abort_kind = pp_abort_kind

  open UllbcAst

  let rec pp_statement (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : statement) : unit =
    List.iter
      (fun line -> Format.fprintf fmt "%s// %s\n" indent line)
      st.comments_before;
    pp_statement_kind env indent fmt st.kind

  and pp_statement_kind (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : statement_kind) : unit =
    match st with
    | Assign (p, rv) ->
        Format.fprintf fmt "%s%a = %a" indent (pp_print_place env) p
          (pp_print_rvalue env) rv
    | Borrowck statement ->
        Format.fprintf fmt "%s%a" indent
          (pp_print_borrowck_statement env)
          statement
    | SetDiscriminant (p, variant_id) ->
        Format.fprintf fmt "%s@discriminant(%s) = %s" indent
          (place_to_string env p)
          (variant_id_to_pretty_string variant_id)
    | Assert (asrt, abort_kind) ->
        Format.fprintf fmt "%s%a else %a" indent (pp_print_assertion env) asrt
          (pp_assert_on_failure env asrt)
          abort_kind
    | StorageLive var_id ->
        Format.fprintf fmt "%sstorage_live(%s)" indent
          (local_id_to_string env var_id)
    | StorageDead var_id ->
        Format.fprintf fmt "%sstorage_dead(%s)" indent
          (local_id_to_string env var_id)
    | PlaceMention place ->
        Format.fprintf fmt "%s_ = %s" indent (place_to_string env place)
    | Nop -> Format.fprintf fmt "%snop" indent

  let pp_switch (env : fmt_env) (indent : string) (fmt : Format.formatter)
      (data : switch_data) (branches : block_id list) : unit =
    let branch branch_id = List.nth branches (BranchId.to_int branch_id) in
    match (data.scrutinee, switch_as_if data) with
    | SwitchValue op, Some (then_branch, else_branch) ->
        let true_block = branch then_branch in
        let false_block = branch else_branch in
        Format.fprintf fmt "%sif %s -> %s else -> %s" indent
          (operand_to_string env op)
          (block_id_to_string true_block)
          (block_id_to_string false_block)
    | ((SwitchValue _ | SwitchDiscriminant _) as scrutinee), None ->
        let keyword, scrutinee =
          match scrutinee with
          | SwitchValue op -> ("switch", operand_to_string env op)
          | SwitchDiscriminant place -> ("match", place_to_string env place)
        in
        let fallback =
          data.fallback
          |> Option.map (fun branch_id ->
                 "otherwise: " ^ block_id_to_string (branch branch_id))
          |> Option.to_list
        in
        let targets =
          List.map
            (fun (case, branch_id) ->
              pp_to_string (fun fmt -> pp_match_pattern env fmt case)
              ^ ": "
              ^ block_id_to_string (branch branch_id))
            data.branches
          @ fallback
        in
        Format.fprintf fmt "%s%s %s -> %s" indent keyword scrutinee
          (String.concat ", " targets)
    | SwitchDiscriminant _, Some _ -> assert false

  let rec pp_terminator (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : terminator) : unit =
    List.iter
      (fun line -> Format.fprintf fmt "%s// %s\n" indent line)
      st.comments_before;
    pp_terminator_kind env indent fmt st.kind

  and pp_terminator_kind (env : fmt_env) (indent : string)
      (fmt : Format.formatter) (st : terminator_kind) : unit =
    match st with
    | Goto bid -> Format.fprintf fmt "%sgoto %s" indent (block_id_to_string bid)
    | Switch (data, branches) -> pp_switch env indent fmt data branches
    | Call (call, dest, tgt, unwind) ->
        Format.fprintf fmt "%s%a = %a -> %s (unwind: %s)" indent (pp_place env)
          dest (pp_print_call env "") call (block_id_to_string tgt)
          (block_id_to_string unwind)
    | Drop (kind, p, fn_ptr, tgt, unwind) ->
        let kind =
          match kind with
          | Precise -> "drop"
          | Conditional -> "conditional_drop"
        in
        Format.fprintf fmt "%s%s[%a] %s -> %s (unwind: %s)" indent kind
          (pp_fn_ptr env) fn_ptr (place_to_string env p)
          (block_id_to_string tgt)
          (block_id_to_string unwind)
    | DropEmptyBox (p, tgt, unwind) ->
        Format.fprintf fmt "%sdrop_empty_box %s -> %s (unwind: %s)" indent
          (place_to_string env p) (block_id_to_string tgt)
          (block_id_to_string unwind)
    | TAssert (asrt, tgt, unwind) ->
        Format.fprintf fmt "%sassert %a -> %s (unwind: %s)" indent
          (pp_print_assertion env) asrt (block_id_to_string tgt)
          (block_id_to_string unwind)
    | InlineAsm (asm, fallthrough, labels, on_unwind) ->
        let targets =
          Option.to_list
            (Option.map
               (fun target -> "fallthrough: " ^ block_id_to_string target)
               fallthrough)
          @ List.mapi
              (fun i target ->
                "label " ^ string_of_int i ^ ": " ^ block_id_to_string target)
              labels
        in
        let targets = targets @ [ "unwind: " ^ block_id_to_string on_unwind ] in
        Format.fprintf fmt "%s%a -> %s" indent (pp_print_inline_asm env) asm
          (String.concat ", " targets)
    | Panic (call, on_unwind) ->
        Format.fprintf fmt "%spanic(%a) -> (unwind: %s)" indent
          (pp_print_call env "") call
          (block_id_to_string on_unwind)
    | UndefinedBehavior ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          AbortUndefinedBehavior
    | UnwindTerminate (reason, _) ->
        Format.fprintf fmt "%s%a" indent (pp_print_abort_kind env)
          (AbortUnwindTerminate reason)
    | Return -> Format.fprintf fmt "%sreturn" indent
    | UnwindResume -> Format.fprintf fmt "%sunwind_continue" indent

  let pp_block (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (id : BlockId.id) (block : block) : unit =
    let indent1 = indent ^ indent_incr in
    let kind =
      match block.kind with
      | Regular -> ""
      | Cleanup -> " (cleanup)"
      | Terminate -> " (terminate)"
    in
    Format.fprintf fmt "%s%s%s: {\n" indent (block_id_to_string id) kind;
    List.iter
      (fun st -> Format.fprintf fmt "%a;\n" (pp_statement env indent1) st)
      block.statements;
    Format.fprintf fmt "%a;\n%s}"
      (pp_terminator env indent1)
      block.terminator indent

  let pp_blocks (env : fmt_env) (indent : string) (indent_incr : string)
      (fmt : Format.formatter) (blocks : block list) : unit =
    blocks
    |> BlockId.mapi (fun id block -> (id, block))
    |> pp_sep_list "\n\n"
         (fun fmt (id, block) -> pp_block env indent indent_incr fmt id block)
         fmt
end

let pp_llbc_block (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (body : LlbcAst.block) : unit =
  Llbc.pp_block env indent indent_incr fmt body

let pp_ullbc_blocks (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (blocks : UllbcAst.block list) : unit =
  Ullbc.pp_blocks env indent indent_incr fmt blocks

let pp_fun_decl (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (def : fun_decl) : unit =
  let keyword =
    (if def.signature.is_unsafe then "unsafe " else "")
    ^ abi_prefix def.signature.abi
    ^ "fn"
  in
  let intro =
    item_intro_to_string env indent keyword (IdFun def.def_id) def.item_meta
  in
  let env = fmt_env_replace_generics_and_preds env def.generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr def.generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  let n_args = List.length def.signature.inputs in
  let args_of_locals (locals : locals) =
    let env = fmt_env_set_locals env locals in
    locals.locals |> List.tl
    |> Collections.List.prefix n_args
    |> List.map (fun var -> local_id_to_string env var.index)
  in
  let arg_names =
    match def.body with
    | StructuredBody { locals; _ } | UnstructuredBody { locals; _ } ->
        args_of_locals locals
    | IntrinsicBody (_, arg_names, _, _) ->
        arg_names
        |> Collections.List.mapi (fun i name ->
               let id = LocalId.of_int (i + 1) in
               match name with
               | Some name -> name ^ "_" ^ LocalId.to_string id
               | None -> "_" ^ LocalId.to_string id)
    | ErrorBody _
    | ExternBody _
    | MissingBody
    | OpaqueBody
    | TargetDispatchBody _ ->
        List.init n_args (fun i -> "_" ^ string_of_int (i + 1))
  in
  let args = List.combine def.signature.inputs arg_names in
  Format.fprintf fmt "%s%s(" intro params;
  pp_sep_list ", "
    (fun fmt (ty, name) ->
      Format.fprintf fmt "%s: %s" name (ty_to_string env ty))
    fmt args;
  if def.signature.is_variadic then
    if def.signature.inputs = [] then Format.fprintf fmt "..."
    else Format.fprintf fmt ", ...";
  pp_string fmt ")";
  if not (ty_is_unit def.signature.output) then
    Format.fprintf fmt " -> %s" (ty_to_string env def.signature.output);
  pp_string fmt clauses;
  match def.body with
  | StructuredBody { locals; body; _ } ->
      let env = fmt_env_set_locals env locals in
      let body_indent = indent ^ indent_incr in
      Format.fprintf fmt "\n%s{\n%a\n\n%a%s}" indent
        (pp_locals env body_indent)
        locals
        (pp_llbc_block env body_indent indent_incr)
        body indent
  | UnstructuredBody { locals; body; _ } ->
      let env = fmt_env_set_locals env locals in
      let body_indent = indent ^ indent_incr in
      Format.fprintf fmt "\n%s{\n%a\n\n%a\n%s}" indent
        (pp_locals env body_indent)
        locals
        (pp_ullbc_blocks env body_indent indent_incr)
        body indent
  | ExternBody (symbol, definition) -> (
      Format.fprintf fmt "\n%s= <extern:%s>" indent symbol;
      match definition with
      | StronglyLinked definition ->
          Format.fprintf fmt " linked(strong) to %a" (pp_fun_decl_ref env)
            definition
      | WeaklyLinked definitions ->
          Format.fprintf fmt " linked(weak) to %a"
            (Format.pp_print_list
               ~pp_sep:(fun fmt () -> Format.pp_print_string fmt ", ")
               (pp_fun_decl_ref env))
            definitions
      | AllocatorShim definition ->
          Format.fprintf fmt " linked(alloc) to %a" (pp_fun_decl_ref env)
            definition
      | Unlinked -> ())
  | IntrinsicBody (name, _, fallback, fallback_is_spec) -> (
      Format.fprintf fmt "\n%s= <intrinsic:%s>" indent name;
      match fallback with
      | Some fallback ->
          let spec = if fallback_is_spec then " (spec)" else "" in
          Format.fprintf fmt " with fallback%s %a" spec (pp_fun_decl_ref env)
            fallback
      | None -> ())
  | OpaqueBody -> Format.fprintf fmt "\n%s= <opaque>" indent
  | MissingBody -> Format.fprintf fmt "\n%s= <missing>" indent
  | ErrorBody error -> Format.fprintf fmt "\n%s= error(\"%s\")" indent error.msg
  | TargetDispatchBody targets ->
      let body_indent = indent ^ indent_incr in
      Format.fprintf fmt "\n%s= target_dispatch {\n" indent;
      List.iter
        (fun (target, fdecl) ->
          Format.fprintf fmt "%s%s => %a,\n" body_indent target
            (pp_fun_decl_ref env) fdecl)
        targets;
      Format.fprintf fmt "%s}" indent
