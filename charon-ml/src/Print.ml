(** Compatibility string API for pretty-printing.

    Formatter implementations live in [PrintFmt] so opening [Print] only brings
    the legacy string conversion API into scope. *)

open Types
open GAst

type fmt_env = PrintFmt.fmt_env

open Values
open Meta
open Expressions
open TypesUtils
open GAstUtils
open PrintUtils
open PrintFmt

let abi_prefix abi : string =
  if rustc_extern_abi_is_rust abi then ""
  else
    "extern \""
    ^ pp_to_string (rustc_extern_abi_pretty abi PrintUtils.empty_fmt_env)
    ^ "\" "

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

let pp_ref_kind (fmt : Format.formatter) (rk : ref_kind) : unit =
  match rk with
  | RMut -> pp_string fmt "Mut"
  | RShared -> pp_string fmt "Shared"

let type_var_id_to_pretty_string (id : type_var_id) : string =
  "@Type" ^ TypeVarId.to_string id

let const_generic_var_id_to_pretty_string (id : const_generic_var_id) : string =
  "@ConstGeneric" ^ ConstGenericVarId.to_string id

let const_generic_param_to_string (ty_to_string : ty -> string)
    (v : const_generic_param) : string =
  "const " ^ v.name ^ " : " ^ ty_to_string v.ty

let type_decl_id_to_pretty_string (id : type_decl_id) : string =
  "@Adt" ^ TypeDeclId.to_string id

let fun_decl_id_to_pretty_string (id : FunDeclId.id) : string =
  "@Fun" ^ FunDeclId.to_string id

let global_decl_id_to_pretty_string (id : GlobalDeclId.id) : string =
  "@Global" ^ GlobalDeclId.to_string id

let trait_decl_id_to_pretty_string (id : trait_decl_id) : string =
  "@TraitDecl" ^ TraitDeclId.to_string id

let trait_impl_id_to_pretty_string (id : trait_impl_id) : string =
  "@TraitImpl" ^ TraitImplId.to_string id

let variant_id_to_pretty_string (id : variant_id) : string =
  "Variant@" ^ VariantId.to_string id

let field_id_to_pretty_string (id : field_id) : string =
  "Field@" ^ FieldId.to_string id

let current_binding_level_suffix (env : fmt_env) : string =
  binding_level_suffix (List.length env.generics - 1)

let find_type_decl (env : fmt_env) (id : type_decl_id) : type_decl option =
  Option.bind env.crate (fun crate ->
      TypeDeclId.Map.find_opt id crate.type_decls)

let item_id_to_pretty_string (id : item_id) : string =
  match id with
  | IdType id -> type_decl_id_to_pretty_string id
  | IdFun id -> fun_decl_id_to_pretty_string id
  | IdGlobal id -> global_decl_id_to_pretty_string id
  | IdTraitDecl id -> trait_decl_id_to_pretty_string id
  | IdTraitImpl id -> trait_impl_id_to_pretty_string id

let trait_clause_id_to_string_for_env (env : fmt_env) (id : trait_clause_id) :
    string =
  trait_clause_id_to_string_with_suffix (current_binding_level_suffix env) id

let adt_field_to_string (env : fmt_env) (def_id : TypeDeclId.id)
    (opt_variant_id : VariantId.id option) (field_id : FieldId.id) :
    string option =
  match find_type_decl env def_id with
  | None -> None
  | Some { kind = Opaque; _ } -> None
  | Some def ->
      let fields = type_decl_get_fields def opt_variant_id in
      let field = FieldId.nth fields field_id in
      Some field.field_name

let local_to_string (v : local) : string = local_to_string_with_id v
let region_to_string env region = region_to_string_with ty_to_string env region

let poly_trait_ref_to_string env (tr : poly_trait_ref) =
  pp_to_string (fun fmt -> pp_poly_trait_ref env fmt tr)

(** Return two lists:
    - one for the regions, types, const generics
    - one for the trait refs *)
let generic_args_to_strings (env : fmt_env) (generics : generic_args) :
    string list * string list =
  let { regions; types; const_generics; trait_refs } = generics in
  let regions = List.map (region_to_string env) regions in
  let types = List.map (ty_to_string env) types in
  let cgs = List.map (constant_expr_to_string env) const_generics in
  let params = List.flatten [ regions; types; cgs ] in
  let trait_refs = List.map (poly_trait_ref_to_string env) trait_refs in
  (params, trait_refs)

let pp_generic_args_for_fn (env : fmt_env) (fmt : Format.formatter)
    (generics : generic_args) : unit =
  pp_generic_args env fmt generics

let pp_trait_decl_ref_as_impl (env : fmt_env) (fmt : Format.formatter)
    (tr : trait_decl_ref) : unit =
  match tr.generics.types with
  | self_ty :: types ->
      let generics = { tr.generics with types } in
      Format.fprintf fmt "%a for %a" (pp_trait_decl_ref env)
        { tr with generics } (pp_ty env) self_ty
  | [] -> pp_trait_decl_ref env fmt tr

let trait_param_to_string env clause =
  pp_to_string (fun fmt -> pp_trait_param env fmt clause)

let generic_params_to_strings (env : fmt_env) (generics : generic_params) :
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

let pp_adt_variant (env : fmt_env) (def_id : TypeDeclId.id)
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

let adt_field_names (env : fmt_env) (def_id : TypeDeclId.id)
    (opt_variant_id : VariantId.id option) : string list option =
  match find_type_decl env def_id with
  | None -> None
  | Some { kind = Opaque; _ } -> None
  | Some def ->
      let fields = type_decl_get_fields def opt_variant_id in
      Some (List.map (fun f -> f.field_name) fields)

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

(** Print a built-in attribute the way it is written in the source. *)
let pp_item_intro (env : fmt_env) (_indent : string) (keyword : string)
    (id : item_id) (fmt : Format.formatter) (meta : item_meta) : unit =
  item_meta_item_intro meta env fmt (str_pretty keyword) id

(** Small helper *)
let pp_fun_sig_with_name (env : fmt_env) (indent : string)
    (indent_incr : string) (attribute : string option) (name : string option)
    (args : local list option) (fmt : Format.formatter) (sg : bound_fun_sig) :
    unit =
  let { item_binder_params = generics; item_binder_value = sg; _ } = sg in
  let env = fmt_env_replace_generics_and_preds env generics in
  let ty_to_string = ty_to_string env in

  (* Unsafe keyword *)
  let unsafe = if sg.is_unsafe then "unsafe " else "" in
  let abi = abi_prefix sg.abi in

  (* Generics and predicates *)
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in

  (* Return type *)
  let ret_ty = sg.output in
  let ret_ty = if ty_is_unit ret_ty then "" else " -> " ^ ty_to_string ret_ty in

  (* Arguments *)
  let pp_args fmt =
    match args with
    | None ->
        pp_sep_list ", "
          (fun fmt ty -> pp_string fmt (ty_to_string ty))
          fmt sg.inputs
    | Some args ->
        let args = List.combine args sg.inputs in
        pp_sep_list ", "
          (fun fmt (var, rty) ->
            Format.fprintf fmt "%s : %s" (local_to_string var)
              (ty_to_string rty))
          fmt args
  in

  let attribute =
    match attribute with
    | None -> ""
    | Some attr -> attr ^ " "
  in
  let name =
    match name with
    | None -> ""
    | Some name -> " " ^ name
  in
  let variadic =
    if not sg.is_variadic then "" else if sg.inputs = [] then "..." else ", ..."
  in
  Format.fprintf fmt "%s%s%s%sfn%s%s(%t%s)%s%s" indent attribute unsafe abi name
    params pp_args variadic ret_ty clauses

let pp_fun_sig (env : fmt_env) (indent : string) (indent_incr : string)
    (fmt : Format.formatter) (sg : fun_sig item_binder) : unit =
  let { item_binder_params = generics; item_binder_value = sg; _ } = sg in
  let env = fmt_env_replace_generics_and_preds env generics in
  let params, clauses =
    predicates_and_trait_clauses_to_string env indent indent_incr generics
  in
  let params =
    if params = [] then "" else "<" ^ String.concat ", " params ^ ">"
  in
  Format.fprintf fmt "%s%s%sfn%s(" indent
    (if sg.is_unsafe then "unsafe " else "")
    (abi_prefix sg.abi) params;
  pp_sep_list ", "
    (fun fmt ty -> pp_string fmt (ty_to_string env ty))
    fmt sg.inputs;
  if sg.is_variadic then
    pp_string fmt (if sg.inputs = [] then "..." else ", ...");
  pp_string fmt ")";
  if not (ty_is_unit sg.output) then
    Format.fprintf fmt " -> %s" (ty_to_string env sg.output);
  pp_string fmt clauses

let crate_to_fmt_env (crate : crate) : fmt_env =
  { crate = Some crate; generics = []; locals = []; indent_level = 0 }

let pp_crate (fmt : Format.formatter) (m : crate) : unit =
  let env : fmt_env = crate_to_fmt_env m in
  let first = ref true in
  let emit (pp : Format.formatter -> unit) : unit =
    if !first then first := false else pp_string fmt "\n\n";
    pp fmt
  in
  let emit_string s = emit (fun fmt -> pp_string fmt s) in
  let format_item (id : item_id) : unit =
    match id with
    | IdType id -> (
        match TypeDeclId.Map.find_opt id m.type_decls with
        | Some d -> emit (fun fmt -> pp_type_decl env fmt d)
        | None ->
            emit_string ("Missing decl: " ^ item_id_to_pretty_string (IdType id))
        )
    | IdGlobal id -> (
        match GlobalDeclId.Map.find_opt id m.global_decls with
        | Some d -> emit (fun fmt -> pp_global_decl env fmt d)
        | None ->
            emit_string
              ("Missing decl: " ^ item_id_to_pretty_string (IdGlobal id)))
    | IdTraitDecl id -> (
        match TraitDeclId.Map.find_opt id m.trait_decls with
        | Some d -> emit (fun fmt -> pp_trait_decl env fmt d)
        | None ->
            emit_string
              ("Missing decl: " ^ item_id_to_pretty_string (IdTraitDecl id)))
    | IdTraitImpl id -> (
        match TraitImplId.Map.find_opt id m.trait_impls with
        | Some d -> emit (fun fmt -> pp_trait_impl env fmt d)
        | None ->
            emit_string
              ("Missing decl: " ^ item_id_to_pretty_string (IdTraitImpl id)))
    | IdFun id -> (
        match FunDeclId.Map.find_opt id m.fun_decls with
        | Some d -> emit (fun fmt -> pp_fun_decl env fmt d)
        | None ->
            emit_string ("Missing decl: " ^ item_id_to_pretty_string (IdFun id))
        )
  in
  let ids_of_group = function
    | NonRecGroup id -> [ id ]
    | RecGroup ids -> ids
  in
  Option.iter
    (fun entry_point ->
      emit (fun fmt ->
          Format.fprintf fmt "// Entry point: %a" (pp_fun_decl_ref env)
            entry_point))
    m.entry_point;
  (match m.declarations with
  | None ->
      List.iter
        (fun d -> emit (fun fmt -> pp_type_decl env fmt d))
        (TypeDeclId.Map.values m.type_decls);
      List.iter
        (fun d -> emit (fun fmt -> pp_global_decl env fmt d))
        (GlobalDeclId.Map.values m.global_decls);
      List.iter
        (fun d -> emit (fun fmt -> pp_trait_decl env fmt d))
        (TraitDeclId.Map.values m.trait_decls);
      List.iter
        (fun d -> emit (fun fmt -> pp_trait_impl env fmt d))
        (TraitImplId.Map.values m.trait_impls);
      List.iter
        (fun d -> emit (fun fmt -> pp_fun_decl env fmt d))
        (FunDeclId.Map.values m.fun_decls)
  | Some declarations ->
      declarations
      |> List.iter (function
           | TypeGroup g ->
               List.iter (fun id -> format_item (IdType id)) (ids_of_group g)
           | FunGroup g ->
               List.iter (fun id -> format_item (IdFun id)) (ids_of_group g)
           | GlobalGroup g ->
               List.iter (fun id -> format_item (IdGlobal id)) (ids_of_group g)
           | TraitDeclGroup g ->
               List.iter
                 (fun id -> format_item (IdTraitDecl id))
                 (ids_of_group g)
           | TraitImplGroup g ->
               List.iter
                 (fun id -> format_item (IdTraitImpl id))
                 (ids_of_group g)
           | MixedGroup g -> List.iter format_item (ids_of_group g)));
  if not !first then pp_string fmt "\n\n"

let integer_type_to_string ty =
  PrintFmt.pp_to_string
    (PrintFmt.integer_type_pretty ty PrintUtils.empty_fmt_env)

let float_type_to_string ty =
  PrintFmt.pp_to_string (PrintFmt.float_type_pretty ty PrintUtils.empty_fmt_env)

let scalar_type_to_string ty =
  PrintFmt.pp_to_string
    (PrintFmt.scalar_type_pretty ty PrintUtils.empty_fmt_env)

let big_int_to_string bi =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_big_int fmt bi)

let integer_value_to_string v =
  PrintFmt.pp_to_string
    (PrintFmt.integer_value_pretty v PrintUtils.empty_fmt_env)

let float_value_to_string fv =
  PrintFmt.pp_to_string
    (PrintFmt.float_value_pretty fv PrintUtils.empty_fmt_env)

let g_region_group_to_string rid_to_string id_to_string gr =
  PrintFmt.pp_to_string (fun fmt ->
      pp_g_region_group
        (fun fmt rid -> Format.pp_print_string fmt (rid_to_string rid))
        (fun fmt id -> Format.pp_print_string fmt (id_to_string id))
        fmt gr)

let region_var_group_to_string gr =
  PrintFmt.pp_to_string (fun fmt -> pp_region_var_group fmt gr)

let region_var_groups_to_string gl =
  PrintFmt.pp_to_string (fun fmt -> pp_region_var_groups fmt gl)

let ref_kind_to_string rk =
  PrintFmt.pp_to_string (fun fmt -> pp_ref_kind fmt rk)

let builtin_adt_to_string _ = "Box"

let de_bruijn_var_to_pretty_string show_varid var =
  PrintFmt.de_bruijn_var_to_pretty_string show_varid var

let region_db_var_to_pretty_string var =
  PrintFmt.region_db_var_to_pretty_string var

let type_db_var_to_pretty_string var = PrintFmt.type_db_var_to_pretty_string var
let type_param_to_string tv = PrintFmt.type_param_to_string tv

let const_generic_db_var_to_pretty_string var =
  PrintFmt.const_generic_db_var_to_pretty_string var

let trait_clause_id_to_pretty_string id =
  PrintFmt.trait_clause_id_to_pretty_string id

let trait_db_var_to_pretty_string var =
  PrintFmt.trait_db_var_to_pretty_string var

let region_param_to_string_at_depth binder_depth rv =
  PrintFmt.region_param_to_string_at_depth binder_depth rv

let region_param_to_string env rv = PrintFmt.region_param_to_string env rv

let anonymous_region_param_to_string env var r =
  PrintFmt.anonymous_region_param_to_string env var r

let trait_clause_id_to_string_with_suffix level_suffix id =
  PrintFmt.trait_clause_id_to_string_with_suffix level_suffix id

let trait_clause_id_to_string _ id =
  PrintFmt.trait_clause_id_to_pretty_string id

let trait_clause_var_to_string env var =
  PrintFmt.trait_clause_var_to_string env var

let region_db_var_to_string env var = PrintFmt.region_db_var_to_string env var
let type_db_var_to_string env var = PrintFmt.type_db_var_to_string env var

let const_generic_db_var_to_string env var =
  PrintFmt.const_generic_db_var_to_string env var

let trait_db_var_to_string env var = PrintFmt.trait_db_var_to_string env var

let region_binder_to_string value_to_string env rb =
  PrintFmt.pp_to_string (fun fmt ->
      PrintFmt.pp_region_binder PrintFmt.ty_to_string
        (fun env fmt value ->
          Format.pp_print_string fmt (value_to_string env value))
        env fmt rb)

let type_decl_id_to_string env def_id =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_type_decl_id env fmt def_id)

let type_decl_ref_to_string env tref =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_type_decl_ref env fmt tref)

let fun_decl_id_to_string env id =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_fun_decl_id env fmt id)

let fun_decl_ref_to_string env fn =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_fun_decl_ref env fmt fn)

let global_decl_id_to_string env def_id =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_global_decl_id env fmt def_id)

let global_decl_ref_to_string env gr =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_global_decl_ref env fmt gr)

let trait_decl_id_to_string env id =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_trait_decl_id env fmt id)

let trait_impl_id_to_string env id =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_trait_impl_id env fmt id)

let trait_impl_ref_to_string env iref =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_trait_impl_ref env fmt iref)

let byte_to_string env cv =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_byte env fmt cv)

let unsizing_metadata_to_string env meta =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_unsizing_metadata env fmt meta)

let constant_expr_to_string env cv =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_constant_expr env fmt cv)

let fn_ptr_to_string env ptr =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_fn_ptr env fmt ptr)

let ty_to_string env ty =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_ty env fmt ty)

let dyn_predicate_to_string env pred =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_dyn_predicate env fmt pred)

let generic_args_to_string env generics =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_generic_args env fmt generics)

let generic_args_to_string_for_fn env generics =
  PrintFmt.pp_to_string (fun fmt -> pp_generic_args_for_fn env fmt generics)

let trait_ref_to_string env tr =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_trait_ref env fmt tr)

let trait_decl_ref_to_string env tr =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_trait_decl_ref env fmt tr)

let trait_decl_ref_as_impl_to_string env tr =
  PrintFmt.pp_to_string (fun fmt -> pp_trait_decl_ref_as_impl env fmt tr)

let impl_elem_to_string env elem =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_impl_elem env fmt elem)

let path_elem_to_string env elem =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_path_elem env fmt elem)

let name_to_string env name =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_name env fmt name)

let raw_attribute_to_string attr =
  PrintFmt.pp_to_string
    (PrintFmt.raw_attribute_pretty attr PrintUtils.empty_fmt_env)

let adt_variant_to_string env def_id variant_id =
  PrintFmt.pp_to_string (fun fmt -> pp_adt_variant env def_id fmt variant_id)

let field_to_string env f =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_field env fmt f)

let variant_to_string env v =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_variant env fmt v)

let trait_type_constraint_to_string env ttc =
  PrintFmt.pp_to_string (fun fmt ->
      PrintFmt.pp_trait_type_constraint env fmt ttc)

let generic_params_to_string_single_line env generics =
  PrintFmt.pp_to_string (fun fmt ->
      pp_generic_params_single_line env fmt generics)

let item_intro_to_string env indent keyword id meta =
  PrintFmt.pp_to_string (fun fmt ->
      pp_item_intro env indent keyword id fmt meta)

let type_decl_to_string env def =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_type_decl env fmt def)

let local_id_to_pretty_string id = PrintFmt.local_id_to_pretty_string id
let local_id_to_string env id = PrintFmt.local_id_to_string env id

let (var_id_to_pretty_string
     [@ocaml.alert deprecated "use [local_id_to_pretty_string] instead"]) =
  local_id_to_pretty_string

let (var_id_to_string
     [@ocaml.alert deprecated "use [local_id_to_string] instead"]) =
  local_id_to_string

let (var_to_string [@ocaml.alert deprecated "use [local_to_string] instead"]) =
  local_to_string

let place_to_string env p =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_place env fmt p)

let cast_kind_to_string env cast =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_cast_kind env fmt cast)

let nullop_to_string env op =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_nullop env fmt op)

let unop_to_string env unop =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_unop env fmt unop)

let overflow_mode_to_string mode =
  PrintFmt.pp_to_string
    (PrintFmt.overflow_mode_pretty mode PrintUtils.empty_fmt_env)

let binop_to_string binop =
  PrintFmt.pp_to_string (PrintFmt.binop_pretty binop PrintUtils.empty_fmt_env)

let operand_to_string env op =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_operand env fmt op)

let rvalue_to_string env rv =
  PrintFmt.pp_to_string (fun fmt -> PrintFmt.pp_rvalue env fmt rv)

let item_id_to_string (id : item_id) : string =
  match id with
  | IdFun id -> FunDeclId.to_string id
  | IdGlobal id -> GlobalDeclId.to_string id
  | IdType id -> TypeDeclId.to_string id
  | IdTraitDecl id -> TraitDeclId.to_string id
  | IdTraitImpl id -> TraitImplId.to_string id

let fn_operand_to_string env op =
  PrintFmt.pp_to_string (PrintFmt.fn_operand_pretty op env)

let call_to_string env _indent call =
  PrintFmt.pp_to_string (PrintFmt.call_pretty call env)

let assertion_to_string env a =
  PrintFmt.pp_to_string (PrintFmt.assertion_pretty a env)

let abort_kind_to_string env a =
  PrintFmt.pp_to_string (PrintFmt.abort_kind_pretty a env)

let fun_sig_with_name_to_string env indent indent_incr attribute name args sg =
  PrintFmt.pp_to_string (fun fmt ->
      pp_fun_sig_with_name env indent indent_incr attribute name args fmt sg)

let fun_sig_to_string env indent indent_incr sg =
  PrintFmt.pp_to_string (fun fmt -> pp_fun_sig env indent indent_incr fmt sg)

(* The declarations are indented by [env.indent_level]: [indent] and [indent_incr]
   are ignored. *)
let trait_decl_to_string env _indent _indent_incr def =
  PrintFmt.pp_to_string (PrintFmt.trait_decl_pretty def env)

let trait_impl_to_string env _indent _indent_incr def =
  PrintFmt.pp_to_string (PrintFmt.trait_impl_pretty def env)

let global_decl_to_string env _indent _indent_incr def =
  PrintFmt.pp_to_string (PrintFmt.global_decl_pretty def env)

let fun_decl_to_string env _indent _indent_incr def =
  PrintFmt.pp_to_string (PrintFmt.fun_decl_pretty def env)

let crate_to_string m = PrintFmt.pp_to_string (fun fmt -> pp_crate fmt m)

(* The statements are indented by [env.indent_level]: [indent] and [indent_incr]
   are ignored. *)
module Llbc = struct
  let statement_to_string env _indent _indent_incr st =
    PrintFmt.pp_to_string (PrintFmt.llbc_statement_pretty st env)

  let block_to_string env _indent _indent_incr b =
    PrintFmt.pp_to_string (PrintFmt.llbc_block_pretty b env)
end

module Ullbc = struct
  let statement_to_string env _indent st =
    PrintFmt.pp_to_string (PrintFmt.ullbc_statement_pretty st env)

  let terminator_to_string env _indent st =
    PrintFmt.pp_to_string (PrintFmt.terminator_pretty st env)

  let block_to_string env _indent _indent_incr block =
    PrintFmt.pp_to_string (PrintFmt.ullbc_block_pretty block env)
end
