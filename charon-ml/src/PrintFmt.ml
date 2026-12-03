(** The pretty-printer. *)

open Types
open GAst
open PrintUtils
include Generated_PrintFmt

let rec ty_to_string env ty = pp_to_string (fun fmt -> pp_ty env fmt ty)

and constant_expr_to_string env cv =
  pp_to_string (fun fmt -> pp_constant_expr env fmt cv)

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

let pp_field (env : fmt_env) (fmt : Format.formatter) (f : field) : unit =
  Format.fprintf fmt "%s: %s" f.field_name (ty_to_string env f.field_ty)

let pp_variant (env : fmt_env) (fmt : Format.formatter) (v : variant) : unit =
  if v.fields = [] then pp_string fmt v.variant_name
  else
    Format.fprintf fmt "%s { %a }" v.variant_name
      (pp_sep_list ", " (pp_field env))
      v.fields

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
let pp_item_intro (env : fmt_env) (_indent : string) (keyword : string)
    (id : item_id) (fmt : Format.formatter) (meta : item_meta) : unit =
  item_meta_item_intro meta env fmt (str_pretty keyword) id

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
                Format.fprintf fmt "%s%t\n" indent1
                  (attribute_unindented attr env))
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
