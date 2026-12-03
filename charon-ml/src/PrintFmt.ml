(** The pretty-printer. *)

include Generated_PrintFmt

let rec ty_to_string env ty = pp_to_string (fun fmt -> pp_ty env fmt ty)

and constant_expr_to_string env cv =
  pp_to_string (fun fmt -> pp_constant_expr env fmt cv)

let trait_type_constraint_to_string env ttc =
  pp_to_string (fun fmt -> pp_trait_type_constraint env fmt ttc)
