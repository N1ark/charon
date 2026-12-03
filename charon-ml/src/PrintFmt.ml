(** The pretty-printer. *)

include Generated_PrintFmt

let ty_to_string env ty = pp_to_string (fun fmt -> pp_ty env fmt ty)
