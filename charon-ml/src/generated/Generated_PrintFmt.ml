(** WARNING: this file is partially auto-generated. Do not edit `PrintFmt.ml` by
    hand. Edit `generate_ml/templates/PrintFmt.ml` instead, or improve the code
    generation tool so avoid the need for hand-writing things.

    `generate_ml/templates/PrintFmt.ml` contains the manual definitions and some
    `(* __REPLACEn__ *)` comments. These comments are replaced by auto-generated
    definitions by running `make generate-asts` in the crate root. The
    code-generation code is in `charon/src/bin/generate-asts`. *)

open Values
open Types
include PrintUtils

let rec float_type_pretty : float_type -> fmt_ctx -> Format.formatter -> unit =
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
  | TFloat ty -> float_type_pretty ty c fmt
  | TBool -> str_pretty "bool" c fmt
  | TChar -> str_pretty "char" c fmt

and pp_scalar_type (env : fmt_ctx) (fmt : Format.formatter) (x : scalar_type) :
    unit =
  scalar_type_pretty x env fmt
