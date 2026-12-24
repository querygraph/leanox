(* Runtime values as Lean objects for the shared decoders (Decode, and
   Ir.Decls): a value read in place from an .olean region and one the
   program just built decode alike. *)
open Ir_value

type ctx = unit
type ptr = value
type obj = value
(* Fresh addresses are 4 mod 8 and region addresses 0 mod 8. *)
let key v = address v lsr 2
let is_scalar = is_num
let small v =
  if is_num v && Z.fits_int (to_z v) then to_int v
  else fail "expected a small number, found a %s" (kind v)
let obj () v = if is_ctor v then v else fail "expected a constructor, found a %s" (kind v)
let tag = tag
let fields = nfields
let field = field_of
let byte = u8_of
let u32 v off =
  let b,start,len = scalars_of v in
  if off < 0 || off+4 > len then fail "scalar field out of range";
  Int32.to_int (Bytes.get_int32_le b (start+off)) land 0xffffffff
let string () v = to_string (view v)
(* The running Lean is LeanOx's target, whose literals have no bytes. *)
let bytes () v = fail "expected a numeral or a string, found a %s" (kind v)
let features () v = Edition.Reflexive (u8_of v 2 <> 0)
let array () v = let a = to_varray (view v) in Iarray.init a.Varray.length (Varray.get a)
let nat () o i = to_z (field_of o i)
let describe = kind
