(* Runtime values as Lean objects for the shared decoders (Decode, and
   Ir.Decls): a value read in place from an .olean region and one the
   program just built decode alike. *)
open Ir_value

type ctx = unit
type ptr = value
type obj = value
(* Fresh addresses are 4 mod 8 and region addresses 0 mod 8. *)
let key v = address v lsr 2
let is_scalar = function Int _ -> true | _ -> false
let small = function
  | Int n when Z.fits_int n -> Z.to_int n
  | v -> fail "expected a small number, found a %s" (kind v)
let obj () v = if is_ctor v then v else fail "expected a constructor, found a %s" (kind v)
let tag = tag_of
let fields = function
  | Obj o -> Array.length o.fields
  | Packed p -> fst (Region.shape p)
  | _ -> 0
let field = field_of
let byte = u8_of
let u32 v off =
  let b,start,len = scalars_of v in
  if off < 0 || off+4 > len then fail "scalar field out of range";
  Int32.to_int (Bytes.get_int32_le b (start+off)) land 0xffffffff
let string () v = match view v with
  | Str s -> s
  | v -> fail "expected a string, found a %s" (kind v)
let array () v = match view v with
  | Array a -> Iarray.init a.Varray.length (Varray.get a)
  | v -> fail "expected an array, found a %s" (kind v)
let nat () o i = match field_of o i with
  | Int z -> z
  | v -> fail "expected a number, found a %s" (kind v)
let describe = kind
