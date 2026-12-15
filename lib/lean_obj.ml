(* Lean values as OxCaml values: the one representation that compiled
   code (tools/ir_aot) and the interpreter share.

   - A scalar, a constructor without fields and a natural number below
     2^62 are immediates; a larger natural is Zarith's custom block, so a
     Nat is a Z.t either way.
   - A String is an OxCaml string.
   - A constructor is a block whose tag is Lean's constructor index (at
     most [max_ctor]), its object fields first, then its scalar area as
     raw 64-bit words the collector skips, then one raw identity word
     (0 until [address] first asks, then claimed by compare-and-set): an
     OxCaml mixed block, as an inline record of compiled code is. Lean's
     own header is 8 bytes, so the identity keeps memory at parity. A
     boxed machine word is the constructor 0 with one word, as Lean
     boxes them.
   - Everything else (arrays, references, closures, thunks, tasks, byte
     arrays, handles) is a [host] value: an extensible variant, which
     OxCaml lays out as a block of tag 0 whose first field is the
     constructor's slot, an object block no Lean value is. *)

(* A Lean value: an OxCaml value never a flat float, so arrays of them
   are arrays of pointers and immediates, read without a float check. *)
type t : value non_float

(* The casts between Lean values and OxCaml's. [repr] takes anything but
   an OxCaml float (a Lean float is a host value); [obj] reads a value as
   the type a check of its kind has established. *)
external to_obj : t -> Obj.t = "%identity"
external of_obj : Obj.t -> t = "%identity"
let[@inline] repr x = of_obj (Obj.repr x)
let[@inline] obj v = Obj.obj (to_obj v)
let[@inline] is_int v = Obj.is_int (to_obj v)
let[@inline] is_block v = Obj.is_block (to_obj v)
(* A block's header, read inline (Obj.tag is a call into the runtime):
   the tag in its low 8 bits; OxCaml's 8 reserved top bits hold, for a
   mixed block, its scannable prefix plus one (caml/mlvalues.h). *)
external header : Obj.t -> nativeint = "%get_header"
let[@inline] block_tag v = Nativeint.to_int (header (to_obj v)) land 0xff
let[@inline] size v = Obj.size (to_obj v)
let[@inline] field v i = of_obj (Obj.field (to_obj v) i)
let[@inline] set_field v i x = Obj.set_field (to_obj v) i (to_obj x)

let max_ctor = 243

external alloc_ctor : int -> int -> int -> t = "leanox_alloc_ctor"
external get_word : t -> (int [@untagged]) -> (int64 [@unboxed])
  = "leanox_get_word_byte" "leanox_get_word" [@@noalloc]
external set_word : t -> (int [@untagged]) -> (int64 [@unboxed]) -> unit
  = "leanox_set_word_byte" "leanox_set_word" [@@noalloc]
external get_bytes : t -> (int [@untagged]) -> (int [@untagged]) -> (int64 [@unboxed])
  = "leanox_get_bytes_byte" "leanox_get_bytes" [@@noalloc]
external set_bytes : t -> (int [@untagged]) -> (int [@untagged]) -> (int64 [@unboxed]) -> unit
  = "leanox_set_bytes_byte" "leanox_set_bytes" [@@noalloc]
external get_id : t -> (int [@untagged]) = "leanox_get_id_byte" "leanox_get_id" [@@noalloc]
external claim_id : t -> (int [@untagged]) -> (int [@untagged])
  = "leanox_claim_id_byte" "leanox_claim_id" [@@noalloc]

(* The scannable prefix of a block: its object fields. *)
let[@inline] objects v =
  match Nativeint.to_int (Nativeint.shift_right_logical (header (to_obj v)) 56) with
  | 0 -> size v
  | r -> r - 1

let box0 : t = repr 0
let[@inline] of_int (n : int) : t = repr n
let[@inline] is_scalar (v : t) = is_int v

(* A constructor of tag [tag] with the given object fields, [words]
   zeroed scalar words and its identity word. *)
let ctor tag (fields : t array) words : t =
  let n = Array.length fields in
  if n = 0 && words = 0 then of_int tag
  else begin
    if tag > max_ctor then Compact.fail "constructor index %d is out of range" tag;
    let v = alloc_ctor tag n (words+1) in
    Array.iteri (fun i f -> set_field v i f) fields;
    v
  end

let[@inline] tag (v : t) = if is_int v then (obj v : int) else block_tag v
(* The scalar word i of a constructor, counted after its object fields. *)
let word v i = get_word v (objects v + i)
let set_word_at v i w = set_word v (objects v + i) w
(* The number of scalar words of a constructor. *)
let words v = size v - objects v - 1

(* Scalars of 1, 2, 4 or 8 bytes by byte offset into the scalar area,
   zero-extended; the caller checks the offset against [words]. *)
let[@inline] get_scalar v off width = get_bytes v (8 * objects v + off) width
let[@inline] set_scalar v off width w = set_bytes v (8 * objects v + off) width w

(* A constructor's identity: 0 until claimed; [claim v a] sets it to [a]
   unless another domain claimed it first, and returns the one kept. *)
let id = get_id
let claim = claim_id

let box_word (w : int64) = let v = ctor 0 [||] 1 in set_word_at v 0 w; v
let unbox_word v = get_word v 0

type host = ..


(* What a value is, for code that does not know its type: saving a
   region, showing a value. *)
type kind = Scalar | Nat | String | Ctor | Host

let is_host (v : t) =
  block_tag v = 0 && size v >= 1 && objects v >= 1 &&
  (let s = field v 0 in is_block s && block_tag s = Obj.object_tag)

let kind (v : t) =
  if is_int v then Scalar
  else match block_tag v with
    | t when t = Obj.string_tag -> String
    | t when t = Obj.custom_tag -> Nat
    | t when t <= max_ctor -> if is_host v then Host else Ctor
    | t -> Compact.fail "not a Lean value (block tag %d)" t
