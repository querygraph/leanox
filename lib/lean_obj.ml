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
     OxCaml mixed block, as an inline record of compiled code is. When
     the object prefix cannot fit in its header the last pointer holds
     a separate block for the scalar and identity words. Lean's
     own header is 8 bytes, so the identity keeps memory at parity. A
     boxed machine word is the constructor 0 with one word, as Lean
     boxes them.
   - Everything else (arrays, references, closures, thunks, tasks, byte
     arrays, handles) is a [host] value: an extensible variant, which
     OxCaml lays out as a fully scanned block of tag 0. Keep each
     extension to a single boxed payload. *)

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

(* The eight reserved bits encode a mixed block's object count plus
   one. Lean admits 255 object fields. Keep all projections at their
   usual offsets by putting the raw suffix of a wide constructor in
   a separate block. Only the outer, fully scanned block has zero
   reserved bits. Ordinary host blocks also have zero reserved bits. *)
let max_inline = 0xff - 1
let[@inline] reserved v =
  Nativeint.to_int (Nativeint.shift_right_logical (header (to_obj v)) 56)

let[@inline] wide v = size v > max_inline + 1

let[@inline] objects v =
  match reserved v with
  | 0 -> if wide v then size v - 1 else size v
  | r -> r - 1

let[@inline] storage v =
  if reserved v = 0 && wide v then field v (size v - 1) else v

let box0 : t = repr 0
let[@inline] of_int (n : int) : t = repr n
let[@inline] is_scalar (v : t) = is_int v

(* A constructor of tag [tag] with the given object fields, [words]
   zeroed scalar words and its identity word. *)
let create tag n words =
  if n = 0 && words = 0 then of_int tag
  else begin
    if tag < 0 || tag > max_ctor then Compact.fail "constructor index %d is out of range" tag;
    if n < 0 || words < 0 || words >= Sys.max_array_length - n then
      Compact.fail "invalid constructor size";
    if n <= max_inline then alloc_ctor tag n (words+1)
    else begin
      let v = alloc_ctor tag (n+1) 0 in
      set_field v n (alloc_ctor 0 0 (words+1));
      v
    end
  end

let[@inline always] map_ctor tag fields ~words f =
  let v = create tag (Array.length fields) words in
  Array.iteri (fun i field -> set_field v i (f field)) fields;
  v

let ctor tag fields words = map_ctor tag fields ~words Fun.id

let[@inline] tag (v : t) = if is_int v then (obj v : int) else block_tag v
(* The scalar word i of a constructor, counted after its object fields. *)
let word v i = let v = storage v in get_word v (objects v + i)
let set_word_at v i w = let v = storage v in set_word v (objects v + i) w
(* The number of scalar words of a constructor. *)
let words v = let v = storage v in size v - objects v - 1

(* Scalars of 1, 2, 4 or 8 bytes by byte offset into the scalar area,
   zero-extended; the caller checks the offset against [words]. *)
let[@inline] get_scalar v off width =
  let v = storage v in get_bytes v (8 * objects v + off) width
let[@inline] set_scalar v off width w =
  let v = storage v in set_bytes v (8 * objects v + off) width w

(* A constructor's identity: 0 until claimed; [claim v a] sets it to [a]
   unless another domain claimed it first, and returns the one kept. *)
let id v = get_id (storage v)
let claim v a = claim_id (storage v) a

let box_word (w : int64) = let v = ctor 0 [||] 1 in set_word_at v 0 w; v
let unbox_word v = get_word v 0

type host = ..


(* What a value is, for code that does not know its type: saving a
   region, showing a value. *)
type kind = Scalar | Nat | String | Ctor | Host

(* Every inline constructor has a raw identity word, so only wide
   constructors and host values have fully scanned blocks. *)
let[@inline] is_host (v : t) =
  block_tag v = 0 && reserved v = 0 && not (wide v)

let kind (v : t) =
  if is_int v then Scalar
  else match block_tag v with
    | t when t = Obj.string_tag -> String
    | t when t = Obj.custom_tag -> Nat
    | t when t <= max_ctor -> if is_host v then Host else Ctor
    | t -> Compact.fail "not a Lean value (block tag %d)" t
