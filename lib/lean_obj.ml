(* Lean values as OxCaml values: the one representation that compiled
   code (tools/ir_aot) and the interpreter share.

   - A scalar, a constructor without fields and a natural number below
     2^62 are immediates; a larger natural is Zarith's custom block, so a
     Nat is a Z.t either way.
   - A String is an OxCaml string.
   - A constructor is a block whose tag is Lean's constructor index plus
     one (so 1 to [max_ctor] + 1), its object fields first, then its scalar area as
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
     extension to a single boxed payload. Tag 0 is theirs alone, so one
     header read tells a constructor from a host value. *)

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
(* Object fields of a constructor block, read and written as an array
   of pointers: Obj.field and Obj.set_field must test every block for a
   flat float array (tag 254) and box or unbox, but a constructor's tag
   is at most [max_ctor] + 1, so these are plain loads and stores (the
   store keeps its write barrier). Callers pass constructor blocks only,
   with the index in range. *)
external pointer_get : Obj.t ref array -> int -> Obj.t ref = "%array_unsafe_get"
external pointer_set : Obj.t ref array -> int -> Obj.t ref -> unit = "%array_unsafe_set"
let[@inline] field v i = of_obj (Obj.repr (pointer_get (Obj.magic v) i))
let[@inline] set_field v i x = pointer_set (Obj.magic v) i (Obj.magic x)

let max_ctor = 243
(* The block tag of a constructor and the constructor index of a block,
   which must be a constructor. *)
let[@inline] block_tag_of_ctor index = index + 1
let[@inline] ctor_index v = block_tag v - 1
let[@inline] is_ctor_block v = is_block v && (let t = block_tag v in t <> 0 && t <= max_ctor + 1)

external alloc_ctor : int -> int -> int -> t = "leanox_alloc_ctor"

(* The raw words of a mixed block, read and written in place by byte
   offset from its first field: the compiler's unchecked bytes
   primitives are plain loads and stores, little-endian as Lean's
   scalar area. Callers check offsets against the block's size. *)
external get8 : t -> int -> char = "%bytes_unsafe_get"
external get16 : t -> int -> int = "%caml_bytes_get16u"
external get32 : t -> int -> int32 = "%caml_bytes_get32u"
external get64 : t -> int -> int64 = "%caml_bytes_get64u"
external set8 : t -> int -> char -> unit = "%bytes_unsafe_set"
external set16 : t -> int -> int -> unit = "%caml_bytes_set16u"
external set32 : t -> int -> int32 -> unit = "%caml_bytes_set32u"
external set64 : t -> int -> int64 -> unit = "%caml_bytes_set64u"
let () = assert (not Sys.big_endian)

let[@inline] get_word v i = get64 v (8 * i)
let[@inline] set_word v i w = set64 v (8 * i) w
(* WIDTH (1, 2, 4 or 8) bytes at byte AT, zero-extended. *)
let[@inline] get_bytes v at width = match width with
  | 1 -> Int64.of_int (Char.code (get8 v at))
  | 2 -> Int64.of_int (get16 v at)
  | 4 -> Int64.logand (Int64.of_int32 (get32 v at)) 0xffffffffL
  | _ -> get64 v at
let[@inline] set_bytes v at width w = match width with
  | 1 -> set8 v at (Char.unsafe_chr (Int64.to_int w land 0xff))
  | 2 -> set16 v at (Int64.to_int w land 0xffff)
  | 4 -> set32 v at (Int64.to_int32 w)
  | _ -> set64 v at w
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
    if n <= max_inline then alloc_ctor (block_tag_of_ctor tag) n (words+1)
    else begin
      let v = alloc_ctor (block_tag_of_ctor tag) (n+1) 0 in
      set_field v n (alloc_ctor 0 0 (words+1));
      v
    end
  end

(* Shapes the generated variants cover are allocated by OCaml, fields
   written as the block is made (no C call, no write barrier). *)
let[@inline] fits tag n words =
  n <= Ctor_shapes.max_objects && words < Ctor_shapes.max_words && tag >= 0 && tag <= Ctor_shapes.max_ctor

(* Fields are read through [f] one at a time, never gathered into a new
   array: an array whose first element is a boxed float would be made
   flat. *)
(* A constructor whose field i is [f i], its scalar words zero. *)
let[@inline] init_ctor tag n ~words f =
  if n = 0 && words = 0 then of_int tag
  else if fits tag n words then
    of_obj (Ctor_shapes.make n (words+1) tag (fun i -> to_obj (f i)))
  else begin
    let v = create tag n words in
    for i = 0 to n - 1 do set_field v i (f i) done;
    v
  end
let map_ctor tag fields ~words f =
  init_ctor tag (Array.length fields) ~words (fun i -> f (Array.unsafe_get fields i))

let ctor tag fields words = map_ctor tag fields ~words Fun.id

let[@inline] tag (v : t) = if is_int v then (obj v : int) else ctor_index v
(* The scalar word i of a constructor, counted after its object fields. *)
let[@inline] word v i = let v = storage v in get_word v (objects v + i)
let[@inline] set_word_at v i w = let v = storage v in set_word v (objects v + i) w
(* The number of scalar words of a constructor. *)
let[@inline] words v = let v = storage v in size v - objects v - 1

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

let[@inline] is_host (v : t) = block_tag v = 0

let kind (v : t) =
  if is_int v then Scalar
  else match block_tag v with
    | t when t = Obj.string_tag -> String
    | t when t = Obj.custom_tag -> Nat
    | 0 -> Host
    | t when t <= max_ctor + 1 -> Ctor
    | t -> Compact.fail "not a Lean value (block tag %d)" t
