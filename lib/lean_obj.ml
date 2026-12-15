(* Lean values as OxCaml values: the one representation that compiled
   code (tools/ir_aot) and the interpreter share.

   - A scalar, a constructor without fields and a natural number below
     2^62 are immediates; a larger natural is Zarith's custom block, so a
     Nat is a Z.t either way.
   - A String is an OxCaml string.
   - A constructor is a block whose tag is Lean's constructor index (at
     most [max_ctor]), its object fields first, then its scalar area as
     raw 64-bit words the collector skips: an OxCaml mixed block, as an
     inline record of compiled code is. A boxed machine word or float is
     the constructor 0 with one word, as Lean boxes them.
   - Everything else (arrays, references, closures, thunks, tasks, byte
     arrays, handles) is a [host] value: an extensible variant, which
     OxCaml lays out as a block of tag 0 whose first field is the
     constructor's slot, an object block no Lean value is. *)

type t = Obj.t

let max_ctor = 243

external alloc_ctor : int -> int -> int -> t = "leanox_alloc_ctor"
external get_word : t -> (int [@untagged]) -> (int64 [@unboxed])
  = "leanox_get_word_byte" "leanox_get_word" [@@noalloc]
external set_word : t -> (int [@untagged]) -> (int64 [@unboxed]) -> unit
  = "leanox_set_word_byte" "leanox_set_word" [@@noalloc]
external objects : t -> (int [@untagged]) = "leanox_objects_byte" "leanox_objects" [@@noalloc]

let box0 : t = Obj.repr 0
let[@inline] of_int (n : int) : t = Obj.repr n
let[@inline] is_scalar (v : t) = Obj.is_int v

(* A constructor of tag [tag] with the given object fields and [words]
   zeroed scalar words. *)
let ctor tag (fields : t array) words : t =
  let n = Array.length fields in
  if n = 0 && words = 0 then of_int tag
  else begin
    if tag > max_ctor then Compact.fail "constructor index %d is out of range" tag;
    let v = alloc_ctor tag n words in
    Array.iteri (fun i f -> Obj.set_field v i f) fields;
    v
  end

let[@inline] tag (v : t) = if Obj.is_int v then (Obj.obj v : int) else Obj.tag v
let[@inline] field (v : t) i = Obj.field v i
(* The scalar word i of a constructor, counted after its object fields. *)
let word v i = get_word v (objects v + i)
let set_word_at v i w = set_word v (objects v + i) w

let box_word (w : int64) = let v = alloc_ctor 0 0 1 in set_word v 0 w; v
let unbox_word v = get_word v 0

type host = ..


(* What a value is, for code that does not know its type: saving a
   region, showing a value. *)
type kind = Scalar | Nat | String | Ctor | Host

let is_host (v : t) =
  Obj.tag v = 0 && Obj.size v >= 1 && objects v >= 1 &&
  (let s = Obj.field v 0 in Obj.is_block s && Obj.tag s = Obj.object_tag)

let kind (v : t) =
  if Obj.is_int v then Scalar
  else match Obj.tag v with
    | t when t = Obj.string_tag -> String
    | t when t = Obj.custom_tag -> Nat
    | t when t <= max_ctor -> if is_host v then Host else Ctor
    | t -> Compact.fail "not a Lean value (block tag %d)" t
