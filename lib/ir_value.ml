(* Runtime values for executable Lean IR. OxCaml's collector owns all
   storage, so the reference count statements of the IR are ignored and
   every value is treated as shared: updates copy. Small naturals,
   nullary constructor tags and erased arguments are immediate.
   Wide scalar boxes preserve Lean's constructor layout. *)

(* Runtime objects owned by the host, such as file handles. Each module
   that needs one adds its own case. *)
type foreign = ..

(* A value is a Lean_obj: a number (an immediate, or Zarith's block for a
   big one), a string, a constructor (a mixed block tagged with Lean's
   constructor index, with its identity word), or one of the host values
   below. *)
type value = Lean_obj.t
(* A loaded part, and the parts its pointers may also reach. *)
and region = { part : Compact.part; deps : region list; identity_base : int }
(* Heap values that Lean may compare by address carry an identity, zero
   until ptrAddrUnsafe first asks for it. *)
and closure = { fn : target; arity : int; args : value iarray; mutable id : int [@atomic] }
(* A compiled function, or a function supplied by the host. *)
and target = Named of Ir_symbol.t | Host of (value list -> value)
(* Arrays are persistent; see Varray. *)
and varray = value Varray.t
and reference = { mutable contents : value; mutable id : int [@atomic] }

(* A thunk may escape to several Lean tasks. Only its first evaluation
   needs exclusion. Publishing the result drops the lock and closure. *)
type thunk = Ready of value | Pending of Mutex.t * value Lazy.t

(* The values that are not numbers, strings or constructors. A float is
   one too: an OxCaml boxed float would make every array of values that
   starts with one a flat float array. *)
type Lean_obj.host +=
  | Float of float
  | BigInt of Z.t
  | Array of varray
  | Bytes of Byte_vector.t
  (* A string being built by appends (Ir_value.append_string). *)
  | Text of Byte_vector.t
  | Closure of closure
  | Cell of reference
  | Thunk of thunk Atomic.t
  | Foreign of foreign
  (* An object of a compacted region (an .olean part), read where it
     lies: one block, the region and the object's offset in it. The
     evaluator reads its tag, fields and scalars from the bytes; runtime
     functions see it through [view]. *)
  | Packed of { region : region; at : int }
  (* Objects of a frozen image (FROZEN-IMAGES.md, lib/image_stubs.c),
     outside the collected heap: an array, its payload [identity;
     elements]; a big natural, its sign byte and magnitude. Read like a
     compacted array or number: decoded by [view] and [leaf]. *)
  | Image_array of Obj.t
  | Image_nat of string
  (* Never a value: what [host] answers for one that is not a host value. *)
  | Not_host

(* What a runtime function may ask of the evaluator: apply a closure,
   call a compiled function by name, or find the context of the domain it
   runs on, for work that moves to another domain. *)
type context = {
  apply : value -> value list -> value;
  call : string -> value list -> value;
  local : unit -> context;
  (* Run a module's initializers if the program has the module, as a
     program does for a module linked into it (runModInitCore). *)
  initialize : [ `Plugin of string | `Symbol of string list ] -> bool;
  (* The program's declaration of a name; the module the program was
     compiled with it from, if any; adding one that the running program compiled
     (evalConst). A name, once declared, keeps its declaration. *)
  decl : string -> Ir.decl option;
  compiled_in : string -> string option;
  define : Ir.decl -> unit;
  (* Only an imported initializer can supply a value for an [init] constant. *)
  initialized : string -> value option;
  set_initialized : string -> value -> unit;
}

let fail = Compact.fail


module L = Lean_obj

(* Both [host] and [leaf] rule out immediates before [host_block]
   inspects a header. Keep the one cast to [L.host] beside its check. *)
let[@inline] host_block (v : value) : L.host =
  if L.is_host v then (L.obj v : L.host) else Not_host
let[@inline] host v = if L.is_int v then Not_host else host_block v
let[@inline] of_host (h : L.host) : value = L.repr h
(* A constructor built here: a block of a constructor's tag that is not a
   host value. *)
let[@inline] is_obj (v : value) =
  L.is_ctor_block v

let kind v = match L.kind v with
  | Scalar | Nat -> "scalar" | String -> "string" | Ctor -> "constructor"
  | Host -> match host v with
    | BigInt _ -> "integer" | Float _ -> "float" | Array _ -> "array" | Bytes _ -> "byte array"
    | Text _ -> "string"
    | Closure _ -> "closure" | Cell _ -> "reference" | Thunk _ -> "thunk"
    | Foreign _ -> "host object" | Packed _ | Image_array _ | Image_nat _ -> "compacted object"
    | _ -> "host value"

(* Numbers: Nat, machine words, characters and constructors without
   fields share one representation, Zarith's: an immediate, or a block
   for a big one. *)
let unit : value = L.repr 0
let[@inline] of_z (n : Z.t) : value = L.repr n
let[@inline] of_int (n : int) : value = L.repr n
let of_bool b = if b then of_int 1 else unit
let[@inline] is_num v = L.is_int v || L.block_tag v = Obj.custom_tag
let[@inline] to_z v : Z.t =
  if is_num v then L.obj v else fail "expected a Nat or machine word, found %s" (kind v)
let[@inline] to_int v = if L.is_int v then (L.obj v : int) else Z.to_int (to_z v)

(* Lean boxes a small Int as its unsigned 32-bit pattern. A scalar
   0xffffffff therefore means -1 at type Int and 4294967295 at type Nat.
   Positive Int 4294967295 must remain a heap number, even though it
   fits in a host int. Above the Nat scalar range both types use GMP. *)
let bignum n =
  if Z.sign n < 0 || Z.fits_int64 n then of_host (BigInt n) else of_z n

module Integer = struct
  let[@inline] of_z n =
    let v = of_z n in
    if L.is_int v then
      let i : int = L.obj v in
      if i >= -0x8000_0000 && i <= 0x7fff_ffff then of_int (i land 0xffff_ffff)
      else bignum n
    else bignum n
  let accepts v = is_num v || match host v with BigInt _ -> true | _ -> false
  let[@inline] to_z v =
    if L.is_int v then Z.of_int (Int32.to_int (Int32.of_int (L.obj v)))
    else match host v with BigInt n -> n | _ -> to_z v
end

let is_scalar v = L.is_int v || (is_num v && Z.fits_int64 (to_z v))

external unbox64 : int64 -> int64_u = "%unbox_int64"
external box64 : int64_u -> int64 = "%box_int64"

(* A machine word shares the representation of its unsigned bit pattern
   as a Nat. Only patterns above [max_int] cross the Zarith boundary,
   out of line, so the common case never boxes the word. *)
(* One C call: Zarith's of_int64_unsigned makes two (of_int64, then a
   logand with the 64-bit mask), each allocating a number. *)
let[@inline never] big_uint64 (n : int64_u) =
  let n = box64 n in
  if Int64.compare n 0L >= 0 then of_z (Z.of_int64 n)
  else begin
    let b = Bytes.create 8 in
    Bytes.set_int64_le b 0 n;
    of_z (Z.of_bits (Bytes.unsafe_to_string b))
  end
let[@inline] of_uint64 n =
  if Int64.unsigned_compare n (Int64.of_int max_int) <= 0 then of_int (Int64.to_int n)
  else big_uint64 (unbox64 n)

let[@inline] to_uint64 v =
  if L.is_int v && (L.obj v : int) >= 0 then Int64.of_int (L.obj v)
  else Z.to_int64_unsigned (to_z v)

let to_bool v = Z.sign (to_z v) <> 0
let small what v =
  if L.is_int v then (L.obj v : int)
  else fail "%s: expected a small number, found a %s" what (kind v)

(* Reading compacted regions. A pointer word is a boxed scalar (odd) or
   the address of an object in the region or one of its dependencies. *)
module Region = struct
  let max_ctor = L.max_ctor

  (* The file base is derived from a key and can repeat. Reserve a
     disjoint range per mapping, even across reloads, so caches and
     compactors can keep identities without keeping mappings alive. *)
  let next_base = Atomic.make 8

  let rec create (part : Compact.part) deps =
    let identity_base = Atomic.get next_base in
    if part.limit > max_int - identity_base - 7 then
      fail "compacted region identity space exhausted";
    let next = (identity_base + part.limit + 7) land (-8) in
    if Atomic.compare_and_set next_base identity_base next then
      {part;deps;identity_base}
    else create part deps

  (* The object at address [ptr]. Most pointers stay in their own
     region; search the dependencies, depth first, only for the others. *)
  let locate r ptr =
    let rec find r rest =
      let i = ptr - r.part.base in
      if i >= r.part.first && i < r.part.limit then begin
        if i land 7 <> 0 then fail "unaligned pointer 0x%x" ptr;
        of_host (Packed {region=r;at=i})
      end else match r.deps @ rest with
        | d :: rest -> find d rest
        | [] -> fail "pointer 0x%x outside its compacted regions" ptr in
    find r []

  (* A pointer word: a boxed scalar (odd) or an object's address.
     Inline, so the word read from the region needs no box. *)
  let[@inline] pointer r bits =
    if Int64.logand bits 1L = 1L then of_uint64 (Int64.shift_right_logical bits 1)
    else locate r (Int64.to_int bits)
  let[@inline] child r at = pointer r (Compact.i64 r.part.data at)

  (* The object at offset [at] of region [r]. *)
  let tag r at = Compact.u8 r.part.data (at+7)
  let logical r at = r.part.base + at
  let address r at = r.identity_base + at

  (* Read and validate the whole layout once, even when a caller needs
     both the object fields and the scalar suffix. *)
  type layout = #{ objects : int; start : int; length : int }

  let layout r at =
    let d = r.part.data in
    let objects = Compact.u8 d (at+6) and size = Compact.u16 d (at+4) in
    let prefix = 8 + 8 * objects in
    if tag r at > max_ctor || size < prefix || size > r.part.limit - at then
      fail "invalid compacted constructor at 0x%x" (logical r at);
    #{ objects; start = at + prefix; length = size - prefix }

  let object_at r at i = child r (at+8+8*i)

  let field r at i =
    let n = (layout r at).#objects in
    if i < 0 || i >= n then fail "field %d of a compacted constructor with %d" i n;
    object_at r at i

  let fields r at l = Array.init l.#objects (object_at r at)
  let scalars r l =
    Bytes.unsafe_of_string (Compact.sub r.part.data l.#start l.#length)

  (* Length and capacity of an array, scalar array or string, checked. *)
  let sized r at width header =
    let d = r.part.data in
    let len = Compact.word d (at+8) and cap = Compact.word d (at+16) in
    if len > cap || cap > (r.part.limit - at - header) / width then
      fail "invalid compacted array at 0x%x" (logical r at);
    len

  (* Reading in place, for comparisons that walk whole graphs
     (Ir_expr_compare): an object is its region and offset, and no view
     is made. *)
  exception Not_in_place

  (* The region holding address [ptr]: this one or a dependency, as
     [locate] searches them, without making a view. *)
  let home r ptr =
    let inside r = let i = ptr - r.part.base in i >= r.part.first && i < r.part.limit in
    let rec search = function
      | [] -> Null
      | d :: ds -> if inside d then This d else match search d.deps with
          | This _ as found -> found
          | Null -> search ds in
    if inside r then r else match search r.deps with
      | This d -> d
      | Null -> fail "pointer 0x%x outside its compacted regions" ptr

  let[@inline] word_at r at i = Compact.i64 r.part.data (at+8+8*i)
  (* The object a field points to; Not_in_place for a scalar. *)
  let[@inline] child_region r at i =
    let w = word_at r at i in
    if Int64.logand w 1L = 1L then raise Not_in_place else home r (Int64.to_int w)
  let[@inline] child_at r at i =
    let w = Int64.to_int (word_at r at i) in
    let h = home r w in
    let o = w - h.part.base in
    if o land 7 <> 0 then fail "unaligned pointer 0x%x" w;
    o
  let[@inline] scalar_start r at = at + 8 + 8 * Compact.u8 r.part.data (at+6)
  let[@inline] data_word r at = Compact.i64 r.part.data (scalar_start r at)
  let[@inline] scalar_byte r at k = Compact.u8 r.part.data (scalar_start r at + k)

  (* Structural equality of two object graphs: constructors with equal
     tags, fields and scalar bytes, strings with equal bytes. Other kinds
     raise Not_in_place. *)
  let rec graph_equal r1 a1 r2 a2 =
    address r1 a1 = address r2 a2 ||
    let t = tag r1 a1 in
    t = tag r2 a2 &&
    if t <= max_ctor then begin
      let l1 = layout r1 a1 and l2 = layout r2 a2 in
      l1.#objects = l2.#objects && l1.#length = l2.#length &&
      bytes_equal r1.part.data l1.#start r2.part.data l2.#start l1.#length &&
      fields_equal r1 a1 r2 a2 0 l1.#objects
    end else if t = 249 then begin
      let n = sized r1 a1 1 32 in
      n = sized r2 a2 1 32 && bytes_equal r1.part.data (a1+32) r2.part.data (a2+32) n
    end else raise Not_in_place
  and fields_equal r1 a1 r2 a2 i n =
    i >= n || (field_equal r1 a1 i r2 a2 i && fields_equal r1 a1 r2 a2 (i+1) n)
  (* Field i of one object and field j of another. *)
  and field_equal r1 a1 i r2 a2 j =
    let w1 = word_at r1 a1 i and w2 = word_at r2 a2 j in
    let s1 = Int64.logand w1 1L = 1L and s2 = Int64.logand w2 1L = 1L in
    if s1 || s2 then s1 && s2 && Int64.equal w1 w2
    else graph_equal (child_region r1 a1 i) (child_at r1 a1 i) (child_region r2 a2 j) (child_at r2 a2 j)
  and bytes_equal d1 o1 d2 o2 n =
    let rec go k = k >= n || (Compact.u8 d1 (o1+k) = Compact.u8 d2 (o2+k) && go (k+1)) in
    go 0

  let view r at = of_host (Packed {region=r;at})
end

(* A compacted value's region, else Null; and its offset. *)
let in_place v = match host v with Packed {region;_} -> This region | _ -> Null
let in_place_at v = match host v with Packed {at;_} -> at | _ -> -1

module Varray = Varray

(* Every other module builds, reads and takes apart values through the
   functions below, so the representation can change here alone. A
   function that expects one kind of value fails, naming the kind it
   found, when given another. *)

let[@inline] of_float f = of_host (Float f)
let[@inline] to_float v = match host v with
  | Float f -> f
  | _ -> fail "expected a float, found a %s" (kind v)

(* Strings are native OCaml strings. Lean appends in place to a string
   nobody else holds, and its programs build long strings a character at
   a time (String.fromUTF8Lossy reads every source file so). Copying on
   each append would make that quadratic, so a string built by appends
   is a Text: a byte-array prefix (Byte_vector) that appends extend in
   place while they may, read through one immutable snapshot. Short
   strings, where a copy costs less than a buffer, stay native. *)
let[@inline] of_string (s : string) : value = L.repr s
let[@inline] is_native_string v = L.is_block v && L.block_tag v = Obj.string_tag
let is_string v =
  is_native_string v || match host v with Text _ -> true | _ -> false
let to_string v : string =
  if is_native_string v then L.obj v
  else match host v with
    | Text t -> Byte_vector.to_string t
    | _ -> fail "expected a string, found a %s" (kind v)
let text_from = 1024
let append_string v s =
  match host v with
  | Text t -> of_host (Text (Byte_vector.append t s))
  | _ ->
      let a = to_string v in
      if String.length a + String.length s < text_from then of_string (a ^ s)
      else of_host (Text (Byte_vector.append (Byte_vector.of_string a) s))
let of_byte_vector b = of_host (Bytes b)
let of_bytes s = of_byte_vector (Byte_vector.of_string s)
let[@inline] to_byte_vector v = match host v with
  | Bytes s -> s
  | _ -> fail "expected a byte array, found a %s" (kind v)

let to_bytes v = Byte_vector.to_string (to_byte_vector v)

(* Arrays, persistent (Varray). *)
let[@inline] of_varray a = of_host (Array a)
let[@inline] is_array v = match host v with Array _ -> true | _ -> false
let[@inline] to_varray v = match host v with
  | Array a -> a
  | _ -> fail "expected an array, found a %s" (kind v)
let of_array a = of_varray (Varray.of_array a)
let to_array v = Varray.to_array (to_varray v)

(* Closures: a function, its arity and the arguments it has so far. *)
let closure_of_iarray fn arity args = of_host (Closure {fn;arity;args;id=0})
let closure fn arity args = closure_of_iarray fn arity (Iarray.of_list args)
let[@inline] closure_parts v = match host v with
  | Closure c -> c.fn,c.arity,c.args
  | _ -> fail "expected a closure, found a %s" (kind v)

let to_closure v =
  let fn,arity,args = closure_parts v in
  fn,arity,Iarray.to_list args

(* References (ST.Ref), thunks, and host objects. *)
let of_ref v = of_host (Cell {contents=v;id=0})
let[@inline] the_ref v = match host v with
  | Cell r -> r
  | _ -> fail "expected a reference, found a %s" (kind v)
let ref_get v = (the_ref v).contents
let ref_set v x = (the_ref v).contents <- x
let[@inline] of_thunk t =
  let state = if Lazy.is_val t then Ready (Lazy.force t) else Pending (Mutex.create (),t) in
  of_host (Thunk (Atomic.make state))

let force_thunk cell = match Atomic.get cell with
  | Ready v -> v
  | Pending (lock,t) ->
      Mutex.protect lock (fun () ->
        match Atomic.get cell with
        | Ready v -> v
        | Pending _ ->
            (* Which task first forces a thunk depends on scheduling. *)
            let beats = Ir_heartbeat.here () in
            let saved = !beats in
            let v = Lazy.force t in
            beats := saved;
            Atomic.set cell (Ready v);
            v)

let force v = match host v with
  | Thunk t -> force_thunk t
  | _ -> fail "expected a thunk, found a %s" (kind v)
let[@inline] of_foreign f = of_host (Foreign f)
let[@inline] to_foreign v = match host v with
  | Foreign f -> f
  | _ -> fail "expected a host object, found a %s" (kind v)

(* Constructors with object fields, then scalars: usize fields, then
   packed scalars in declaration order of offsets, in whole words. One
   with neither is its tag, as Lean boxes it. *)
let map_ctor = L.map_ctor
external to_obj : value -> Obj.t = "%identity"
external of_obj : Obj.t -> value = "%identity"
let with_scalars tag fields scalars =
  let len = Bytes.length scalars in
  let v = L.ctor tag fields ((len+7)/8) in
  for i = 0 to len/8 - 1 do L.set_word_at v i (Bytes.get_int64_le scalars (8*i)) done;
  for i = len land (-8) to len - 1 do L.set_scalar v i 1 (Int64.of_int (Bytes.get_uint8 scalars i)) done;
  v
let obj tag fields = with_scalars tag fields Bytes.empty

(* The identity an object already has, or 0: a compacted object's
   address, which each of its views claims (unpack), or the address a
   constructor has claimed. *)
let known_address v = match L.kind v with
  | Ctor -> L.id v
  | Host -> (match host v with
      | Packed {region;at} -> Region.address region at
      | Image_array p -> (Obj.obj (Obj.field p 0) : int)
      | _ -> 0)
  | _ -> 0

(* The same object: physically, or one compacted object read twice or
   through its views. Lean sees one pointer in each case, and caches and
   budgets that short-cut on pointer equality must agree with Lean's. *)
let same a b = a == b || (let x = known_address a in x <> 0 && x = known_address b)

(* A compacted object as the value runtime functions expect, one level
   deep: its fields stay compacted. It keeps the object's address as its
   identity, so every view of one object is the same object to Lean. *)
let unpack r at t =
  let d = r.part.data in
  match t with
  | t when t <= Region.max_ctor ->
      (* One allocation: fields read from the region, then its scalar
         bytes copied word by word. *)
      let l = Region.layout r at in
      let len = l.#length and start = l.#start in
      let o = L.init_ctor t l.#objects ~words:((len+7)/8) (Region.object_at r at) in
      for i = 0 to len/8 - 1 do L.set_word_at o i (Compact.i64 d (start + 8*i)) done;
      for i = len land (-8) to len - 1 do L.set_scalar o i 1 (Int64.of_int (Compact.u8 d (start + i))) done;
      if is_obj o then ignore (L.claim o (Region.address r at));
      o
  | 246 ->
      let n = Region.sized r at 8 24 in
      of_varray (Varray.frozen ~id:(Region.address r at) n (fun i -> Region.child r (at+24+8*i)))
  | 248 ->
      let n = Region.sized r at (Compact.u8 d (at+6)) 24 in
      (match Compact.u8 d (at+6) with
       | 1 -> of_bytes (Compact.sub d (at+24) n)
       | 8 -> of_array (Array.init n (fun i ->
           of_float (Int64.float_of_bits (Compact.i64 d (at+24+8*i)))))
       | w -> fail "compacted scalar array of width %d" w)
  | 249 ->
      let n = Region.sized r at 1 32 in
      if n = 0 || Compact.u8 d (at+31+n) <> 0 then fail "invalid compacted string at 0x%x" (Region.logical r at);
      of_string (Compact.sub d (at+32) (n-1))
  | 250 -> bignum (Compact.bignum [r.part] (Region.logical r at))
  | 251 -> of_thunk (Lazy.from_val (Region.child r (at+8)))
  (* A view would copy a reference and lose its updates. *)
  | t -> fail "unsupported compacted object kind %d at 0x%x" t (Region.logical r at)

let image_view = function
  | Image_array p ->
      let n = Obj.size p - 1 in
      of_varray (Varray.frozen ~id:(Obj.obj (Obj.field p 0)) n (fun i -> Obj.obj (Obj.field p (i+1))))
  | Image_nat s ->
      let m = Z.of_bits (String.sub s 1 (String.length s - 1)) in
      bignum (if s.[0] = '\001' then Z.neg m else m)
  | _ -> assert false

(* Values whose first field is each image host kind's constructor slot,
   for the translator to copy (image_stubs.c). *)
let image_array_proto = Obj.repr (Image_array (Obj.repr 0))
let image_nat_proto = Obj.repr (Image_nat "")

let view v = match host v with
  | Packed {region;at} -> unpack region at (Region.tag region at)
  | Image_array _ | Image_nat _ as h -> image_view h
  | _ -> v

(* Constructors read alike whether built here or compacted. A scalar is
   a constructor without fields, its tag its value. *)
let is_ctor v = is_obj v || match host v with
  | Packed {region;at} -> Region.tag region at <= Region.max_ctor
  | _ -> false
(* Compiled code tests tags and reads fields inline; only compacted
   views and errors go out of line. *)
let[@inline never] packed_tag v = match host v with
  | Packed {region;at} -> Region.tag region at
  | _ -> fail "expected a constructor, found a %s" (kind v)
(* One header read: a constructor's index is its block tag minus one. *)
let[@inline] tag v =
  if L.is_int v then (L.obj v : int)
  else
    let t = L.block_tag v in
    if t <> 0 && t <= L.max_ctor + 1 then t - 1 else packed_tag v
let nfields v =
  if is_obj v then L.objects v
  else match host v with
    | Packed {region;at} -> (Region.layout region at).#objects
    | _ -> 0
let[@inline never] field_out_of_range v i =
  fail "field %d of a constructor with %d" i (L.objects v)
let[@inline] obj_field v i =
  if i < 0 || i >= L.objects v then field_out_of_range v i else L.field v i
(* A field as it is stored: a compacted object stays compacted. *)
let[@inline never] packed_field v i = match host v with
  | Packed {region;at} -> Region.field region at i
  | _ -> fail "expected a constructor, found a %s" (kind v)
let[@inline never] field_slow v i = if is_obj v then obj_field v i else packed_field v i
(* One header read for both tests: a constructor's tag, and the object
   count in the reserved bits of a mixed block, which every constructor
   made here is (it carries at least its identity word). Wide blocks
   (no reserved count), compacted views and errors take [field_slow]. *)
let[@inline] field v i =
  if L.is_int v then field_slow v i else
  let h = L.header (L.to_obj v) in
  let t = Nativeint.to_int h land 0xff
  and r = Nativeint.to_int (Nativeint.shift_right_logical h 56) in
  if t <> 0 && t <= L.max_ctor + 1 && i >= 0 && i < r - 1 then L.field v i
  else field_slow v i
(* A field ready to read: one that is a compacted leaf (a string, a big
   number, an array) comes decoded; a constructor stays where it lies. *)
let[@inline never] block_leaf v = match host_block v with
  | Packed {region;at} ->
      let t = Region.tag region at in
      if t <= Region.max_ctor then v else unpack region at t
  | Image_array _ | Image_nat _ as h -> image_view h
  | _ -> v
(* Only a host block (tag 0) can be a compacted or image leaf; a
   constructor, string or number is returned after one header read. *)
let[@inline] leaf v = if L.is_int v || L.block_tag v <> 0 then v else block_leaf v
let field_of v i = leaf (field v i)
let fields v =
  if is_obj v then Array.init (L.objects v) (L.field v)
  else match host v with
    | Packed {region;at} -> Region.fields region at (Region.layout region at)
    | _ -> fail "expected a constructor, found a %s" (kind v)

(* Updates, which only code that owns a constructor it built makes. *)
let the_obj v = if is_obj v then v else fail "expected a constructor, found a %s" (kind v)
let set_field v i x = ignore (obj_field (the_obj v) i); L.set_field v i x
(* Lean changes a tag only on an object nobody shares, and this runtime
   reports every object shared (isShared), so no program reaches it. *)
let set_tag v t =
  ignore (the_obj v);
  fail "setTag %d on a constructor: every object is shared in this runtime" t

(* The scalar area of a constructor: bytes, start and length. *)
let scalars_of v =
  if is_obj v then begin
    let b = Bytes.create (8 * L.words v) in
    for i = 0 to L.words v - 1 do Bytes.set_int64_le b (8*i) (L.word v i) done;
    b,0,Bytes.length b
  end else match host v with
    | Packed {region;at} -> let l = Region.layout region at in Region.scalars region l,0,l.#length
    | _ -> fail "expected a constructor, found a %s" (kind v)

(* IR offsets include the object fields. Runtime accessors count from
   the scalar area. Check before subtracting, even for extreme offsets. *)
type origin = Payload | Scalars

let[@inline] scalar_offset origin off width objects length =
  let base = match origin with Payload -> 8 * objects | Scalars -> 0 in
  if off < base || off - base > length - width then fail "scalar field out of range";
  off - base

(* A compacted constructor's scalar, or a failure. Out of line, so it
   returns its bits unboxed. *)
let[@inline never] packed_bits origin v off width : int64_u = match host v with
  | Packed {region;at} ->
      let l = Region.layout region at and d = region.part.data in
      let i = l.#start + scalar_offset origin off width l.#objects l.#length in
      unbox64 (match width with
       | 1 -> Int64.of_int (Compact.u8 d i)
       | 2 -> Int64.of_int (Compact.u16 d i)
       | 4 -> Int64.logand (Int64.of_int32 (Compact.i32 d i)) 0xffffffffL
       | _ -> Compact.i64 d i)
  | _ -> unbox64 (fail "expected a constructor, found a %s" (kind v))

(* Inline, so a heap constructor's scalar is one checked load and its
   bits need no box: both branches join unboxed. *)
let[@inline] bits_of origin v off width =
  box64 (if L.is_int v then packed_bits origin v off width else
    let h = L.header (L.to_obj v) in
    let t = Nativeint.to_int h land 0xff
    and r = Nativeint.to_int (Nativeint.shift_right_logical h 56) in
    if t <> 0 && t <= L.max_ctor + 1 && r <> 0 then begin
      (* A mixed block (every constructor but a wide one): r - 1 object
         fields, then size - r scalar words, read in place. *)
      let objects = r - 1 in
      let i = scalar_offset origin off width objects (8 * (L.size v - r)) in
      unbox64 (L.get_bytes v (8 * objects + i) width)
    end else if is_obj v then begin
      let i = scalar_offset origin off width (L.objects v) (8 * L.words v) in
      unbox64 (L.get_scalar v i width)
    end else packed_bits origin v off width)

(* Out of line, with unboxed results: inlining these copied bits_of
   into thousands of call sites and cost more cycles than it saved. *)
let[@inline never] u64_of v off : int64_u = unbox64 (bits_of Scalars v off 8)
let[@inline never] u8_of v off = Int64.to_int (bits_of Scalars v off 1)

let[@inline] bytes_of (t:Ir.ty) = match t with
  | UInt8 -> 1 | UInt16 -> 2 | UInt32 | Float32 -> 4 | UInt64 | USize | Ir.Float -> 8
  | _ -> fail "unsupported scalar field type"

(* A scalar value of type T from its bits. *)
let[@inline] of_bits (t:Ir.ty) w = match t with
  | UInt8 | UInt16 | UInt32 -> of_int (Int64.to_int w)
  | UInt64 | USize -> of_uint64 w
  | Ir.Float -> of_float (Int64.float_of_bits w)
  | Float32 -> of_float (Int32.float_of_bits (Int64.to_int32 w))
  | _ -> fail "unsupported scalar field type"

(* A scalar of type T, as a value, at byte OFF of a constructor counting
   its object fields, as the IR's sproj and sset count. *)
let[@inline never] scalar v off t = of_bits t (bits_of Payload v off (bytes_of t))
(* A UInt64 or USize field as its bits, for compiled code that keeps
   words unboxed. *)
let[@inline never] word v off : int64_u = unbox64 (bits_of Payload v off 8)

(* As bits_of: a mixed block's scalars are written in place after one
   header read; a wide constructor writes its storage. *)
let[@inline] write_bits x off width bits =
  let r = if L.is_int x then 0 else
    let h = L.header (L.to_obj x) in
    let t = Nativeint.to_int h land 0xff in
    if t <> 0 && t <= L.max_ctor + 1 then Nativeint.to_int (Nativeint.shift_right_logical h 56) else 0 in
  if r <> 0 then begin
    let objects = r - 1 in
    let i = scalar_offset Payload off width objects (8 * (L.size x - r)) in
    L.set_bytes x (8 * objects + i) width bits
  end else begin
    let o = the_obj x in
    let off = scalar_offset Payload off width (L.objects o) (8 * L.words o) in
    L.set_scalar o off width bits
  end
let[@inline never] set_word x off bits = write_bits x off 8 bits

(* A UInt8 field (a Bool, a small enumeration: the commonest scalars),
   read and written without set_scalar's and scalar's type dispatch. *)
let[@inline never] scalar_u8 v off = of_int (Int64.to_int (bits_of Payload v off 1))

let[@inline never] set_scalar x off (t:Ir.ty) v =
  let bits = match t with
    | UInt8 | UInt16 | UInt32 | UInt64 | USize when is_num v -> to_uint64 v
    | Ir.Float -> (match host v with
        | Float f -> Int64.bits_of_float f
        | _ -> fail "unsupported scalar field write")
    | Float32 -> (match host v with
        | Float f -> Int64.of_int32 (Int32.bits_of_float f)
        | _ -> fail "unsupported scalar field write")
    | _ -> fail "unsupported scalar field write" in
  write_bits x off (bytes_of t) bits
let[@inline never] set_u8 x off v =
  if L.is_int v then write_bits x off 1 (Int64.of_int (L.obj v : int)) else set_scalar x off Ir.UInt8 v

(* Lean stores wide boxed scalars in a tag-zero constructor. The
   distinction survives polymorphic code and CompactedRegion.save,
   even when the number would fit in a tagged immediate. *)
let needs_box : Ir.ty -> bool = function
  | UInt64 | USize | Float | Float32 -> true
  | _ -> false

let box_uint64 bits =
  let result = L.ctor 0 [||] 1 in
  L.set_word_at result 0 bits;
  result

let box t v =
  if not (needs_box t) then v else
  let result = L.ctor 0 [||] 1 in
  set_scalar result 0 t v;
  result

let unbox t v = if needs_box t then scalar v 0 t else v

(* Lists and options, as Lean lays them out. *)
let list_of what v =
  let rec loop acc v =
    if is_num v then List.rev acc
    else if is_obj v && L.ctor_index v = 1 && L.objects v = 2 then loop (L.field v 0::acc) (L.field v 1)
    else match host v with
      | Packed _ | Image_array _ | Image_nat _ -> loop acc (view v)
      | _ -> fail "%s: expected a list, found a %s" what (kind v) in
  loop [] v
let to_list xs = List.fold_right (fun x rest -> obj 1 [|x;rest|]) xs unit
let of_option = function Some v -> obj 1 [|v|] | None -> unit
let to_option v = if is_num v then None else Some (field_of v 0)

(* What a value is, for the few places that take any value: showing it,
   saving it in a region. A compacted constructor stays compacted (read
   it with [tag], [field] and [scalars_of]); other compacted values come
   decoded. *)
type view =
  | Number of Z.t
  | Bignum of Z.t
  | Floating of float
  | String of string
  | Elements of varray
  | Byte_array of string
  | Constructor
  | Function of target
  | Reference
  | Suspension
  | Opaque of foreign

let rec classify v = match L.kind v with
  | Scalar | Nat -> if is_scalar v then Number (L.obj v) else Bignum (L.obj v)
  | String -> String (L.obj v)
  | Ctor -> Constructor
  | Host -> match host v with
    | Text t -> String (Byte_vector.to_string t)
    | BigInt n -> Bignum n
    | Float f -> Floating f
    | Array a -> Elements a
    | Bytes s -> Byte_array (Byte_vector.to_string s)
    | Closure c -> Function c.fn
    | Cell _ -> Reference
    | Thunk _ -> Suspension
    | Foreign f -> Opaque f
    | Packed _ -> if is_ctor v then Constructor else classify (view v)
    | Image_array _ | Image_nat _ -> classify (view v)
    | _ -> fail "not a Lean value: an unknown host value"

(* ptrAddrUnsafe. Lean compares addresses to decide that two values are
   the same object (ptrEq, PtrSet, its caches), so equal addresses must
   mean interchangeable values. A heap value gets a fresh identity the
   first time it is asked, kept by compare-and-set when domains race;
   its address is aligned as described below. A small
   scalar is its own boxed form, odd like Lean's. Strings, byte arrays,
   floats and big numbers cannot carry a field, so a weak table gives
   equal content one address while the copy it was first asked for
   lives; later a copy may get a new one. Equal addresses therefore
   always mean the same or interchangeable values, and a changed address
   costs a cache miss only. *)
let identities = Atomic.make 0
(* Fresh addresses are 4 mod 8 and compacted objects, aligned in their
   regions, 0 mod 8, so the two never meet. *)
let fresh_address () = 8 * Atomic.fetch_and_add identities 1 + 4

module Leaves = Ephemeron.K1.Make (struct
  type t = value
  let equal a b = match L.kind a,L.kind b with
    | (Scalar|Nat),(Scalar|Nat) -> Z.equal (L.obj a) (L.obj b)
    | String,String -> String.equal (L.obj a) (L.obj b)
    | Host,Host -> (match host a,host b with
        | BigInt x,BigInt y -> Z.equal x y
        | Bytes x,Bytes y -> String.equal (Byte_vector.to_string x) (Byte_vector.to_string y)
        | Float x,Float y -> Int64.equal (Int64.bits_of_float x) (Int64.bits_of_float y)
        | _ -> false)
    | _ -> false
  let hash v = match L.kind v with
    | Scalar | Nat -> Z.hash (L.obj v)
    | String -> Hashtbl.hash (L.obj v : string)
    | Ctor -> 0
    | Host -> match host v with
      | BigInt n -> Z.hash n
      | Bytes s -> Hashtbl.hash (Byte_vector.to_string s)
      | Float f -> Hashtbl.hash (Int64.bits_of_float f)
      | _ -> 0
end)
let leaves = Leaves.create 64
let leaves_lock = Mutex.create ()

let rec address v =
  let claim get set = match get () with
    | 0 -> let a = fresh_address () in if set a then a else get ()
    | a -> a in
  let leaf () =
    Mutex.protect leaves_lock (fun () ->
      match Leaves.find_opt leaves v with
      | Some a -> a
      | None -> let a = fresh_address () in Leaves.add leaves v a; a) in
  match L.kind v with
  | Scalar when Z.numbits (L.obj v) < 62 -> (L.obj v : int) * 2 + 1
  | Scalar | Nat | String -> leaf ()
  | Ctor -> (match L.id v with 0 -> L.claim v (fresh_address ()) | a -> a)
  | Host -> match host v with
    | Closure c -> claim (fun () -> c.id) (fun a -> Atomic.Loc.compare_and_set [%atomic.loc c.id] 0 a)
    | Array a -> claim (fun () -> a.id) (fun i -> Atomic.Loc.compare_and_set [%atomic.loc a.id] 0 i)
    | Cell r -> claim (fun () -> r.id) (fun a -> Atomic.Loc.compare_and_set [%atomic.loc r.id] 0 a)
    | BigInt _ | Bytes _ | Float _ -> leaf ()
    (* Its snapshot lives as long as it does. *)
    | Text t -> address (of_string (Byte_vector.to_string t))
    | Packed {region;at} -> Region.address region at
    | Image_array p -> Obj.obj (Obj.field p 0)
    | Image_nat _ -> address (view v)
    | _ -> fail "ptrAddrUnsafe of a %s" (kind v)

(* address a = address b, without giving either an identity: a heap
   constructor that has none would take a fresh address, equal to no
   other object's. (unpack claims a view's region address before the
   view is published, so a published constructor's identity is 0 only
   until address gives it a fresh one.) *)
let same_address a b =
  a == b ||
  let unclaimed v = is_obj v && L.id v = 0 in
  not (unclaimed a) && not (unclaimed b) && address a = address b

(* Tables keyed by identity, for traversals that remember the objects
   they have seen, alone or with a binder depth, an offset or a second
   object. Hashing and comparing the ints directly keeps the polymorphic
   hash and compare (C calls) and their tuple walks out of the loop. *)
let[@inline] mix a = let h = a * 0x2545F4914F6CDD1D in (h lxor (h lsr 29)) land max_int
module Addresses = Hashtbl.Make (struct
  type t = int
  let equal = Int.equal
  let hash = mix
end)
module Address_pairs = Hashtbl.Make (struct
  type t = int * int
  let equal ((a,b) : t) (c,d) = a = c && b = d
  let hash (a,b) = mix (a lxor mix b)
end)

(* Heap identities fit a host int. Lean's boxed scalar addresses can
   use all 64 bits of a USize. *)
let pointer_word v : int64_u =
  if is_scalar v then unbox64 (Int64.logor (Int64.shift_left (to_uint64 v) 1) 1L)
  else unbox64 (Int64.of_int (address v))
let pointer v = of_uint64 (box64 (pointer_word v))

(* ShareCommon's view of objects: one level of structure, whose fields
   must be the same objects. *)
let shallow_equal a b =
  let rec all n f = n = 0 || (f (n-1) && all (n-1) f) in
  if is_obj a && is_obj b then
    a == b || (L.block_tag a = L.block_tag b && L.objects a = L.objects b && L.words a = L.words b
               && all (L.words a) (fun i -> Int64.equal (L.word a i) (L.word b i))
               && all (L.objects a) (fun i -> address (L.field a i) = address (L.field b i)))
  else address a = address b
let shallow_hash a =
  if is_obj a then
    let b,_,_ = scalars_of a in
    Hashtbl.hash (L.block_tag a, Bytes.to_string b, Array.init (L.objects a) (fun i -> address (L.field a i)))
  else Hashtbl.hash (address a)

(* ShareCommon.shareCommon', as Lean's sharecommon_quick_fn: a fresh copy
   of every constructor and array, built bottom-up so that equal copies
   are one object (same tag and scalars, the same fields). Strings, byte
   arrays and big numbers are shared by content; closures, thunks,
   references, floats and other host values stay as they are. The copy
   is observable: Lean 4.37's budgeted cache lookups read sharing. *)
module Share_key = struct
  (* A canonical part: an immediate, a content, or a copy made here. *)
  type part = Imm of int | Text of string | Data of string | Num of string | Made of int
  type t = Ctor of int * string * part array | Arr of part array
  let equal (a : t) b = a = b
  let hash = function
    | Ctor (tag,scalars,parts) ->
        Array.fold_left (fun h p -> h * 31 + Hashtbl.hash p) (Hashtbl.hash (tag,scalars)) parts
    | Arr parts -> Array.fold_left (fun h p -> h * 31 + Hashtbl.hash p) 17 parts
end
module Shared = Hashtbl.Make (Share_key)

let share_common v =
  let made = Shared.create 64 and contents = Hashtbl.create 16 and seen = Addresses.create 64 in
  let by_content key v = match Hashtbl.find_opt contents key with
    | Some w -> w,key
    | None -> Hashtbl.add contents key v; v,key in
  let canonical key build =
    let w = match Shared.find_opt made key with
      | Some w -> w
      | None -> let w = build () in Shared.add made key w; w in
    w,Share_key.Made (address w) in
  (* Each input object is copied once, however often it is reached. *)
  let once v copy = let a = address v in
    match Addresses.find_opt seen a with
    | Some r -> r
    | None -> let r = copy () in Addresses.add seen a r; r in
  let rec visit v = match L.kind v with
    | _ when L.is_int v -> v,Share_key.Imm (L.obj v)
    | String -> by_content (Share_key.Text (L.obj v)) v
    | Scalar | Nat -> by_content (Share_key.Num (Z.to_string (to_z v))) v
    | Ctor -> once v (fun () -> ctor v)
    | Host -> match host v with
      | Packed _ when is_ctor v -> once v (fun () -> ctor v)
      | Image_array _ | Image_nat _ -> visit (view v)
      | Array a -> once v (fun () ->
          let parts = Array.map visit (Varray.to_array a) in
          canonical (Arr (Array.map snd parts)) (fun () -> of_array (Array.map fst parts)))
      | Bytes b -> by_content (Share_key.Data (Byte_vector.to_string b)) v
      | Text t -> by_content (Share_key.Text (Byte_vector.to_string t)) v
      | BigInt z -> by_content (Share_key.Num ("-" ^ Z.to_string z)) v
      | _ -> v,Share_key.Made (address v)
  and ctor v =
    let parts = Array.map visit (fields v) in
    let b,start,length = scalars_of v in
    (* Whole words, as a constructor built here stores them. *)
    let scalars = Bytes.make ((length + 7) / 8 * 8) '\000' in
    Bytes.blit b start scalars 0 length;
    canonical (Ctor (tag v,Bytes.to_string scalars,Array.map snd parts))
      (fun () -> with_scalars (tag v) (Array.map fst parts) scalars) in
  fst (visit v)

(* Exact fast paths for compiled code, for the hottest primitives on
   numbers that are immediates (a Nat, or a word up to [max_int]). Each
   falls back to the generic primitive [op], which it must equal. *)
module Fast = struct
  let[@inline] both a b = L.is_int a && L.is_int b
  let[@inline] n v : int = L.obj v
  (* A sum of two non-negative ints is exact unless it wraps negative. *)
  let[@inline] add op a b =
    if both a b then let s = n a + n b in if s >= 0 then of_int s else op a b else op a b
  let[@inline] nat_sub op a b =
    if both a b then of_int (if n a < n b then 0 else n a - n b) else op a b
  let[@inline] word_sub op a b =
    if both a b && n a >= n b then of_int (n a - n b) else op a b
  let[@inline] logand op a b = if both a b then of_int (n a land n b) else op a b
  let[@inline] logor op a b = if both a b then of_int (n a lor n b) else op a b
  let[@inline] logxor op a b = if both a b then of_int (n a lxor n b) else op a b
  let[@inline] shift_right64 op a b =
    if both a b then of_int (n a lsr (n b land 63)) else op a b
  let[@inline] eq op a b = if both a b then of_bool (n a = n b) else op a b
  let[@inline] lt op a b = if both a b then of_bool (n a < n b) else op a b
  let[@inline] le op a b = if both a b then of_bool (n a <= n b) else op a b
  let[@inline] eq_b op a b = if both a b then n a = n b else tag (op a b) = 1
  let[@inline] lt_b op a b = if both a b then n a < n b else tag (op a b) = 1
  let[@inline] le_b op a b = if both a b then n a <= n b else tag (op a b) = 1
  (* A Nat or word below 2^62 is the same 64-bit word. *)
  let[@inline] same64 op a = if L.is_int a then a else op a
  (* Nat division by zero is zero, and the remainder is the dividend. *)
  let[@inline] div op a b = if both a b then of_int (if n b = 0 then 0 else n a / n b) else op a b
  let[@inline] rem op a b = if both a b then of_int (if n b = 0 then n a else n a mod n b) else op a b
  let[@inline] shift_right op a b =
    if both a b then of_int (if n b >= 63 then 0 else n a lsr n b) else op a b
  (* An array already in the heap, an index in range; else the primitive,
     which also unpacks a compacted array and reports a bad index. *)
  (* A compacted array is read where it lies, without decoding it into
     an array first. *)
  let[@inline] packed_array region at = Region.tag region at = 246
  let packed_length region at = Region.sized region at 8 24
  let[@inline] array_size op a = match host a with
    | Array x -> of_int x.Varray.length
    | Packed {region;at} when packed_array region at -> of_int (packed_length region at)
    | Image_array p -> of_int (Obj.size p - 1)
    | _ -> op a
  let[@inline] array_get op a i = match host a with
    | Array x when L.is_int i && n i >= 0 && n i < x.Varray.length -> Varray.get x (n i)
    | Packed {region;at} when L.is_int i && packed_array region at && n i >= 0
                              && n i < packed_length region at ->
        Region.child region (at+24+8*n i)
    | Image_array p when L.is_int i && n i >= 0 && n i < Obj.size p - 1 -> Obj.obj (Obj.field p (n i + 1))
    | _ -> op a i
  let[@inline] array_get_or op d a i = match host a with
    | Array x when L.is_int i && n i >= 0 && n i < x.Varray.length -> Varray.get x (n i)
    | Packed {region;at} when L.is_int i && packed_array region at && n i >= 0
                              && n i < packed_length region at ->
        Region.child region (at+24+8*n i)
    | Image_array p when L.is_int i && n i >= 0 && n i < Obj.size p - 1 -> Obj.obj (Obj.field p (n i + 1))
    | _ -> op d a i

  type t =
    | Ternary of string * ((value -> value -> value -> value) -> value -> value -> value -> value)
    | Binary of string * ((value -> value -> value) -> value -> value -> value)
    | Unary of string * ((value -> value) -> value -> value)

  (* Sums and shift masks hold only at 64 bits; ordering only unsigned. *)
  let of_primitive name =
    let unsigned = ["UInt8";"UInt16";"UInt32";"UInt64";"USize"] and wide = ["UInt64";"USize"] in
    let family types op = List.exists (fun t -> name = t ^ "." ^ op) types in
    let b path f = Some (Binary (path,f)) in
    match name with
    | "Nat.add" -> b "add" add
    | "Nat.sub" -> b "nat_sub" nat_sub
    | "Nat.decEq" | "Nat.beq" -> b "eq" eq
    | "Nat.decLt" -> b "lt" lt
    | "Nat.decLe" | "Nat.ble" -> b "le" le
    | "Nat.land" -> b "logand" logand | "Nat.lor" -> b "logor" logor | "Nat.xor" -> b "logxor" logxor
    | "Nat.div" -> b "div" div | "Nat.mod" -> b "rem" rem | "Nat.shiftRight" -> b "shift_right" shift_right
    | "Array.size" | "Array.usize" -> Some (Unary ("array_size",array_size))
    | "Array.getInternal" | "Array.getInternalBorrowed" | "Array.uget" | "Array.ugetBorrowed" ->
        b "array_get" array_get
    | "Array.get!Internal" | "Array.get!InternalBorrowed" -> Some (Ternary ("array_get_or",array_get_or))
    | "USize.ofNat" | "UInt64.ofNat" | "UInt64.toUSize" | "USize.toUInt64" -> Some (Unary ("same64",same64))
    | _ when family wide "add" -> b "add" add
    | _ when family wide "shiftRight" -> b "shift_right64" shift_right64
    | _ when family unsigned "sub" -> b "word_sub" word_sub
    | _ when family unsigned "land" -> b "logand" logand
    | _ when family unsigned "lor" -> b "logor" logor
    | _ when family unsigned "xor" -> b "logxor" logxor
    | _ when family unsigned "decEq" -> b "eq" eq
    | _ when family unsigned "decLt" -> b "lt" lt
    | _ when family unsigned "decLe" -> b "le" le
    | _ -> None
end

