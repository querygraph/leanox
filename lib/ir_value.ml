(* Runtime values for executable Lean IR. OxCaml's collector owns all
   storage, so the reference count statements of the IR are ignored and
   every value is treated as shared: updates copy. A boxed scalar, a big
   number, a constructor without fields, an unboxed machine word and an
   erased argument are all one integer, as in Lean's tagged pointers. *)

(* Runtime objects owned by the host, such as file handles. Each module
   that needs one adds its own case. *)
type foreign = ..

type value =
  | Int of Z.t
  | Float of float
  | Str of string
  | Array of varray
  | Bytes of string
  | Obj of obj
  | Closure of closure
  | Cell of reference
  | Thunk of value Lazy.t
  | Foreign of foreign
  (* An object of a compacted region (an .olean part), read where it
     lies. The evaluator reads its tag, fields and scalars from the bytes;
     runtime functions see it through [view]. *)
  | Packed of packed
and packed = { region : region; at : int }
(* A loaded part, and the parts its pointers may also reach. *)
and region = { part : Compact.part; deps : region list }
(* Heap values that Lean may compare by address carry an identity, zero
   until ptrAddrUnsafe first asks for it. *)
and obj = {
  mutable tag : int;
  fields : value array;
  (* usize fields, then packed scalars in declaration order of offsets. *)
  scalars : Bytes.t;
  mutable id : int [@atomic];
}
and closure = { fn : target; arity : int; args : value list; mutable id : int [@atomic] }
(* A compiled function, or a function supplied by the host. *)
and target = Named of string | Host of (value list -> value)
(* Arrays are persistent; see Varray. *)
and varray = value Varray.t
and reference = { mutable contents : value; mutable id : int [@atomic] }

(* What a runtime function may ask of the evaluator: apply a closure,
   call a compiled function by name, or find the context of the domain it
   runs on, for work that moves to another domain. *)
type context = {
  apply : value -> value list -> value;
  call : string -> value list -> value;
  local : unit -> context;
  (* Run a module's initializers if the program has the module, as a
     program does for a module linked into it (runModInitCore). *)
  initialize : string -> bool;
  (* The program's declaration of a name; the module the program was
     compiled with it from, if any; adding one that the running program compiled
     (evalConst). A name, once declared, keeps its declaration. *)
  decl : string -> Ir.decl option;
  compiled_in : string -> string option;
  define : Ir.decl -> unit;
  (* Give a declaration the value its initializer computed. *)
  set_initialized : string -> value -> unit;
}

let fail = Compact.fail

let kind = function
  | Int _ -> "scalar" | Float _ -> "float" | Str _ -> "string" | Array _ -> "array"
  | Bytes _ -> "byte array" | Obj _ -> "constructor" | Closure _ -> "closure"
  | Cell _ -> "reference" | Thunk _ -> "thunk" | Foreign _ -> "host object"
  | Packed _ -> "compacted object"

(* Reading compacted regions. A pointer word is a boxed scalar (odd) or
   the address of an object in the region or one of its dependencies. *)
module Region = struct
  let max_ctor = 243

  let rec child r at = pointer r (String.get_int64_le r.part.data at)
  and pointer r bits =
    if Int64.logand bits 1L = 1L then Int (Z.of_int64_unsigned (Int64.shift_right_logical bits 1))
    else
      let ptr = Int64.to_int bits in
      let rec find r =
        let i = ptr - r.part.base in
        if i >= r.part.first && i < r.part.limit then
          (if i land 7 <> 0 then fail "unaligned pointer 0x%x" ptr; Some (Packed {region=r;at=i}))
        else List.find_map find r.deps in
      match find r with
      | Some v -> v
      | None -> fail "pointer 0x%x outside its compacted regions" ptr

  let tag p = String.get_uint8 p.region.part.data (p.at+7)
  let address p = p.region.part.base + p.at

  (* A constructor's field count and size in bytes, checked. *)
  let shape p =
    let d = p.region.part.data in
    let n = String.get_uint8 d (p.at+6) and size = String.get_uint16_le d (p.at+4) in
    if tag p > max_ctor || size < 8+8*n || size > p.region.part.limit - p.at then
      fail "invalid compacted constructor at 0x%x" (address p);
    n,size

  let field p i =
    let n,_ = shape p in
    if i < 0 || i >= n then fail "field %d of a compacted constructor with %d" i n;
    child p.region (p.at+8+8*i)

  (* The scalar area: the bytes and the offset where it starts. *)
  let scalars p =
    let n,size = shape p in
    Bytes.unsafe_of_string p.region.part.data,p.at+8+8*n,size-8-8*n

  (* Length and capacity of an array, scalar array or string, checked. *)
  let sized p width header =
    let d = p.region.part.data in
    let len = Compact.word d (p.at+8) and cap = Compact.word d (p.at+16) in
    if len > cap || cap > (p.region.part.limit - p.at - header) / width then
      fail "invalid compacted array at 0x%x" (address p);
    len
end

module Varray = Varray

(* Every other module builds, reads and takes apart values through the
   functions below, never through the constructors of [value], so the
   representation can change here alone. A function that expects one
   kind of value fails, naming the kind it found, when given another. *)

(* Numbers: Nat, Int, machine words, characters and constructors without
   fields share one representation. *)
let unit = Int Z.zero
let[@inline] of_z n = Int n
let of_int n = Int (Z.of_int n)
let of_bool b = if b then Int Z.one else unit
let[@inline] is_num = function Int _ -> true | _ -> false
let[@inline] to_z = function
  | Int n -> n
  | v -> fail "expected a number, found a %s" (kind v)
let[@inline] to_int v = Z.to_int (to_z v)
let to_bool v = Z.sign (to_z v) <> 0
let small what = function
  | Int n when Z.fits_int n -> Z.to_int n
  | v -> fail "%s: expected a small number, found a %s" what (kind v)

let[@inline] of_float f = Float f
let[@inline] to_float = function
  | Float f -> f
  | v -> fail "expected a float, found a %s" (kind v)

(* String, and ByteArray, whose bytes an OxCaml string holds. *)
let[@inline] of_string s = Str s
let[@inline] is_string = function Str _ -> true | _ -> false
let[@inline] to_string = function
  | Str s -> s
  | v -> fail "expected a string, found a %s" (kind v)
let[@inline] of_bytes s = Bytes s
let[@inline] to_bytes = function
  | Bytes s -> s
  | v -> fail "expected a byte array, found a %s" (kind v)

(* Arrays, persistent (Varray). *)
let[@inline] of_varray a = Array a
let[@inline] is_array = function Array _ -> true | _ -> false
let[@inline] to_varray = function
  | Array a -> a
  | v -> fail "expected an array, found a %s" (kind v)
let of_array a = Array (Varray.of_array a)
let to_array v = Varray.to_array (to_varray v)

(* Closures: a function, its arity and the arguments it has so far. *)
let closure fn arity args = Closure {fn;arity;args;id=0}
let[@inline] to_closure = function
  | Closure c -> c.fn,c.arity,c.args
  | v -> fail "expected a closure, found a %s" (kind v)

(* References (ST.Ref), thunks, and host objects. *)
let of_ref v = Cell {contents=v;id=0}
let[@inline] the_ref = function
  | Cell r -> r
  | v -> fail "expected a reference, found a %s" (kind v)
let ref_get v = (the_ref v).contents
let ref_set v x = (the_ref v).contents <- x
let[@inline] of_thunk t = Thunk t
let force = function
  | Thunk t -> Lazy.force t
  | v -> fail "expected a thunk, found a %s" (kind v)
let[@inline] of_foreign f = Foreign f
let[@inline] to_foreign = function
  | Foreign f -> f
  | v -> fail "expected a host object, found a %s" (kind v)

(* Constructors with object fields, then scalars: usize fields, then
   packed scalars in declaration order of offsets. *)
let obj tag fields = Obj {tag;fields;scalars=Bytes.empty;id=0}
let with_scalars tag fields scalars = Obj {tag;fields;scalars;id=0}

(* The same object: physically, or one compacted object read twice. *)
let same a b = a == b || match a,b with
  | Packed p,Packed q -> p.at = q.at && p.region == q.region
  | _ -> false

(* A compacted object as the value runtime functions expect, one level
   deep: its fields stay compacted. It keeps the object's address as its
   identity, so every view of one object is the same object to Lean. *)
let view = function
  | Packed p as v ->
      let d = p.region.part.data and at = p.at in
      let id = Region.address p in
      (match Region.tag p with
       | t when t <= Region.max_ctor ->
           let n,_ = Region.shape p in
           let b,off,len = Region.scalars p in
           Obj {tag=t;fields=Array.init n (fun i -> Region.child p.region (at+8+8*i));
                scalars=Bytes.sub b off len;id}
       | 246 ->
           let n = Region.sized p 8 24 in
           Array (Varray.frozen ~id n (fun i -> Region.child p.region (at+24+8*i)))
       | 248 ->
           let n = Region.sized p (String.get_uint8 d (at+6)) 24 in
           (match String.get_uint8 d (at+6) with
            | 1 -> Bytes (String.sub d (at+24) n)
            | 8 -> Array (Varray.of_array (Array.init n (fun i ->
                Float (Int64.float_of_bits (String.get_int64_le d (at+24+8*i))))))
            | w -> fail "compacted scalar array of width %d" w)
       | 249 ->
           let n = Region.sized p 1 32 in
           if n = 0 || d.[at+31+n] <> '\000' then fail "invalid compacted string at 0x%x" id;
           Str (String.sub d (at+32) (n-1))
       | 250 -> Int (Compact.bignum [p.region.part] id)
       | 251 -> Thunk (Lazy.from_val (Region.child p.region (at+8)))
       (* A view would copy a reference and lose its updates. *)
       | t -> ignore v; fail "unsupported compacted object kind %d at 0x%x" t id)
  | v -> v

(* Constructors read alike whether built here or compacted. A scalar is
   a constructor without fields, its tag its value. *)
let is_ctor = function Obj _ -> true | Packed p -> Region.tag p <= Region.max_ctor | _ -> false
let[@inline] tag = function
  | Int n when Z.fits_int n -> Z.to_int n
  | Obj o -> o.tag
  | Packed p -> Region.tag p
  | v -> fail "expected a constructor, found a %s" (kind v)
let nfields = function
  | Obj o -> Array.length o.fields
  | Packed p -> fst (Region.shape p)
  | _ -> 0
(* A field as it is stored: a compacted object stays compacted. *)
let[@inline] field v i = match v with
  | Obj o -> o.fields.(i)
  | Packed p -> Region.field p i
  | v -> fail "expected a constructor, found a %s" (kind v)
(* A field ready to read: one that is a compacted leaf (a string, a big
   number, an array) comes decoded; a constructor stays where it lies. *)
let leaf = function Packed p as v when Region.tag p > Region.max_ctor -> view v | v -> v
let field_of v i = leaf (field v i)
let fields = function
  | Obj o -> o.fields
  | Packed p -> Array.init (fst (Region.shape p)) (Region.field p)
  | v -> fail "expected a constructor, found a %s" (kind v)

(* Updates, which only code that owns a constructor it built makes. *)
let the_obj = function
  | Obj o -> o
  | v -> fail "expected a constructor, found a %s" (kind v)
let set_field v i x = (the_obj v).fields.(i) <- x
let set_tag v t = (the_obj v).tag <- t

(* The scalar area of a constructor: bytes, start and length. *)
let scalars_of = function
  | Obj o -> o.scalars,0,Bytes.length o.scalars
  | Packed p -> Region.scalars p
  | v -> fail "expected a constructor, found a %s" (kind v)
(* Scalars by byte offset into the scalar area. *)
let u64_of v off =
  let b,start,len = scalars_of v in
  if off < 0 || off+8 > len then fail "scalar field out of range";
  Bytes.get_int64_le b (start+off)
let u8_of v off =
  let b,start,len = scalars_of v in
  if off < 0 || off >= len then fail "scalar field out of range";
  Bytes.get_uint8 b (start+off)

let bytes_of (t:Ir.ty) = match t with
  | UInt8 -> 1 | UInt16 -> 2 | UInt32 | Float32 -> 4 | UInt64 | USize | Ir.Float -> 8
  | _ -> fail "unsupported scalar field type"

(* The scalar of type T at OFF of the LEN scalar bytes starting at START of B. *)
let read_scalar b start len off (t:Ir.ty) =
  if off < 0 || off + bytes_of t > len then fail "scalar field out of range";
  let off = start + off in
  match t with
  | UInt8 -> of_int (Bytes.get_uint8 b off)
  | UInt16 -> of_int (Bytes.get_uint16_le b off)
  | UInt32 -> Int (Z.of_int32_unsigned (Bytes.get_int32_le b off))
  | UInt64 | USize -> Int (Z.of_int64_unsigned (Bytes.get_int64_le b off))
  | Ir.Float -> Float (Int64.float_of_bits (Bytes.get_int64_le b off))
  | Float32 -> Float (Int32.float_of_bits (Bytes.get_int32_le b off))
  | _ -> fail "unsupported scalar field type"

(* A scalar of type T, as a value, at byte OFF of a constructor counting
   its object fields, as the IR's sproj and sset count. *)
let scalar v off t = match v with
  | Obj o -> read_scalar o.scalars 0 (Bytes.length o.scalars) (off - 8*Array.length o.fields) t
  | Packed p ->
      let n,_ = Region.shape p in
      let b,start,len = Region.scalars p in
      read_scalar b start len (off - 8*n) t
  | v -> fail "expected a constructor, found a %s" (kind v)

let set_scalar x off (t:Ir.ty) v =
  let o = the_obj x in
  let off = off - 8 * Array.length o.fields in
  if off < 0 || off + bytes_of t > Bytes.length o.scalars then fail "scalar field out of range";
  match t,v with
  | UInt8,Int n -> Bytes.set_uint8 o.scalars off (Z.to_int n)
  | UInt16,Int n -> Bytes.set_uint16_le o.scalars off (Z.to_int n)
  | UInt32,Int n -> Bytes.set_int32_le o.scalars off (Z.to_int32_unsigned n)
  | (UInt64|USize),Int n -> Bytes.set_int64_le o.scalars off (Z.to_int64_unsigned n)
  | Ir.Float,Float f -> Bytes.set_int64_le o.scalars off (Int64.bits_of_float f)
  | Float32,Float f -> Bytes.set_int32_le o.scalars off (Int32.bits_of_float f)
  | _ -> fail "unsupported scalar field write"

(* Lists and options, as Lean lays them out. *)
let list_of what v =
  let rec loop acc = function
    | Int _ -> List.rev acc
    | Obj {tag=1;fields=[|x;rest|];_} -> loop (x::acc) rest
    | Packed _ as v -> loop acc (view v)
    | v -> fail "%s: expected a list, found a %s" what (kind v) in
  loop [] v
let to_list xs = List.fold_right (fun x rest -> obj 1 [|x;rest|]) xs unit
let of_option = function Some v -> obj 1 [|v|] | None -> unit
let to_option = function Int _ -> None | v -> Some (field_of v 0)

(* What a value is, for the few places that take any value: showing it,
   saving it in a region. A compacted constructor stays compacted (read
   it with [tag], [field] and [scalars_of]); other compacted values come
   decoded. *)
type view =
  | Number of Z.t
  | Floating of float
  | String of string
  | Elements of varray
  | Byte_array of string
  | Constructor
  | Function of target
  | Reference
  | Suspension of value Lazy.t
  | Opaque of foreign

let rec classify = function
  | Int n -> Number n
  | Float f -> Floating f
  | Str s -> String s
  | Array a -> Elements a
  | Bytes s -> Byte_array s
  | Obj _ -> Constructor
  | Closure c -> Function c.fn
  | Cell _ -> Reference
  | Thunk t -> Suspension t
  | Foreign f -> Opaque f
  | Packed _ as v -> if is_ctor v then Constructor else classify (view v)

(* ptrAddrUnsafe. Lean compares addresses to decide that two values are
   the same object (ptrEq, PtrSet, its caches), so equal addresses must
   mean interchangeable values. A heap value gets a fresh identity the
   first time it is asked, kept by compare-and-set when domains race;
   its address is eight times that, aligned like a pointer. A small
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
  let equal a b = match a,b with
    | Str x,Str y | Bytes x,Bytes y -> String.equal x y
    | Float x,Float y -> Int64.equal (Int64.bits_of_float x) (Int64.bits_of_float y)
    | Int x,Int y -> Z.equal x y
    | _ -> false
  let hash = Hashtbl.hash
end)
let leaves = Leaves.create 64
let leaves_lock = Mutex.create ()

let address v =
  let claim get set = match get () with
    | 0 -> let a = fresh_address () in if set a then a else get ()
    | a -> a in
  match v with
  | Int n when Z.numbits n < 62 -> Z.to_int n * 2 + 1
  | Obj o -> claim (fun () -> o.id) (fun a -> Atomic.Loc.compare_and_set [%atomic.loc o.id] 0 a)
  | Closure c -> claim (fun () -> c.id) (fun a -> Atomic.Loc.compare_and_set [%atomic.loc c.id] 0 a)
  | Array a -> claim (fun () -> a.id) (fun i -> Atomic.Loc.compare_and_set [%atomic.loc a.id] 0 i)
  | Cell r -> claim (fun () -> r.id) (fun a -> Atomic.Loc.compare_and_set [%atomic.loc r.id] 0 a)
  | Int _ | Str _ | Bytes _ | Float _ ->
      Mutex.protect leaves_lock (fun () ->
        match Leaves.find_opt leaves v with
        | Some a -> a
        | None -> let a = fresh_address () in Leaves.add leaves v a; a)
  | Packed p -> Region.address p
  | Thunk _ | Foreign _ -> fail "ptrAddrUnsafe of a %s" (kind v)

(* ShareCommon's view of objects: one level of structure, whose fields
   must be the same objects. *)
let shallow_equal a b = match a,b with
  | Obj a,Obj b ->
      a == b || (a.tag = b.tag && Bytes.equal a.scalars b.scalars
                 && Array.length a.fields = Array.length b.fields
                 && Array.for_all2 (fun x y -> address x = address y) a.fields b.fields)
  | _ -> address a = address b
let shallow_hash = function
  | Obj o -> Hashtbl.hash (o.tag, Bytes.to_string o.scalars, Array.map address o.fields)
  | a -> Hashtbl.hash (address a)
