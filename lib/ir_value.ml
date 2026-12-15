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
(* A persistent array. Every version is a length and a cell. The newest
   cell owns the buffer and older cells record how they differ from it,
   so a program that uses an array linearly updates in place, as Lean's
   runtime does for unshared arrays, and a shared array stays correct
   without reference counts. The root counts the differences recorded
   against its buffer; once they reach the buffer's length, the next
   update copies instead, as Lean copies a shared array. So reaching any
   version takes at most about as many steps as the array is long, and
   copies cost one step per update, amortized.

   Arrays are shared across domains freely (in references, task results,
   promises), and reading an old version reroots its family, so every
   operation on a family holds the family's lock. A region array is read
   without it: its bytes never change and hold that version. *)
and varray = { cell : cell; length : int; mutable id : int [@atomic] }
and cell = { mutable state : state; lock : Mutex.t }
and state =
  | Root of value array * int
  | Diff of int * value * cell
  (* An array of a compacted region: its region and the byte offset of
     its first element. The first update copies it into a buffer. *)
  | Frozen of region * int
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
let unit = Int Z.zero
let of_bool b = Int (if b then Z.one else Z.zero)
let of_int n = Int (Z.of_int n)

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

let small what = function
  | Int n when Z.fits_int n -> Z.to_int n
  | v -> fail "%s: expected a small number, found a %s" what (kind v)

module Varray = struct
  let filler = Int Z.zero
  let family state = {state;lock=Mutex.create ()}
  let of_array a = {cell=family (Root (a,0));length=Array.length a;id=0}

  let locked cell f =
    Mutex.lock cell.lock;
    match f () with
    | v -> Mutex.unlock cell.lock; v
    | exception e -> Mutex.unlock cell.lock; raise e
  let empty () = of_array [||]

  (* Make this cell own the buffer by reversing the differences, and
     return the buffer with the count of differences against it. *)
  let root cell =
    let rec path acc c = match c.state with
      | Root (buf,k) -> buf,k,acc
      | Frozen (r,at) ->
          let n = Compact.word r.part.data (at-16) in
          let buf = Array.init n (fun i -> Region.child r (at+8*i)) in
          c.state <- Root (buf,0); buf,0,acc
      | Diff (_,_,next) -> path (c::acc) next in
    let buf,k,older = path [] cell in
    List.iter (fun c ->
      match c.state with
      | Diff (i,v,next) ->
          let shadowed = buf.(i) in
          buf.(i) <- v;
          next.state <- Diff (i,shadowed,c);
          c.state <- Root (buf,k)
      | Root _ | Frozen _ -> assert false) older;
    buf,k

  let buffer cell = fst (root cell)

  let get a i = match a.cell.state with
    | Frozen (r,at) -> Region.child r (at+8*i)
    | _ -> locked a.cell (fun () -> (buffer a.cell).(i))
  let to_array a = locked a.cell (fun () -> Array.sub (buffer a.cell) 0 a.length)

  let store cell i v = locked cell (fun () ->
    let buf,k = root cell in
    let n = Array.length buf in
    if i < n && k < max 4 n then begin
      let shadowed = buf.(i) in
      let next = {state=Root (buf,k+1);lock=cell.lock} in
      buf.(i) <- v;
      cell.state <- Diff (i,shadowed,next);
      next
    end else begin
      (* A new buffer, wider if needed; older versions keep the old one. *)
      let fresh = Array.make (if i < n then n else max 4 (2 * (i+1))) filler in
      Array.blit buf 0 fresh 0 n;
      fresh.(i) <- v;
      family (Root (fresh,0))
    end)

  let set a i v = {a with cell=store a.cell i v;id=0}
  let push a v = {cell=store a.cell a.length v;length=a.length+1;id=0}
  let pop a = if a.length = 0 then a else {a with length=a.length-1;id=0}
end

(* Constructors with scalar or object fields. *)
let obj tag fields = Obj {tag;fields;scalars=Bytes.empty;id=0}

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
           Array {cell=Varray.family (Frozen (p.region,at+24));length=n;id}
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
let with_scalars tag fields scalars = Obj {tag;fields;scalars;id=0}
let closure fn arity args = Closure {fn;arity;args;id=0}

(* Constructors read alike whether built here or compacted. A field that
   is a leaf (a string, a big number, an array) comes decoded; a
   constructor stays where it lies. *)
let leaf = function Packed p as v when Region.tag p > Region.max_ctor -> view v | v -> v
let tag_of = function
  | Int n -> Z.to_int n
  | Obj o -> o.tag
  | Packed p -> Region.tag p
  | v -> fail "expected a constructor, found a %s" (kind v)
let field_of v i = match v with
  | Obj o -> leaf o.fields.(i)
  | Packed p -> leaf (Region.field p i)
  | v -> fail "expected a constructor, found a %s" (kind v)
(* The scalar area of a constructor: bytes, start and length. *)
let scalars_of = function
  | Obj o -> o.scalars,0,Bytes.length o.scalars
  | Packed p -> Region.scalars p
  | v -> fail "expected a constructor, found a %s" (kind v)
let u64_of v off =
  let b,start,len = scalars_of v in
  if off < 0 || off+8 > len then fail "scalar field out of range";
  Bytes.get_int64_le b (start+off)
let u8_of v off =
  let b,start,len = scalars_of v in
  if off < 0 || off >= len then fail "scalar field out of range";
  Bytes.get_uint8 b (start+off)
let is_ctor = function Obj _ -> true | Packed p -> Region.tag p <= Region.max_ctor | _ -> false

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
let list_of what v =
  let rec loop acc = function
    | Int _ -> List.rev acc
    | Obj {tag=1;fields=[|x;rest|];_} -> loop (x::acc) rest
    | Packed _ as v -> loop acc (view v)
    | v -> fail "%s: expected a list, found a %s" what (kind v) in
  loop [] v
let to_list xs = List.fold_right (fun x rest -> obj 1 [|x;rest|]) xs unit
