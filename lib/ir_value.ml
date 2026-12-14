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
   without reference counts. A machine never shares cells across domains. *)
and varray = { cell : cell; length : int; mutable id : int [@atomic] }
and cell = { mutable state : state }
and state = Root of value array | Diff of int * value * cell
and reference = { mutable contents : value; mutable id : int [@atomic] }

(* What a runtime function may ask of the evaluator: apply a closure,
   call a compiled function by name, or find the context of the domain it
   runs on, for work that moves to another domain. *)
type context = {
  apply : value -> value list -> value;
  call : string -> value list -> value;
  local : unit -> context;
}

let fail = Compact.fail
let unit = Int Z.zero
let of_bool b = Int (if b then Z.one else Z.zero)
let of_int n = Int (Z.of_int n)

let kind = function
  | Int _ -> "scalar" | Float _ -> "float" | Str _ -> "string" | Array _ -> "array"
  | Bytes _ -> "byte array" | Obj _ -> "constructor" | Closure _ -> "closure"
  | Cell _ -> "reference" | Thunk _ -> "thunk" | Foreign _ -> "host object"

let small what = function
  | Int n when Z.fits_int n -> Z.to_int n
  | v -> fail "%s: expected a small number, found a %s" what (kind v)

module Varray = struct
  let filler = Int Z.zero
  let of_array a = {cell={state=Root a};length=Array.length a;id=0}
  let empty () = of_array [||]

  (* Make this cell own the buffer by reversing the differences. *)
  let buffer cell =
    let rec path acc c = match c.state with
      | Root buf -> buf,acc
      | Diff (_,_,next) -> path (c::acc) next in
    let buf,older = path [] cell in
    List.iter (fun c ->
      match c.state with
      | Diff (i,v,next) ->
          let shadowed = buf.(i) in
          buf.(i) <- v;
          next.state <- Diff (i,shadowed,c);
          c.state <- Root buf
      | Root _ -> assert false) older;
    buf

  let get a i = (buffer a.cell).(i)
  let to_array a = Array.sub (buffer a.cell) 0 a.length

  let store cell i v =
    let buf = buffer cell in
    let buf =
      if i < Array.length buf then buf else begin
        let wider = Array.make (max 4 (2 * (i+1))) filler in
        Array.blit buf 0 wider 0 (Array.length buf);
        wider
      end in
    (* A slot beyond the old buffer holds the filler in every version. *)
    let shadowed = buf.(i) in
    let next = {state=Root buf} in
    buf.(i) <- v;
    cell.state <- Diff (i,shadowed,next);
    next

  let set a i v = {a with cell=store a.cell i v;id=0}
  let push a v = {cell=store a.cell a.length v;length=a.length+1;id=0}
  let pop a = if a.length = 0 then a else {a with length=a.length-1;id=0}
end

(* Constructors with scalar or object fields. *)
let obj tag fields = Obj {tag;fields;scalars=Bytes.empty;id=0}
let with_scalars tag fields scalars = Obj {tag;fields;scalars;id=0}
let closure fn arity args = Closure {fn;arity;args;id=0}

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
let identities = Atomic.make 1
let fresh_address () = 8 * Atomic.fetch_and_add identities 1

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
  | Thunk _ | Foreign _ -> fail "ptrAddrUnsafe of a %s" (kind v)
let list_of what v =
  let rec loop acc = function
    | Int _ -> List.rev acc
    | Obj {tag=1;fields=[|x;rest|];_} -> loop (x::acc) rest
    | v -> fail "%s: expected a list, found a %s" what (kind v) in
  loop [] v
let to_list xs = List.fold_right (fun x rest -> obj 1 [|x;rest|]) xs unit
