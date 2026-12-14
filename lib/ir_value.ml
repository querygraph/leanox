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
  | Cell of value ref
  | Thunk of value Lazy.t
  | Foreign of foreign
and obj = {
  mutable tag : int;
  fields : value array;
  (* usize fields, then packed scalars in declaration order of offsets. *)
  scalars : Bytes.t;
}
and closure = { fn : target; arity : int; args : value list }
(* A compiled function, or a function supplied by the host. *)
and target = Named of string | Host of (value list -> value)
(* A persistent array. Every version is a length and a cell. The newest
   cell owns the buffer and older cells record how they differ from it,
   so a program that uses an array linearly updates in place, as Lean's
   runtime does for unshared arrays, and a shared array stays correct
   without reference counts. A machine never shares cells across domains. *)
and varray = { cell : cell; length : int }
and cell = { mutable state : state }
and state = Root of value array | Diff of int * value * cell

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
  let of_array a = {cell={state=Root a};length=Array.length a}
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

  let set a i v = {a with cell=store a.cell i v}
  let push a v = {cell=store a.cell a.length v;length=a.length+1}
  let pop a = if a.length = 0 then a else {a with length=a.length-1}
end

(* Constructors with scalar or object fields. *)
let obj tag fields = Obj {tag;fields;scalars=Bytes.empty}
let list_of what v =
  let rec loop acc = function
    | Int _ -> List.rev acc
    | Obj {tag=1;fields=[|x;rest|];_} -> loop (x::acc) rest
    | v -> fail "%s: expected a list, found a %s" what (kind v) in
  loop [] v
let to_list xs = List.fold_right (fun x rest -> obj 1 [|x;rest|]) xs unit
