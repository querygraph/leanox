(* Persistent arrays, shared by the interpreter and compiled code. Every
   version is a length and a cell. The newest cell owns the buffer and
   each older cell records how it differs from the next newer one, so a
   program that uses an array linearly updates in place, as Lean's
   runtime does for unshared arrays, and a shared array stays correct
   without reference counts. Reading or updating an older version gives
   it a buffer of its own, a copy with its differences applied, which is
   when Lean would have copied the shared array; the newest version keeps
   its buffer. The root counts the differences recorded against its
   buffer; once they reach the buffer's length, the next update copies
   instead. So a copy applies at most about as many differences as the
   array is long, and copies cost one step per update, amortized.

   Arrays are shared across domains freely (in references, task results,
   promises), so every update and every read of an older version holds
   the family's lock: one compare-and-set, since an array is mostly used
   on the domain that made it. A frozen array (one of a compacted region)
   is read without it: it never changes and holds that version; its first
   update copies it into a buffer.

   A read of the version that owns the buffer takes no lock either: it
   reads the state, the element, then the state again, and keeps the
   element if the state is physically the same Root. This rests on one
   invariant of the writers, who hold the lock: a cell stops being Root
   before its buffer changes (edit), and no other cell's buffer changes.
   The state is an atomic field, and OCaml executes each domain's
   accesses in order with atomics sequentially consistent, so an element
   read after a change to the buffer is followed by a state read that
   sees the cell is no longer that Root. Each Root is a fresh block, so
   it cannot recur. *)

(* Elements are never flat floats (Lean values), so buffers are arrays of
   pointers and immediates, read and written without a float test. *)
type ('a : value non_float) t = { cell : 'a cell; length : int; mutable id : int [@atomic] }
and ('a : value non_float) cell = { mutable state : 'a state [@atomic]; lock : bool Atomic.t }
and ('a : value non_float) state =
  | Root of 'a array * int
  | Diff of int * 'a * 'a cell
  | Swap of int * int * 'a cell
  | Frozen of int * (int -> 'a)

let family state = { state; lock = Atomic.make false }
let of_array a = { cell = family (Root (a,0)); length = Array.length a; id = 0 }
let empty () = of_array [||]
(* An array of n elements read by [read], with an identity if it has one. *)
let frozen ?(id=0) n read = { cell = family (Frozen (n,read)); length = n; id }

let exchange buf i j =
  let x = buf.(i) in
  buf.(i) <- buf.(j);
  buf.(j) <- x

(* Give an older version a buffer of its own: a copy of the newest
   buffer with the differences between them applied, oldest last. Under
   the lock. Other versions keep their buffers, and versions recorded
   against this one stay correct, since every version's elements are
   fixed. *)
let own (cell : 'a cell) =
  let rec path newer c = match c.state with
    | Root (buf,_) -> #(buf,newer)
    | Frozen _ -> assert false
    | Diff (_,_,next) | Swap (_,_,next) -> path (c::newer) next in
  let #(buf,newer) = path [] cell in
  let copy = Array.copy buf in
  List.iter (fun c -> match c.state with
    | Diff (i,v,_) -> copy.(i) <- v
    | Swap (i,j,_) -> exchange copy i j
    | Root _ | Frozen _ -> assert false) newer;
  cell.state <- Root (copy,0);
  #(copy,0)

(* Inspect the state under the lock, since another reader may already
   have given this version its own buffer. *)
let[@inline] buffer c = match c.state with
  | Root (buf,k) -> #(buf,k)
  | Diff _ | Swap _ -> own c
  | Frozen (extent,read) ->
      (* A pop shortens a version, never its shared backing store. *)
      let buf = Array.init extent read in
      c.state <- Root (buf,0);
      #(buf,0)

let[@inline always] with_buffer c f =
  while not (Atomic.compare_and_set c.lock false true) do Domain.cpu_relax () done;
  match (let #(buf,k) = buffer c in f buf k) with
  | v -> Atomic.set c.lock false; v
  | exception exn -> Atomic.set c.lock false; raise exn

let rec get a i = match a.cell.state with
  | Frozen (_,read) -> read i
  | Root (buf,_) as owner ->
      let x = buf.(i) in
      if a.cell.state == owner then x else get a i
  | Diff _ | Swap _ -> with_buffer a.cell (fun buf _ -> buf.(i))

let to_array a =
  with_buffer a.cell (fun buf _ -> Array.sub buf 0 a.length)

(* Record the inverse before editing in place. A full history or a
   push beyond capacity starts a new family with no inverse to keep. *)
let[@inline always] edit c buf k i ~undo ~write ~copy =
  let n = Array.length buf in
  if i < n && k < max 4 n then begin
    let next = { state = Root (buf,k+1); lock = c.lock } in
    c.state <- undo next;
    write buf;
    next
  end else begin
    let fresh = copy n in
    write fresh;
    family (Root (fresh,0))
  end

let store a i v =
  with_buffer a.cell (fun[@inline always] buf k ->
    edit a.cell buf k i
      ~undo:(fun next -> Diff (i,buf.(i),next))
      ~write:(fun b -> b.(i) <- v)
      ~copy:(fun n ->
        let fresh = Array.make (if i < n then n else max 4 (2 * (i+1))) v in
        Array.blit buf 0 fresh 0 a.length;
        fresh))

(* A swap is its own inverse. No intermediate version is observable. *)
let swap a i j =
  let cell = with_buffer a.cell (fun[@inline always] buf k ->
    edit a.cell buf k i
      ~undo:(fun next -> Swap (i,j,next))
      ~write:(fun b -> exchange b i j)
      ~copy:(fun _ -> Array.sub buf 0 a.length)) in
  { cell; length = a.length; id = 0 }

let set a i v = { cell = store a i v; length = a.length; id = 0 }
let push a v = { cell = store a a.length v; length = a.length + 1; id = 0 }
let pop a = if a.length = 0 then a else { a with length = a.length - 1; id = 0 }
