(* Persistent arrays, shared by the interpreter and compiled code. Every
   version is a length and a cell. The newest cell owns the buffer and
   older cells record how they differ from it, so a program that uses an
   array linearly updates in place, as Lean's runtime does for unshared
   arrays, and a shared array stays correct without reference counts. The
   root counts the differences recorded against its buffer; once they
   reach the buffer's length, the next update copies instead, as Lean
   copies a shared array. So reaching any version takes at most about as
   many steps as the array is long, and copies cost one step per update,
   amortized.

   Arrays are shared across domains freely (in references, task results,
   promises), and reading an old version reroots its family, so every
   operation on a family holds the family's lock: one compare-and-set,
   since an array is mostly used on the domain that made it. A frozen
   array (one of a compacted region) is read without it: it never changes
   and holds that version; its first update copies it into a buffer. *)

type 'a t = { cell : 'a cell; length : int; mutable id : int [@atomic] }
and 'a cell = { mutable state : 'a state; lock : bool Atomic.t }
and 'a state =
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

(* Make this cell own the buffer by reversing the differences, and return
   the buffer with the count of differences against it. Under the lock. *)
let root (cell : 'a cell) =
  let rec path acc c = match c.state with
    | Root (buf,k) -> #(buf,k,acc)
    | Frozen _ -> assert false
    | Diff (_,_,next) | Swap (_,_,next) -> path (c::acc) next in
  let #(buf,k,older) = path [] cell in
  List.iter (fun c -> match c.state with
    | Diff (i,v,next) ->
        let shadowed = buf.(i) in
        buf.(i) <- v; next.state <- Diff (i,shadowed,c); c.state <- Root (buf,k)
    | Swap (i,j,next) ->
        exchange buf i j;
        next.state <- Swap (i,j,c); c.state <- Root (buf,k)
    | Root _ | Frozen _ -> assert false) older;
  #(buf,k)

(* Only a difference needs the rerooting walk. Inspect the state
   under the lock, since another reader may have reversed the path. *)
let[@inline] buffer c = match c.state with
  | Root (buf,k) -> #(buf,k)
  | Diff _ | Swap _ -> root c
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

let get a i = match a.cell.state with
  | Frozen (_,read) -> read i
  | _ -> with_buffer a.cell (fun buf _ -> buf.(i))

let to_array a =
  with_buffer a.cell (fun buf _ -> Array.sub buf 0 a.length)

(* Record the inverse before editing in place. A full history or a
   push beyond capacity starts a new family with no inverse to keep. *)
let[@inline always] edit c buf k i ~undo ~write ~copy =
  let n = Array.length buf in
  if i < n && k < max 4 n then begin
    let next = { state = Root (buf,k+1); lock = c.lock } in
    let back = undo next in
    write buf;
    c.state <- back;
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
