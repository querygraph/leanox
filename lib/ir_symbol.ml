(* Function names, interned once per process: a closure names its
   function by a symbol, and each machine finds that function by the
   symbol's number in an array instead of hashing the name at every
   application. Interning takes a lock; it happens when code is resolved
   or a compiled unit is initialized, not when a closure is applied. *)
type t = { name : string; id : int }

let table : (string,t) Hashtbl.t = Hashtbl.create 4096
let by_id = ref [||]
let lock = Mutex.create ()

let intern name = Mutex.protect lock (fun () ->
  match Hashtbl.find_opt table name with
  | Some s -> s
  | None ->
      let s = {name;id=Hashtbl.length table} in
      Hashtbl.add table name s;
      if s.id = Array.length !by_id then begin
        let a = Array.make (max 1024 (2 * s.id)) "" in
        Array.blit !by_id 0 a 0 s.id; by_id := a
      end;
      !by_id.(s.id) <- name;
      s)

let name id = Mutex.protect lock (fun () ->
  if id >= 0 && id < Hashtbl.length table then !by_id.(id) else "?")
