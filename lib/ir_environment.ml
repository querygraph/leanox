(* Lean's environment belongs to the process. The lock protects short
   reads and updates. A spawn reads PATH inside posix_spawnp, so it
   stays a reader until the child starts. Concurrent spawns can overlap.
   A pending writer closes admission until the active spawns finish. *)
open Ir_value

external change_raw : string -> string option -> unit = "leanox_change_env"
external spawn_raw : string -> string array -> string array -> string option -> Unix.file_descr array
  -> bool -> int = "leanox_spawn_bytecode" "leanox_spawn"

let lock = Mutex.create ()
let get key = Mutex.protect lock (fun () -> Sys.getenv_opt key)
let first keys = Mutex.protect lock (fun () -> List.find_map Sys.getenv_opt keys)
let entries () = Mutex.protect lock Unix.environment

let changed = Condition.create ()
let launches = ref 0
let writers = ref 0

let update key value =
  Mutex.protect lock (fun () ->
    incr writers;
    Fun.protect (fun () ->
      while !launches > 0 do Condition.wait changed lock done;
      change_raw key value)
      ~finally:(fun () ->
        decr writers;
        if !writers = 0 then Condition.broadcast changed))

let during_launch f =
  Mutex.protect lock (fun () ->
    while !writers > 0 do Condition.wait changed lock done;
    incr launches);
  Fun.protect f ~finally:(fun () ->
    Mutex.protect lock (fun () ->
      decr launches;
      if !launches = 0 && !writers > 0 then Condition.broadcast changed))

(* The child's environment: the parent's if inherited, changed in order
   by each entry, which sets a variable or with none removes it. *)
let environment inherited changes =
  let without key env =
    List.filter (fun kv -> not (String.starts_with ~prefix:(key ^ "=") kv)) env in
  let change env entry =
    if not (is_ctor entry) then fail "spawn: unexpected environment entry %s" (kind entry);
    let key = to_string (field entry 0) in
    match to_option (field entry 1) with
    | Some v -> without key env @ [key ^ "=" ^ to_string v]
    | None -> without key env in
  let base = if inherited then Array.to_list (Unix.environment ()) else [] in
  Array.of_list (List.fold_left change base changes)

let spawn ~inherit_env ~changes cmd argv cwd fds setsid =
  during_launch (fun () ->
    spawn_raw cmd argv (environment inherit_env changes) cwd fds setsid)
