(* Lean's environment belongs to the process. The lock protects short
   reads and updates. A spawn reads the environment to build the child's,
   so it stays a reader until the child starts. Concurrent spawns can
   overlap. A pending writer closes admission until the active spawns
   finish. *)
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

(* The child's environment (Lean 4.37 build_env): the parent's if
   inherited, then each entry sets a variable in place or at the end, or
   with none removes it. Names that are empty or contain '=' are skipped. *)
let environment inherited changes =
  let split kv = match String.index_opt kv '=' with
    | Some i -> String.sub kv 0 i,String.sub kv (i+1) (String.length kv - i - 1)
    | None -> kv,"" in
  let change vars entry =
    if not (is_ctor entry) then fail "spawn: unexpected environment entry %s" (kind entry);
    let key = to_string (field entry 0) in
    if key = "" || String.contains key '=' then vars else
    match to_option (field entry 1) with
    | Some v ->
        let v = to_string v in
        if List.mem_assoc key vars then List.map (fun (k,x) -> k,if k = key then v else x) vars
        else vars @ [key,v]
    | None ->
        let rec drop = function [] -> [] | (k,_) :: rest when k = key -> rest | kv :: rest -> kv :: drop rest in
        drop vars in
  let base = if inherited then List.map split (Array.to_list (Unix.environment ())) else [] in
  Array.of_list (List.map (fun (k,v) -> k ^ "=" ^ v) (List.fold_left change base changes))

(* Run a command as Lean 4.37 does through libuv: a command without '/'
   is looked up in the child's PATH (or the default path), where a missing
   or inaccessible candidate passes to the next and EACCES is reported
   only if nothing runs; a file the system cannot execute runs under
   /bin/sh. *)
let spawn ~inherit_env ~changes cmd argv cwd fds setsid =
  during_launch (fun () ->
    let env = environment inherit_env changes in
    let run file =
      try spawn_raw file argv env cwd fds setsid
      with Unix.Unix_error (Unix.ENOEXEC,_,_) ->
        let rest = Array.sub argv 1 (Array.length argv - 1) in
        spawn_raw "/bin/sh" (Array.append [|"/bin/sh";file|] rest) env cwd fds setsid in
    if String.contains cmd '/' then run cmd else
    let path = match Array.find_opt (String.starts_with ~prefix:"PATH=") env with
      | Some kv -> String.sub kv 5 (String.length kv - 5)
      | None -> "/usr/bin:/bin" in
    let rec search eacces = function
      | [] -> raise (Unix.Unix_error ((if eacces then Unix.EACCES else Unix.ENOENT),"spawn",cmd))
      | dir :: rest when String.length dir >= 1024 -> search eacces rest
      | dir :: rest ->
          let file = if dir = "" then "./" ^ cmd else dir ^ "/" ^ cmd in
          match run file with
          | pid -> pid
          | exception Unix.Unix_error ((Unix.ENOENT|Unix.ENOTDIR),_,_) -> search eacces rest
          | exception Unix.Unix_error (Unix.EACCES,_,_) -> search true rest in
    search false (String.split_on_char ':' path))
