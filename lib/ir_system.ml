(* Synchronous Std.Internal.UV.System queries on Unix. Like IO, they
   observe the calling process at the time the action runs. *)
open Ir_value

external uname : unit -> string array = "leanox_uname"
external uptime : unit -> int = "leanox_uptime"
external usage : unit -> bytes = "leanox_getrusage"
external get_priority : int -> int = "leanox_getpriority"
external set_priority : int -> int -> unit = "leanox_setpriority"

let out_of_range what =
  raise (Ir_os.Lean_error (Ir_os.io_error ~message:(what ^ " out of range") Unix.EINVAL))

(* Lean 4.37 rejects a process ID beyond pid_t, then a priority beyond
   int, before libuv checks the priority's range. *)
let pid v =
  let n = to_uint64 v in
  if Int64.unsigned_compare n 0x7fff_ffffL > 0 then out_of_range "process id";
  Int64.to_int n

let change_priority process priority =
  let p = pid process and n = to_uint64 priority in
  if n < -0x8000_0000L || n > 0x7fff_ffffL then out_of_range "priority";
  if n < -20L || n > 19L then
    raise (Unix.Unix_error (Unix.EINVAL, "setpriority", ""));
  set_priority p (Int64.to_int n);
  unit

let passwd () =
  try Unix.getpwuid (Unix.geteuid ()) with
  | Not_found -> raise (Unix.Unix_error (Unix.ENOENT, "getpwuid", ""))

let home () = match Ir_environment.get "HOME" with
  | Some path -> path
  | None -> (passwd ()).pw_dir

(* libuv accepts an empty value and removes exactly one trailing slash
   from a non-root path. *)
let temp () =
  let path = Ir_environment.first ["TMPDIR"; "TMP"; "TEMP"; "TEMPDIR"]
    |> Option.value ~default:"/tmp" in
  let n = String.length path in
  if n > 1 && path.[n-1] = '/' then String.sub path 0 (n-1) else path

let environment () =
  let pair text =
    match String.index_opt text '=' with
    | None -> None
    | Some i ->
        let key = String.sub text 0 i in
        let value = String.sub text (i+1) (String.length text-i-1) in
        Some (obj 0 [|of_string key; of_string value|]) in
  Ir_environment.entries () |> Array.to_list |> List.filter_map pair |> Array.of_list |> of_array

let c_string v =
  let file = to_string v in
  if String.contains file '\000' then
    raise (Ir_os.Lean_error (Ir_os.io_error ~file ~message:"string contains NUL bytes" Unix.EINVAL));
  file

let update key value =
  let key = c_string key in
  Ir_environment.update key (Option.map c_string value);
  unit

(* uid_t and gid_t are unsigned 32-bit values on the supported Unix hosts.
   Lean represents the optional IDs as objects, the group's ID as a raw word. *)
let id n = n land 0xffff_ffff

let boxed_word n = box_uint64 (Int64.of_int n)

let user () =
  let p = passwd () in
  let some = Ir_os.some in
  obj 0 [|of_string p.pw_name; some (boxed_word (id p.pw_uid)); some (boxed_word (id p.pw_gid));
          some (of_string p.pw_shell); some (of_string p.pw_dir)|]

(* Lean 4.37 takes a Nat and rejects an id beyond uid_t before the
   lookup, rather than wrapping it to another group. *)
let group gid =
  let gid = to_z gid in
  if Z.sign gid < 0 || Z.gt gid (Z.of_string "0xffffffff") then
    raise (Ir_os.Lean_error (Ir_os.io_error ~message:"group id out of range" Unix.EINVAL));
  match Unix.getgrgid (Z.to_int gid) with
  | exception Not_found -> unit
  | g ->
      let fields = [|of_string g.gr_name; of_array (Array.map of_string g.gr_mem)|] in
      let scalar = Bytes.create 8 in
      Bytes.set_int64_le scalar 0 (Int64.of_int (id g.gr_gid));
      Ir_os.some (with_scalars 0 fields scalar)

(* The Windows database can be called directly on Unix. These two
   diagnostics are the Unix runtime's observable IO.Error values. *)
let windows_only message =
  obj 1 [|Ir_os.io_error ~message Unix.EINVAL|]

let resolve name : (context -> value list -> value option) option =
  let query f = Some (fun _ -> function
    | [] -> Some (Ir_os.result f)
    | _ -> None) in
  let unary f = Some (fun _ -> function
    | [x] -> Some (Ir_os.result (fun () -> f x))
    | _ -> None) in
  let binary f = Some (fun _ -> function
    | [x;y] -> Some (Ir_os.result (fun () -> f x y))
    | _ -> None) in
  match name with
  | "Std.Internal.UV.System.uptime" -> query (fun () -> boxed_word (uptime ()))
  | "Std.Internal.UV.System.getrusage" -> query (fun () -> with_scalars 0 [||] (usage ()))
  | "Std.Internal.UV.System.osGetPriority" ->
      unary (fun p -> boxed_word (get_priority (pid p)))
  | "Std.Internal.UV.System.osSetPriority" -> binary change_priority
  | "Std.Internal.UV.System.osGetPid" -> query (fun () -> boxed_word (Unix.getpid ()))
  | "Std.Internal.UV.System.osGetPpid" -> query (fun () -> boxed_word (Unix.getppid ()))
  | "Std.Internal.UV.System.hrtime" -> query (fun () -> boxed_word (Ir_os.mono_nanos ()))
  | "Std.Internal.UV.System.osUname" -> query (fun () -> obj 0 (Array.map of_string (uname ())))
  | "Std.Internal.UV.System.osGetHostname" -> query (fun () -> of_string (Unix.gethostname ()))
  | "Std.Internal.UV.System.osHomedir" -> query (fun () -> of_string (home ()))
  | "Std.Internal.UV.System.osTmpdir" -> query (fun () -> of_string (temp ()))
  | "Std.Internal.UV.System.osGetPasswd" -> query user
  | "Std.Internal.UV.System.osGetGroup" -> unary group
  | "Std.Internal.UV.System.osEnviron" -> query environment
  | "Std.Internal.UV.System.osUnsetenv" -> unary (fun key -> update key None)
  | "Std.Internal.UV.System.osSetenv" -> binary (fun key value -> update key (Some value))
  | "Std.Internal.UV.System.osGetenv" -> unary (fun k -> Ir_os.option (Ir_environment.get (to_string k)))
  | "Std.Time.Database.Windows.getNextTransition" when Sys.unix ->
      Some (fun _ -> function
        | [_;_;_] -> Some (windows_only "failed to get timezone, its windows only.")
        | _ -> None)
  | "Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt" when Sys.unix ->
      Some (fun _ -> function
        | [_] -> Some (windows_only "timezone retrieval is Windows-only")
        | _ -> None)
  | _ ->
      let string_arg f = unary (fun v -> f (c_string v)) in
      Ir_hardware.resolve ~query ~string_arg name
