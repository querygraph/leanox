(* Only this module borrows the native handle across domains. The mutex
   protects ordinary calls. A search owns the handle until it finishes,
   leaving the mutex free for state queries and interruption. *)
[@@@alert "-unsafe_multidomain"]

type handle
external create : unit -> handle = "ox_sat_create"
external state : handle -> int = "ox_sat_state"
external read_status : handle -> int = "ox_sat_status"
external search : handle -> bool -> int -> int = "ox_sat_solve"
external cancel : handle -> bool -> unit = "ox_sat_cancel"
external terminate : handle -> unit = "ox_sat_terminate"
external signature : unit -> string = "ox_sat_signature"
external add : handle -> int -> unit = "ox_sat_add"
external assume : handle -> int -> unit = "ox_sat_assume"
external constrain : handle -> int -> unit = "ox_sat_constrain"
external resize : handle -> int -> unit = "ox_sat_resize"
external search_until : handle -> (unit -> bool) -> int = "ox_sat_solve_until"
external optimize : handle -> int -> unit = "ox_sat_optimize"
external freeze : handle -> int -> unit = "ox_sat_freeze"
external melt : handle -> int -> unit = "ox_sat_melt"
external phase : handle -> int -> unit = "ox_sat_phase"
external unphase : handle -> int -> unit = "ox_sat_unphase"
external value : handle -> int -> int = "ox_sat_val"
external flip : handle -> int -> bool = "ox_sat_flip"
external flippable : handle -> int -> bool = "ox_sat_flippable"
external failed : handle -> int -> bool = "ox_sat_failed"
external frozen : handle -> int -> bool = "ox_sat_frozen"
external fixed : handle -> int -> int = "ox_sat_fixed"
external vars : handle -> int = "ox_sat_vars"
external inconsistent : handle -> bool = "ox_sat_inconsistent"
external constraint_failed : handle -> bool = "ox_sat_constraint_failed"
external lookahead : handle -> int = "ox_sat_lookahead"
external active : handle -> int = "ox_sat_active"
external redundant : handle -> int64 = "ox_sat_redundant"
external irredundant : handle -> int64 = "ox_sat_irredundant"
external reset_assumptions : handle -> unit = "ox_sat_reset_assumptions"
external reset_constraint : handle -> unit = "ox_sat_reset_constraint"
external conclude : handle -> unit = "ox_sat_conclude"
external statistics : handle -> unit = "ox_sat_statistics"
external resources : handle -> unit = "ox_sat_resources"
external usage : unit -> unit = "ox_sat_usage"
external configurations : unit -> unit = "ox_sat_configurations"
external get : handle -> string -> int = "ox_sat_get"
external set : handle -> string -> int -> bool = "ox_sat_set"
external limit : handle -> string -> int -> bool = "ox_sat_limit"
external set_long_option : handle -> string -> bool = "ox_sat_set_long_option"
external configure : handle -> string -> bool = "ox_sat_configure"
external valid_limit : handle -> string -> bool = "ox_sat_is_valid_limit"
external valid_option : string -> bool = "ox_sat_is_valid_option"
external preprocessing_option : string -> bool = "ox_sat_is_preprocessing_option"
external valid_long_option : string -> bool = "ox_sat_is_valid_long_option"
external valid_configuration : string -> bool = "ox_sat_is_valid_configuration"

type t = { handle : handle; lock : Mutex.t; mutable searching : bool }

let make () = { handle = create (); lock = Mutex.create (); searching = false }

(* IPASIR state masks in cadical.hpp. Violating the API contract can abort
   the process. Check under the same lock as the call. *)
let configuring = 2
let solving = 16
let satisfied = 32
let unsatisfied = 64
(* CaDiCaL 3: an interrupted search leaves the solver inconclusive. *)
let inconclusive = 256
let ready = configuring lor 4 lor satisfied lor unsatisfied lor inconclusive
let valid = ready lor 8

let current s = if s.searching then solving else state s.handle
let inspect s = Mutex.protect s.lock (fun () -> current s)
let status s = Mutex.protect s.lock (fun () -> if s.searching then 0 else read_status s.handle)

let use ?(allowed=valid) s f =
  Mutex.protect s.lock (fun () ->
    let phase = current s in
    if phase land allowed = 0 then Ir_value.fail "invalid CaDiCaL solver state %d" phase;
    f s.handle)

(* Solver::set permits the output options to change after configuration. *)
let set_option s key value =
  let allowed = match key with
    | "log" | "quiet" | "report" | "verbose" -> valid
    | _ -> configuring in
  use ~allowed s (fun h -> set h key value)

let interrupt s =
  Mutex.protect s.lock (fun () ->
    if s.searching then cancel s.handle true else terminate s.handle)

let solve ?rounds s =
  use ~allowed:ready s (fun _ -> s.searching <- true);
  Fun.protect (fun () -> search s.handle (Option.is_some rounds) (Option.value rounds ~default:0))
    ~finally:(fun () -> Mutex.protect s.lock (fun () ->
      cancel s.handle false;
      s.searching <- false))

(* Lean's solveWithTerminator: CaDiCaL polls the terminator on the
   solving thread, which re-enters the runtime to ask [stop]. *)
let solve_until s stop =
  use ~allowed:ready s (fun _ -> s.searching <- true);
  Fun.protect (fun () -> search_until s.handle stop)
    ~finally:(fun () -> Mutex.protect s.lock (fun () ->
      cancel s.handle false;
      s.searching <- false))
