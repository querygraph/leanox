(* A shadow-stack profile of compiled Lean functions (see ir_prof.ml).
   Called only by a runner generated with LEANOX_AOT_PROFILE=1. *)
val enter : int -> int
val leave : int -> unit
(* Take the current fiber's frames off this domain's stack; the result
   puts them back when the fiber resumes. *)
val suspend : unit -> unit -> unit
(* Run f as a wait that no frame is charged for. *)
val blocked : (unit -> 'a) -> 'a
(* Start sampling; the report goes to stderr at exit. *)
val start : unit -> unit
