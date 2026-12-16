(* Fresh jobs run on any worker. A suspended computation resumes only
   on its original worker, with the deep handler it captured. *)
type worker
type job = unit -> unit

val size : int
val inside : unit -> bool
val idle : unit -> bool
(* Start the singleton pool on first use. All callers use the same
   handler for fresh jobs and the same dropped-promise collector. *)
val start : fiber:(worker -> job -> unit) -> on_idle:(unit -> unit) -> unit
val submit : job -> unit
val resume : worker -> job -> unit
