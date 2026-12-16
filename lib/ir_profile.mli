open Ir_value

val mono_nanos : unit -> int
val elapsed : float -> string
val run : (context -> string -> unit) -> context -> value list -> value
val display : unit -> unit

(** Detach the current action and return the restore function for its continuation. *)
val suspend : unit -> unit -> unit
