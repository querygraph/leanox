open Ir_value

(** Mutexes and condition variables that suspend on Lean task cells. *)
val resolve : string -> (context -> value list -> value option) option
