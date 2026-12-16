open Ir_value

(** Mutexes and condition variables that suspend on Lean task cells. *)
val resolve : string -> (context -> value list -> value option) option

(** A nested call from the same task can reenter. Other tasks may
    suspend on the same worker while the owner is waiting. *)
type recursive
val recursive_mutex : unit -> recursive
val protect_recursive : recursive -> (unit -> 'a) -> 'a
