(** Host failures belong to the top-level call which spawned the work. *)
type t
val run : (unit -> 'a) -> 'a
val caller : unit -> t
val check : t -> unit
val wait : t -> (unit -> bool) -> unit
val wake : t -> unit

(** Notify the caller. Return true when the worker should report the exception. *)
val failed : t -> exn -> bool
