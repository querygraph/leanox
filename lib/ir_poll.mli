(** A single event domain waits on each poller. *)
type t
val create : unit -> t

(** Returns true if a new option took effect. *)
val enable : t -> measure:bool -> block_sigprof:bool -> bool
val idle_ns : t -> Z.t

(** Mask SIGPROF and measure the wait according to the current options.
    Restore the previous mask before returning or raising. *)
val wait : t -> (unit -> 'a) @ local -> 'a

val select : t -> Unix.file_descr list @ local -> Unix.file_descr list @ local -> float ->
  Unix.file_descr list * Unix.file_descr list * Unix.file_descr list
