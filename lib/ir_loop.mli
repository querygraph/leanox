(** One-shot operations on the shared event domain. Callbacks never
    run under the queue lock. Cancellation can race with dispatch. *)
type alarm

(** Pair one activation per active handle or in-flight request with
    deactivation before publishing its completion or cancellation. *)
val activate : unit -> unit
val deactivate : unit -> unit
val alive : unit -> bool

val configure : measure:bool -> block_sigprof:bool -> unit

(** Absolute monotonic times in nanoseconds. *)
val now : unit -> Z.t
val deadline : alarm -> Z.t
val at : ?replace:alarm -> Z.t -> (alarm -> unit) -> alarm
val disarm : alarm -> unit

val watch_read : Unix.file_descr -> (unit -> unit) -> unit
val watch_write : Unix.file_descr -> (unit -> unit) -> unit
val cancel_read : Unix.file_descr -> unit

(* Withdraw the write watchers of a descriptor, returning them to run. *)
val take_writes : Unix.file_descr -> (unit -> unit) list
