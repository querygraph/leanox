(** One-shot operations on the shared event domain. Callbacks never
    run under the queue lock. Cancellation can race with dispatch. *)
type alarm

val configure : measure:bool -> block_sigprof:bool -> unit

(** Absolute monotonic times in nanoseconds. *)
val now : unit -> Z.t
val deadline : alarm -> Z.t
val at : Z.t -> (alarm -> unit) -> alarm
val disarm : alarm -> unit

val watch_read : Unix.file_descr -> (unit -> unit) -> unit
val watch_write : Unix.file_descr -> (unit -> unit) -> unit
val cancel_read : Unix.file_descr -> unit
