(** A task starts at most once. A promise can finish without starting. *)
type phase = Waiting | Running
type 'a observers
type 'a state = private Pending of phase * 'a observers | Finished of 'a
type 'a t

val create : unit -> 'a t
val read : 'a t -> 'a state
val pending : 'a t -> bool
val start : 'a t -> unit

(** First publication wins. Run previously registered callbacks in FIFO order.
    [try_fill] returns true only to the winning publisher. *)
val try_fill : 'a t -> 'a -> bool
val fill : 'a t -> 'a -> unit
val on_fill : 'a t -> ('a -> unit) -> unit
