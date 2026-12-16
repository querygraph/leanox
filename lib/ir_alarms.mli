(** Stable deadline order. A key belongs to the queue that issued it. *)
type alarm
type t
val create : unit -> t
val deadline : alarm -> Z.t
val first : t -> alarm option

(** The flag requests a wakeup when the first deadline moved earlier. *)
val schedule : t -> ?replace:alarm -> Z.t -> (alarm -> unit) -> alarm * bool
val remove : t -> alarm -> unit
val due : t -> Z.t -> alarm list
val fire : alarm -> unit
