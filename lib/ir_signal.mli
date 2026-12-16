(** Unix subscriptions share the event loop and process signal dispositions. *)
type t
val create : int -> bool -> t
val next : t -> Ir_task.promise
val stop : t -> unit
val cancel : t -> unit
val listening : unit -> bool
val resolve : string -> (Ir_value.context -> Ir_value.value list -> Ir_value.value option) option
