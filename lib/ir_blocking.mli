(** Run a potentially blocking operation on the resolver pool. *)
val request : (unit -> Ir_value.value) -> Ir_value.value
val resolve : string -> (Ir_value.context -> Ir_value.value list -> Ir_value.value option) option
