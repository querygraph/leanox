(** Resolve Std.Internal.UV.UDP.Socket operations on the shared event loop. *)
val resolve : string -> (Ir_value.context -> Ir_value.value list -> Ir_value.value option) option
