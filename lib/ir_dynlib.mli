type plugins
val empty : plugins
val plugins : linked:(string -> bool) -> (string * string * string) list -> plugins
val resolve : plugins -> string -> (Ir_value.context -> Ir_value.value list -> Ir_value.value option) option
