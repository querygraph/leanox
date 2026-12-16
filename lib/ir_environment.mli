val get : string -> string option
val first : string list -> string option
val entries : unit -> string array
val update : string -> string option -> unit
val spawn : inherit_env:bool -> changes:Ir_value.value list -> string -> string array ->
  string option -> Unix.file_descr array -> bool -> int
