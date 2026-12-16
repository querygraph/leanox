include module type of Ir_decl

(** An indexed declaration. All readers share the first successful decode. *)
type entry
val id : entry -> string
val owner : entry -> string
val decode : entry -> decl

(** Symbols point to their Lean definitions. Initializers are in declaration
    order, with an optional function that produces the declaration's value. *)
type t = {
  path : string;
  module_name : string;
  decls : entry iarray;
  exports : (string * string) list;
  imports : string list;
  inits : (string * string option) list;
}

val companions : string list -> string list
val load : ?dirs:string list -> string -> t * Module_header.import list
val decoded : t -> decl iarray
val entries : string -> (string * int) list
