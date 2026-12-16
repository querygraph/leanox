include module type of Ir_decl

(** An indexed declaration. All readers share the first successful decode. *)
type entry : value mod non_float
val id : entry -> string
val owner : entry -> string
val decode : entry -> decl

(** Symbols point to their Lean definitions. Initializers are in declaration
    order, with an optional function that produces the declaration's value. *)
type t = {
  path : string;
  module_name : string;
  package : string option;
  decls : entry iarray;
  exports : (string * string) list;
  imports : string list;
  inits : (string * string option) list;
}

(** Unrooted scans include separate companions only. *)
val companions : string list -> string list

(** Resolve each root and import in directory order, preferring a separate
    companion within each directory. *)
val closure : jobs:int -> dirs:string list -> string list -> t iarray

(** Read an explicit .ir pair or the embedded IR of a non-module .olean. *)
val load : ?dirs:string list -> string -> t * Module_header.import list
val decoded : t -> decl iarray
val entries : string -> (string * int) list

(** Visit imports before their users, marking each module in [started]
    before descent. The caller owns or serializes access to [started]. *)
val iter_initializers :
  modules:(string,t) Hashtbl.t -> started:(string,unit) Hashtbl.t ->
  string -> (decl:string -> action:string -> stores:bool -> unit) -> unit

val initializer_module : (string, t) Hashtbl.t -> string list -> string option
