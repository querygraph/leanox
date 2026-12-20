(** The link of a closure of IR modules, kept in a file between runs
    (see ir_link.ml for what makes a file valid). *)

(** [Ir.closure], from the cache in [Cache_io.directory] when it is
    valid for these roots, search path and files; else linked from the
    files and recorded. *)
val closure : jobs:int -> dirs:string list -> string list -> Ir.t iarray

(** The cache file's name for these roots and search path, and reading
    it: the modules, else why it is not valid. *)
val file_name : string list -> string list -> string
val read : jobs:int -> string -> string list -> string list -> (Ir.t iarray, string) result
