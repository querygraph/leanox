type t
val read : jobs:int -> in_channel -> t
(* A file is read in one pass into the store, terms in file order,
   unless one of its terms cannot be written before a declaration
   reaches it; then, or with [~direct:false], through the graph. *)
val file : ?direct:bool -> jobs:int -> string -> t
val store : t -> Store.t

(* A private memo per worker for the declarations requiring syntax.
   Only for a file read with [~direct:false]. *)
val syntax : t -> Env.t * (int -> Env.decl)
