type t
val read : jobs:int -> in_channel -> t
val file : jobs:int -> string -> t
val store : t -> Store.t

(* A private memo per worker for the declarations requiring syntax. *)
val syntax : t -> Env.t * (int -> Env.decl)
