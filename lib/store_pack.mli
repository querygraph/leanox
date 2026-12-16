val of_env : Env.t -> Store.t

(* Child links have stable, unique ids within a single acyclic graph.
   [last_id] sizes a dense prefix. Other ids remain valid. *)
val of_graph : last_id:int -> node:(int -> int Term.shape) -> int Env.declaration iarray -> Store.t
