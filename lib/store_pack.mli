val of_env : Env.t -> Store.t

(* Child links have stable, unique ids within a single acyclic graph.
   [last_id] sizes a dense prefix. Other ids remain valid. *)
val of_graph : edition:Edition.t -> last_id:int -> node:(int -> int Term.shape) -> int Env.declaration iarray -> Store.t

module Triples : Hashtbl.S with type key = int * int * int
module Int_lists : Hashtbl.S with type key = int list
module Strings : Hashtbl.S with type key = string

(* The tables a store is written into, for a reader that writes terms
   itself, in an order where every child precedes its parent. *)
type builder = {
  params : int Strings.t; param_names : string Dynarray.t;
  levels : Store.buffer; level_ids : int Triples.t;
  lists : int array Dynarray.t; list_ids : int Int_lists.t;
  nats : Z.t Dynarray.t; strs : string Dynarray.t;
  nodes : Ints.t; latest : Ints.t; mutable terms : int;
}
val builder : unit -> builder
val level : builder -> Level.t -> int
val level_list : builder -> Level.t list -> int
(* A list of levels already interned. *)
val level_list_of_ids : builder -> int list -> int
val nat : builder -> Z.t -> int
val str : builder -> string -> int

(* Write a term at the next id, with its latest line; return the id. *)
val write : builder -> int -> int -> int -> int -> int -> int -> int

(* Constants by name; fails on a repeated name. *)
val constants : 'e Env.declaration iarray -> (string,int) Hashtbl.t

(* The constants whose declaration a literal of a kind waits for. *)
val literal_names : int -> string list

(* The line of a constant, and of a literal of a kind, for latest lines. *)
val lines : (string,int) Hashtbl.t -> 'e Env.declaration iarray -> (int -> int) * (int -> int)

(* The store, every declaration's terms written: [term] gives the id
   of one of its terms. *)
val finish : ?jobs:int -> edition:Edition.t -> builder -> (string,int) Hashtbl.t -> term:('e -> int) -> 'e Env.declaration iarray -> Store.t
