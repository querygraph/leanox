(* One traversal owns the table. Add only keys known to be absent. *)
type 'a t
val create : unit -> 'a t
val find : 'a t -> #(int * int) -> 'a or_null
val mem : 'a t -> #(int * int) -> bool
val add : 'a t -> #(int * int) -> 'a -> unit
