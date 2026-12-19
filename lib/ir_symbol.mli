(* Interned function names: equal names give the same symbol, numbered
   densely from 0. *)
type t = private { name : string; id : int }
val intern : string -> t
(* The name numbered so; "?" for no symbol. *)
val name : int -> string
