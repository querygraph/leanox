(* Compare public and full declarations. Return the number of full
   declarations, or raise Failure with the first differing field. *)
val check : string -> string -> int
