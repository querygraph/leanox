(* Compare public and full declarations and, when supplied, check the
   build's direct import list against the reference header. Return the
   number of full declarations, or raise Failure on the first difference. *)
val check : ?imports:string list -> string -> string -> int
