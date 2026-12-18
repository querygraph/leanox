(* Compare public and full declarations and, when supplied, check the
   build's direct import list against the reference header. Return the
   number of full declarations, or raise Failure on the first difference.
   The theorem statement mode compares by name and skips proof body
   identity. Use it after checking both sets of proof bodies separately. *)
val check : ?imports:string list -> ?theorem_statements:bool -> string -> string -> int
