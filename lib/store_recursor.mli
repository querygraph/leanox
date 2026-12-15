(** Check the shape of all recursors at the first recursor of a block.
    The caller checks every signature and rule with [Nbe.check_recursor]
    regardless of which representation the shape check needs. *)
val needs_syntax : Store.t -> int array -> bool
val check : Nbe.worker -> fuel:int -> int -> unit
