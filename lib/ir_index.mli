(** Read-only declaration index. Repeated specializations resolve to the
    first occurrence in link order. *)
type t
val build : Ir.t iarray -> t
val find_opt : t -> string -> Ir.entry option
val mem : t -> string -> bool
