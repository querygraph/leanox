(** Parallel assignment for one IR join point. *)
type t

(** [plan ~base args] assigns [args.(i)] to slot [base+i]. *)
val plan : base:int -> Ir.arg array -> t

(** All sources refer to the frame as it was before the jump. *)
val apply : Ir_value.value array -> t -> unit
