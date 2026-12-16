(** A single pass over an export. Only the coordinator reads the source. *)
type t

val channel : in_channel -> t
val string : string -> t

(** Target bytes per block. A record may be arbitrarily longer. *)
val block_size : int

(** Decode blocks in parallel. Deliver records on the caller's domain
    in source order, with line numbers starting at one. *)
val iter : jobs:int -> t -> (int -> Record.t -> unit) -> unit
