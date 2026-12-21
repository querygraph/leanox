(** A single pass over an export. Only the coordinator reads the source. *)
type t

val channel : in_channel -> t
val string : string -> t

(** Target bytes per block. A record may be arbitrarily longer. *)
val block_size : int

(** Decode blocks in parallel. Deliver records on the caller's domain
    in source order, with line numbers starting at one. *)
val iter : jobs:int -> t -> (int -> Record.t -> unit) -> unit

(** Decode blocks in parallel, each into a state of its own made by
    [state], and consume the states on the caller's domain in source
    order. While a batch is consumed, workers decode the next batch
    into the other set of states. [joined] sees each decoded batch, in
    order, before the next batch starts. [aside] runs once on some
    domain beside the decoding of each batch, and so beside the
    consuming of the batch before it. *)
val pipeline : ?joined:('s iarray -> unit) -> ?aside:(unit -> unit) -> jobs:int -> t -> state:(unit -> 's) -> decode:(Record.block -> 's -> 's)
  -> consume:('s -> unit) -> unit
