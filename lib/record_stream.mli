(** A single pass over an export. *)
type t

val channel : in_channel -> t
val string : string -> t

(** A file of [size] bytes, which every worker reads: [read data pos len at]
    puts the [len] bytes from place [at] of the file into [data] at [pos],
    or fails. *)
val file : size:int -> (bytes -> int -> int -> int -> unit) -> t

(** Target bytes per block. A record may be arbitrarily longer. *)
val block_size : int

(** Decode blocks in parallel. Deliver records on the caller's domain
    in source order, with line numbers starting at one. *)
val iter : jobs:int -> t -> (int -> Record.t -> unit) -> unit

(** Decode blocks in parallel, each into a state of its own made by
    [state], and consume the states on the caller's domain in source
    order. [prepare] may assign output ranges before dispatch using the
    block count and the block and state at each index. While a batch
    is consumed, workers decode the next batch
    into the other set of states. [joined] sees each decoded batch, in
    order, before the next batch starts. [aside] runs once on some
    domain beside the decoding of each batch, and so beside the
    consuming of the batch before it. *)
val pipeline :
  ?prepare:(int -> (int -> Record.block * 's) -> unit) ->
  ?joined:('s iarray -> unit) -> ?aside:(unit -> unit) -> jobs:int -> t -> state:(unit -> 's) -> decode:(Record.block -> 's -> 's)
  -> consume:('s -> unit) -> unit
