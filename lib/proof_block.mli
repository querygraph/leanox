(** The proof section of the store cache. File positions and sizes are
    in bytes. The index is part of the marshalled cache metadata. *)
type index

(** Write the selected proofs in parallel. Return the index and the
    first byte past the blocks. *)
val write : jobs:int -> Unix.file_descr -> at:int -> Store.t -> index * int

(** Reject an inconsistent index before installing the decoder. *)
val validate : bytes:int -> files:int -> index -> Store.proof array -> Store.decl array -> unit

(** The [decode] of a store whose blocks these are, or of one that
    extends it: read one proof into the caller's arena. Safe on
    concurrent domains. *)
val reader : Unix.file_descr -> at:int -> index -> Store.t ->
  Store.t -> Store.arena -> Store.proof -> int
