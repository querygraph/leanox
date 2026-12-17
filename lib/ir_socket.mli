(** A nonblocking descriptor closed on collection or by [close]. Keep the
    owner alive through every syscall or queued retry that uses [fd]. *)
type t
val create : Unix.file_descr -> (Unix.file_descr -> unit) -> t
val open_for : Unix.socket_type -> Unix.sockaddr -> (Unix.file_descr -> unit) -> t
val fd : t -> Unix.file_descr
val listen : t -> int -> unit

(** Close the descriptor on the event loop domain, after any poll that
    may still hold it. Withdraw its watchers first. *)
val close : t -> unit
