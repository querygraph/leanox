(** Worker-local direct-mapped caches of nonnegative 31-bit integers.
    A slot belongs to the cache and key that produced it. Pass it to
    both [find_at] and [add_at] to hash just once on a miss. *)

type t
type slot

val create : int -> t
val clear : t -> unit
val slot : t -> int -> int -> int -> slot
val find_at : t -> slot -> int -> int -> int -> int
val add_at : t -> slot -> int -> int -> int -> int -> unit
val find : t -> int -> int -> int -> int
val add : t -> int -> int -> int -> int -> unit

(** Two keys and two results. A miss returns [#(-1,-1)]. *)
module Pair : sig
  type t
  type slot

  val create : int -> t
  val clear : t -> unit
  val slot : t -> int -> int -> slot
  val find_at : t -> slot -> int -> int -> #(int * int)
  val add_at : t -> slot -> int -> int -> #(int * int) -> unit
end
