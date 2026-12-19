(** Persistent Lean byte arrays. Reads never expose spare capacity. *)
type t
val of_string : string -> t
val to_string : t -> string
val length : t -> int
val get : t -> int -> char
val push : t -> char -> t

(** [append v s] is [v] followed by the bytes of [s]. *)
val append : t -> string -> t
