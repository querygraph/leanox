(** Persistent arrays shared between the IR interpreter and compiled code.
    The identity belongs to a single version. The cell and any buffer it
    owns stay internal, so shorter versions cannot change a reader's extent. *)
type ('a : value non_float) cell
type ('a : value non_float) t = private { cell : 'a cell; length : int; mutable id : int [@atomic] }

val empty : unit -> 'a t

(** Take ownership of the supplied array. *)
val of_array : 'a array -> 'a t

(** The reader must be immutable and safe to call from any domain. *)
val frozen : ?id:int -> int -> (int -> 'a) -> 'a t
val to_array : 'a t -> 'a array

(** The caller checks indices against the version's length. *)
val get : 'a t -> int -> 'a
val set : 'a t -> int -> 'a -> 'a t
val swap : 'a t -> int -> int -> 'a t
val push : 'a t -> 'a -> 'a t
val pop : 'a t -> 'a t
