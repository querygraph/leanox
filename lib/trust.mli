(** Check one library and take the others on trust. *)

type t

(** Which declarations of the closure of [root], a canonical path, are
    trusted: those of the libraries in [dirs] other than its own. *)
val plan : dirs:string list -> string -> Store.t -> t

(** By constant. *)
val trusted : t -> int -> bool

val declarations : t -> int

(** Print every library trusted, by directory and module. *)
val report : t -> unit
