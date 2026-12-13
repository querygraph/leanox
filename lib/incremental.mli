(** A resident, transactional native build. No certificates are accepted
    from callers or read from disk. Only the last successful build is kept. *)
type t

type stats = {
  files : int;
  parsed : int;
  commands : int;
  elaborated : int;
  declarations : int;
  checked : int;
  axioms : int;
}

type result = { env : Env.t; project : Project.t; stats : stats }

val create : jobs:int -> fuel:int -> ?root:string -> ?prelude:string ->
  ?includes:string list -> ?roots:string list -> ?no_axioms:bool -> string -> t
val check : ?validate_source:(inputs:string list -> Project.t -> unit) ->
  ?validate:(Project.t -> Env.t -> unit) -> t -> result
val reset : t -> unit
