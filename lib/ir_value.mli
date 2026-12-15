(* Values of the Lean runtime: see ir_value.ml. *)
type foreign = ..
(* A Lean value. Abstract: only this module knows how values are laid
   out, so the representation can change here alone (GOAL.md, redesign). *)
type value : value non_float
(* A loaded part of a compacted region, and the parts its pointers reach. *)
and region = { part : Compact.part; deps : region list; }
(* A closure's function: compiled, or supplied by the host. *)
and target = Named of string | Host of (value list -> value)
and varray = value Varray.t
(* An object of a compacted region, read where it lies. *)
and packed
type context = {
  apply : value -> value list -> value;
  call : string -> value list -> value;
  local : unit -> context;
  initialize : string -> bool;
  decl : string -> Ir.decl option;
  compiled_in : string -> string option;
  define : Ir.decl -> unit;
  set_initialized : string -> value -> unit;
}
val fail : ('a, unit, string, 'b) format4 -> 'a
val kind : value -> string
module Region :
  sig
    val max_ctor : int
    val child : region -> int -> value
    val pointer : region -> int64 -> value
    val tag : packed -> int
    val address : packed -> int
    val shape : packed -> int * int
    val field : packed -> int -> value
    val scalars : packed -> bytes * int * int
    val sized : packed -> int -> int -> int
  end
module Varray = Varray
val unit : value
val of_z : Z.t -> value
val of_int : int -> value
val of_bool : bool -> value
val is_num : value -> bool
val to_z : value -> Z.t
val to_int : value -> int
val to_bool : value -> bool
val small : string -> value -> int
val of_float : float -> value
val to_float : value -> float
val of_string : string -> value
val is_string : value -> bool
val to_string : value -> string
val of_bytes : string -> value
val to_bytes : value -> string
val of_varray : varray -> value
val is_array : value -> bool
val to_varray : value -> varray
val of_array : value array -> value
val to_array : value -> value array
val closure : target -> int -> value list -> value
val to_closure : value -> target * int * value list
val of_ref : value -> value
val ref_get : value -> value
val ref_set : value -> value -> unit
val of_thunk : value Lazy.t -> value
val force : value -> value
val of_foreign : foreign -> value
val to_foreign : value -> foreign
val obj : int -> value array -> value
val with_scalars : int -> value array -> Bytes.t -> value
val same : value -> value -> bool
val view : value -> value
val is_ctor : value -> bool
val tag : value -> int
val nfields : value -> int
val field : value -> int -> value
val leaf : value -> value
val field_of : value -> int -> value
val fields : value -> value array
val set_field : value -> int -> value -> unit
val set_tag : value -> int -> unit
val scalars_of : value -> Bytes.t * int * int
val u64_of : value -> int -> int64
val u8_of : value -> int -> int
val bytes_of : Ir.ty -> int
val read_scalar : bytes -> int -> int -> int -> Ir.ty -> value
val scalar : value -> int -> Ir.ty -> value
val set_scalar : value -> int -> Ir.ty -> value -> unit
val list_of : string -> value -> value list
val to_list : value list -> value
val of_option : value option -> value
val to_option : value -> value option
type view =
    Number of Z.t
  | Floating of float
  | String of string
  | Elements of varray
  | Byte_array of string
  | Constructor
  | Function of target
  | Reference
  | Suspension of value Lazy.t
  | Opaque of foreign
val classify : value -> view
val identities : int Atomic.t
val fresh_address : unit -> int
module Leaves :
  sig
    type key = value
    type !'a t
    val create : int -> 'a t
    val clear : 'a t -> unit
    val reset : 'a t -> unit
    val copy : 'a t -> 'a t
    val add : 'a t -> key -> 'a -> unit
    val remove : 'a t -> key -> unit
    val find : 'a t -> key -> 'a
    val find_opt : 'a t -> key -> 'a option
    val find_all : 'a t -> key -> 'a list
    val replace : 'a t -> key -> 'a -> unit
    val mem : 'a t -> key -> bool
    val length : 'a t -> int
    val stats : 'a t -> Hashtbl.statistics
    val add_seq : 'a t -> (key * 'a) Seq.t -> unit
    val replace_seq : 'a t -> (key * 'a) Seq.t -> unit
    val of_seq : (key * 'a) Seq.t -> 'a t
    val clean : 'a t -> unit
    val stats_alive : 'a t -> Hashtbl.statistics
  end
val leaves : int Leaves.t
val leaves_lock : Mutex.t
val address : Leaves.key -> int
val shallow_equal : Leaves.key -> Leaves.key -> bool
val shallow_hash : Leaves.key -> int
