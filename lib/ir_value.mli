(* Values of the Lean runtime: see ir_value.ml. *)
type foreign = ..
(* A Lean value. Abstract: only this module knows how values are laid
   out, so the representation can change here alone (GOAL.md, redesign). *)
type value : value non_float
(* A loaded part of a compacted region, and the parts its pointers reach. *)
and region = private { part : Compact.part; deps : region list; identity_base : int }
(* A closure's function: compiled, or supplied by the host. *)
and target = Named of Ir_symbol.t | Host of (value list -> value)
and varray = value Varray.t
type context = {
  apply : value -> value list -> value;
  call : string -> value list -> value;
  local : unit -> context;
  initialize : [ `Plugin of string | `Symbol of string list ] -> bool;
  decl : string -> Ir.decl option;
  compiled_in : string -> string option;
  define : Ir.decl -> unit;
  initialized : string -> value option;
  set_initialized : string -> value -> unit;
}
val fail : ('a, unit, string, 'b) format4 -> 'a
val kind : value -> string
module Region : sig
  val create : Compact.part -> region list -> region
  val pointer : region -> int64 -> value
  (** Reading in place, for comparisons that walk whole graphs
      (Ir_expr_compare): a compacted object is its region and offset,
      and no view is made. Readers raise Not_in_place for what they do
      not read. *)
  exception Not_in_place
  val tag : region -> int -> int
  (** The identity every view of the object has (see [same]). *)
  val address : region -> int -> int
  val data_word : region -> int -> int64
  val scalar_byte : region -> int -> int -> int
  (** The object field i points to; Not_in_place for a scalar. *)
  val child_region : region -> int -> int -> region
  val child_at : region -> int -> int -> int
  (** Constructors with equal tags, fields and scalar bytes, and strings
      with equal bytes, all the way down. *)
  val graph_equal : region -> int -> region -> int -> bool
  (** Field i of one object and field j of another, scalars included. *)
  val field_equal : region -> int -> int -> region -> int -> int -> bool
  val view : region -> int -> value
end
(** A compacted value's region (else Null) and offset. *)
val in_place : value -> region or_null
val in_place_at : value -> int
module Varray = Varray
val unit : value
val of_z : Z.t -> value
val of_int : int -> value
val of_uint64 : int64 -> value
val to_uint64 : value -> int64
val of_bool : bool -> value
val is_num : value -> bool
val to_z : value -> Z.t
val to_int : value -> int
module Integer : sig
  val of_z : Z.t -> value
  val to_z : value -> Z.t
  val accepts : value -> bool
end
val is_scalar : value -> bool
val pointer : value -> value
val pointer_word : value -> int64_u
val to_bool : value -> bool
val small : string -> value -> int
val of_float : float -> value
val to_float : value -> float
val of_string : string -> value
val is_string : value -> bool
val to_string : value -> string
(** [append_string v s]: the string [v] followed by [s], in amortized
    time proportional to [s] when strings are built by appending. *)
val append_string : value -> string -> value
val of_byte_vector : Byte_vector.t -> value
val to_byte_vector : value -> Byte_vector.t
val of_bytes : string -> value
val to_bytes : value -> string
val of_varray : varray -> value
val is_array : value -> bool
val to_varray : value -> varray
val of_array : value array -> value
val to_array : value -> value array
val closure_of_iarray : target -> int -> value iarray -> value
val closure_parts : value -> target * int * value iarray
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

(** Build fields directly in the constructor with a zeroed scalar area. *)
val map_ctor : int -> 'a array -> words:int -> ('a -> value) -> value
(* A value as the block it is, for constructors that compiled code
   allocates as variants of Ctor_shapes. *)
external to_obj : value -> Obj.t = "%identity"
external of_obj : Obj.t -> value = "%identity"

val with_scalars : int -> value array -> Bytes.t -> value
val same : value -> value -> bool
val view : value -> value
(* Frozen images (Ir_image): values carrying the slots of the image host
   kinds, which image host blocks copy. *)
val image_array_proto : Obj.t
val image_nat_proto : Obj.t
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
(* The primitives between int64 and its unboxed form; a box made and
   consumed in one function is never allocated. *)
external unbox64 : int64 -> int64_u = "%unbox_int64"
external box64 : int64_u -> int64 = "%box_int64"
val u64_of : value -> int -> int64_u
val u8_of : value -> int -> int
val needs_box : Ir.ty -> bool
val box_uint64 : int64 -> value
(** A UInt64 or USize scalar field at a byte offset, as bits, and its update. *)
val word : value -> int -> int64_u
val set_word : value -> int -> int64 -> unit
val box : Ir.ty -> value -> value
val unbox : Ir.ty -> value -> value
val bytes_of : Ir.ty -> int
val scalar : value -> int -> Ir.ty -> value
val set_scalar : value -> int -> Ir.ty -> value -> unit
(* A UInt8 field, as scalar and set_scalar with that type, without
   their dispatch on it. *)
val scalar_u8 : value -> int -> value
val set_u8 : value -> int -> value -> unit
val list_of : string -> value -> value list
val to_list : value list -> value
val of_option : value option -> value
val to_option : value -> value option
type view =
    Number of Z.t
  | Bignum of Z.t
  | Floating of float
  | String of string
  | Elements of varray
  | Byte_array of string
  | Constructor
  | Function of target
  | Reference
  | Suspension
  | Opaque of foreign
val classify : value -> view
val address : value -> int
(* address a = address b, without giving either an identity. *)
val same_address : value -> value -> bool
(* Tables keyed by [address], alone or paired with another int. *)
module Addresses : Hashtbl.S with type key = int
module Address_pairs : Hashtbl.S with type key = int * int
(* ShareCommon.shareCommon': a maximally shared fresh copy, as Lean's. *)
val share_common : value -> value
val shallow_equal : value -> value -> bool
val shallow_hash : value -> int
(* Exact fast paths of primitives for immediates; see ir_value.ml. *)
module Fast : sig
  val add : (value -> value -> value) -> value -> value -> value
  val nat_sub : (value -> value -> value) -> value -> value -> value
  val word_sub : (value -> value -> value) -> value -> value -> value
  val logand : (value -> value -> value) -> value -> value -> value
  val logor : (value -> value -> value) -> value -> value -> value
  val logxor : (value -> value -> value) -> value -> value -> value
  val shift_right64 : (value -> value -> value) -> value -> value -> value
  val eq : (value -> value -> value) -> value -> value -> value
  val lt : (value -> value -> value) -> value -> value -> value
  val le : (value -> value -> value) -> value -> value -> value
  (* The same tests as an OxCaml bool, for a branch on the result. *)
  val eq_b : (value -> value -> value) -> value -> value -> bool
  val lt_b : (value -> value -> value) -> value -> value -> bool
  val le_b : (value -> value -> value) -> value -> value -> bool
  val same64 : (value -> value) -> value -> value
  val div : (value -> value -> value) -> value -> value -> value
  val rem : (value -> value -> value) -> value -> value -> value
  val shift_right : (value -> value -> value) -> value -> value -> value
  val array_size : (value -> value) -> value -> value
  val array_get : (value -> value -> value) -> value -> value -> value
  val array_get_or : (value -> value -> value -> value) -> value -> value -> value -> value
  (* The fast path of a primitive, by its function name above. *)
  type t =
    | Ternary of string * ((value -> value -> value -> value) -> value -> value -> value -> value)
    | Binary of string * ((value -> value -> value) -> value -> value -> value)
    | Unary of string * ((value -> value) -> value -> value)
  val of_primitive : string -> t option
end

