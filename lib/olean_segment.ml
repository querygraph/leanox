(* A segment belongs to one module and one domain during loading.
   Constant and parameter names already have global ids. The remaining
   ids are local until assembly in Olean_store. *)
open Compact
open Olean_decode
module S = Store

open Olean_expr

type entry = {
  id : int;
  owner : int;                (* module index *)
  internal : bool;
  safety : safety;
  params : int array;
  ty : int;
  kind : S.kind;              (* term ids are local to the owner until assembly *)
  all : int array;
  mutable deps : int array;
}

(* Once the segments have been placed, each base array has one
   extra entry giving the total size. *)
type layout = {
  node_base : int array;
  proof_base : int array;
  nodes : Ints.t;
  levels : int array;
  lists : int array array;
  nats : Z.t array;
  strs : string array;
}

type segment = {
  nodes : S.buffer;
  levels : S.buffer;
  lists : int array Dynarray.t;
  nats : Z.t Dynarray.t;
  strs : string Dynarray.t;
  entries : entry array;
  proofs : (int * int) array;     (* by theorem of the module: its proof's object and size *)
  img : image;                    (* mapped while it has proofs *)
  terms_met : int array;          (* see Olean_walk *)
  consts_met : int array;
}

(* Names are numbered before any term is decoded, so a term refers to a
   constant by number whichever module declares it. A name that no module
   declares gets a number on first use, under the lock. *)
type names = {
  ids : (string,int) Hashtbl.t;
  declared : int;
  extra : (string,int) Hashtbl.t;
  extra_names : string Dynarray.t;
  params : (string,int) Hashtbl.t;
  param_names : string Dynarray.t;
  lock : Mutex.t;
}

let constant names s =
  match Hashtbl.find_opt names.ids s with
  | Some i -> i
  | None ->
      Mutex.protect names.lock (fun () ->
        match Hashtbl.find_opt names.extra s with
        | Some i -> i
        | None ->
            let i = names.declared + Dynarray.length names.extra_names in
            Hashtbl.add names.extra s i; Dynarray.add_last names.extra_names s; i)

let param names s =
  Mutex.protect names.lock (fun () ->
    match Hashtbl.find_opt names.params s with
    | Some i -> i
    | None ->
        let i = Dynarray.length names.param_names in
        Hashtbl.add names.params s i; Dynarray.add_last names.param_names s; i)

(* The constants a string literal stands for: the kernel reads one as
   [String.ofList] of a list of [Char.ofNat] applications. *)
let string_constants = ["String";"Char.ofNat";"String.ofList"]

(* The segment memo has three states per object. Zero is unseen.
   A positive entry is the decoded id plus one. A negative entry marks
   an expression seen only in one proof, so the segment decoder still
   sees a miss. Promotion replaces that marker with the decoded id. *)
module Memo = struct
  let mark_private memo slot proof =
    (* If a proof number exceeds the signed word, a second visit can
       conservatively promote it even within the same proof. *)
    Ints.set memo slot (max (Int32.to_int Int32.min_int) (-1 - proof))

  let shared_with memo slot proof =
    let entry = Ints.get memo slot in
    entry < 0 && entry <> -1 - proof
end

(* A module decoded into its segment, with segment-local ids. *)
type decoder = {
  src : source;
  names : names;
  o : objects;
  on : Olean_decode.names;          (* the module's names read so far *)
  memo : Ints.t;                    (* see Memo *)
  local_params : (string,int) Hashtbl.t;
  level_ids : (int * int * int,int) Hashtbl.t;
  list_ids : (int list,int) Hashtbl.t;
  seg_nodes : S.buffer;
  seg_levels : S.buffer;
  seg_lists : int array Dynarray.t;
  seg_nats : Z.t Dynarray.t;
  seg_strs : string Dynarray.t;
  seg_proofs : int Dynarray.t;      (* the objects of the module's theorems' proofs *)
  (* Seed the worker memo with every frozen term reached by a proof. *)
  shared_terms : int Dynarray.t;
}

(* Memo buffers are reused across modules. A domain takes a second
   buffer only when there are proofs to walk. *)
type pool = { lock : Mutex.t; mutable free : Ints.t list }
let take pool n =
  let b = Mutex.protect pool.lock (fun () ->
    match pool.free with b :: rest -> pool.free <- rest; b | [] -> Ints.make 0 0) in
  let b = if Ints.length b >= n then b else Ints.make (max n (2 * Ints.length b)) 0 in
  Bigarray.Array1.fill (Bigarray.Array1.sub b 0 n) 0l; b
let give pool b = Mutex.protect pool.lock (fun () -> pool.free <- b :: pool.free)

let decoder pool names (src : source) =
  let o = objects src.names.ctx in
  let parts = o.parts in
  let d = {
    src; names; o; on = src.names;
    memo = take pool (words o);
    local_params = Hashtbl.create 8;
    level_ids = Hashtbl.create 64; list_ids = Hashtbl.create 64;
    (* Most expressions occur in only one proof and stay in the file. *)
    seg_nodes = S.buffer ~capacity:(Array.fold_left (fun n p -> n + size p.data / 48) 0 parts) ();
    seg_levels = S.buffer (); seg_lists = Dynarray.create ();
    seg_nats = Dynarray.create (); seg_strs = Dynarray.create (); seg_proofs = Dynarray.create ();
    shared_terms = Dynarray.create () } in
  (* Level 0 is zero and list 0 is empty in every segment. *)
  S.push3 d.seg_levels S.zero 0 0;
  Hashtbl.add d.level_ids (S.zero,0,0) 0;
  Dynarray.add_last d.seg_lists [||]; Hashtbl.add d.list_ids [] 0;
  d

let record_shared d i term =
  Dynarray.add_last d.shared_terms ((i lsl 32) lor term)

module Into_segment = struct
  type t = decoder
  let walk = false
  let[@inline] recall d at = Ints.get d.memo (slot d.o at)
  let[@inline] remember d at v =
    let i = slot d.o at in
    if Ints.get d.memo i < 0 then record_shared d i (v - 1);
    Ints.set d.memo i v
  let shared _ _ = -1
  let again _ _ _ = ()
  let add d h a b c mask =
    let i = d.seg_nodes.len / S.width in
    S.push5 d.seg_nodes h a b c mask;
    i
  let[@inline] word d i k = d.seg_nodes.data.S.%(S.width*i+k)
  let level_node d k a b =
    match Hashtbl.find_opt d.level_ids (k,a,b) with
    | Some i -> i
    | None ->
        let i = d.seg_levels.len / 3 in
        S.push3 d.seg_levels k a b;
        Hashtbl.add d.level_ids (k,a,b) i; i
  let list_id d key =
    match Hashtbl.find_opt d.list_ids key with
    | Some i -> i
    | None ->
        let i = Dynarray.length d.seg_lists in
        Dynarray.add_last d.seg_lists (Array.of_list key); Hashtbl.add d.list_ids key i; i
  let constant d _ _ ptr = constant d.names (name d.on ptr)
  let param_named d s =
    match Hashtbl.find_opt d.local_params s with
    | Some i -> i
    | None -> let i = param d.names s in Hashtbl.add d.local_params s i; i
  let param d _ ptr = param_named d (name d.on ptr)
  let nat d n = Dynarray.add_last d.seg_nats n; Dynarray.length d.seg_nats - 1
  let str d x = Dynarray.add_last d.seg_strs x; Dynarray.length d.seg_strs - 1
end
module Terms = Olean_expr.Make (Into_segment)

let entry d owner (key,ptr,internal) =
  let s = d.src.names in
  let h = header d.src ptr in
  let id = constant d.names key in
  begin
    let v = h.value in
    let consts ptr = Array.of_list (list s.ctx (Terms.const_at d.o d) ptr) in
    let cv = ctor s.ctx (field v 0) 3 in
    let own = name s (field cv 0) in
    if own <> key || own = "" then fail "invalid constant key %s for %s" key own;
    let params = list s.ctx (name s) (field cv 1) in
    if List.length params <> List.length (List.sort_uniq String.compare params) then
      fail "duplicate universe parameter";
    let params = Array.of_list (List.map (Into_segment.param_named d) params) in
    let root p = Terms.expr d.o d p in
    let ty = root (field cv 2) in
    let nat = small v in
    let kind,all = match h.tag with
      | 0 -> S.Axiom,[||]
      | 1 ->
          let value = root (field v 1) in
          S.Defn { value; rank = hints s.ctx (field v 2) },consts (field v 3)
      | 2 ->
          (* The proof stays in the file: see Olean_walk. *)
          Dynarray.add_last d.seg_proofs (field v 1);
          S.Thm (Dynarray.length d.seg_proofs - 1),consts (field v 2)
      | 3 -> S.Opaque (root (field v 1)),consts (field v 2)
      | 4 ->
          let q = byte v 0 in
          let expected = match q with
            | 0 -> "Quot" | 1 -> "Quot.mk" | 2 -> "Quot.lift" | 3 -> "Quot.ind"
            | _ -> fail "invalid quotient kind" in
          if own <> expected then fail "incorrect name for %s" expected;
          S.Quot q,[||]
      | 5 ->
          S.Induct { params = nat 1; indices = nat 2; all = consts (field v 3);
                     ctors = consts (field v 4); nested = nat 5; recursive = bool v 0;
                     reflexive = bool v 2 },[||]
      | 6 ->
          S.Ctor { parent = Terms.const_at d.o d (field v 1); index = nat 2; params = nat 3; fields = nat 4 },[||]
      | 7 ->
          let rule ptr =
            let o = ctor s.ctx ptr 3 in
            { S.ctor = Terms.const_at d.o d (field o 0); fields = small o 1; rhs = root (field o 2) } in
          let params = nat 2 and motives = nat 4 and minors = nat 5 in
          S.Rec { params; indices = nat 3; motives; minors; prefix = params + motives + minors;
                  k = bool v 0; rules = Array.of_list (list s.ctx rule (field v 6));
                  all = consts (field v 1); major = -1 },[||]
      | _ -> fail "invalid constant kind" in
    { id; owner; internal; safety = h.safety; params; ty; kind; all; deps = [||] }
  end
