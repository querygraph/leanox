(* Dependency discovery and proof sharing are one walk. Only terms
   reached by more than one proof must be added to the segment. *)
open Compact
open Olean_decode
module S = Store

open Olean_expr
open Olean_segment

(* Memoize each expression's set of dependencies within its module.
   Set zero is empty. The first proof to reach an expression claims
   it in the segment memo. On a visit from a different proof, decode
   the entire subtree into the frozen segment. Its descendants already
   have dependency sets, so they need no second walk. *)
type walker = {
  wd : decoder;
  memo : Ints.t;
  mutable proof : int;              (* module-local proof index *)
  own : (int,unit) Hashtbl.t;       (* the constants the module declares *)
  sets : int array Dynarray.t;
  singles : (int,int) Hashtbl.t;    (* by own constant, its set *)
  (* Only the terms present before the walk. Promotion happens in
     [again], after the expression and its children have entries in
     [memo], so [shared] never needs this table for a promoted term. *)
  term_sets : Ints.t;
  (* The object word of a Name above bit 32 and its constant below. *)
  consts_met : int Dynarray.t;
  literal : string -> int;          (* a constant by name *)
  mutable count : int;              (* terms the proofs walked so far would take *)
}

let single w c =
  if not (Hashtbl.mem w.own c) then 0 else
  match Hashtbl.find_opt w.singles c with
  | Some s -> s
  | None ->
      let s = Dynarray.length w.sets in
      Dynarray.add_last w.sets [|c|]; Hashtbl.add w.singles c s; s

(* The union of two sets; one of them when it holds the other. *)
let union w a b =
  if a = 0 || a = b then b else if b = 0 then a else begin
    let x = Dynarray.get w.sets a and y = Dynarray.get w.sets b in
    let r = Dynarray.create () in
    let i = ref 0 and j = ref 0 in
    while !i < Array.length x || !j < Array.length y do
      if !j = Array.length y || (!i < Array.length x && x.(!i) < y.(!j)) then
        (Dynarray.add_last r x.(!i); incr i)
      else if !i = Array.length x || y.(!j) < x.(!i) then (Dynarray.add_last r y.(!j); incr j)
      else (Dynarray.add_last r x.(!i); incr i; incr j)
    done;
    let n = Dynarray.length r in
    if n = Array.length x then a else if n = Array.length y then b
    else (Dynarray.add_last w.sets (Dynarray.to_array r); Dynarray.length w.sets - 1)
  end

let literal_set w names = List.fold_left (fun s n -> union w s (single w (w.literal n))) 0 names

(* The set of a term of the module's segment. *)
let rec term_set w t =
  let m = Ints.get w.term_sets t in
  if m > 0 then m - 1 else begin
    let nodes = w.wd.seg_nodes.data and p = S.width * t in
    let k = nodes.S.%(p) land 15 and op i = nodes.S.%(p+i) in
    let r =
      if k = S.const then single w (op 1)
      else if k = S.app || k = S.lam || k = S.pi then union w (term_set w (op 1)) (term_set w (op 2))
      else if k = S.let_ then union w (term_set w (op 1)) (union w (term_set w (op 2)) (term_set w (op 3)))
      else if k = S.proj then union w (single w (op 1)) (term_set w (op 3))
      else if k = S.nat then literal_set w ["Nat"]
      else if k = S.str then literal_set w string_constants
      else 0 in
    Ints.set w.term_sets t (r + 1); r
  end

module Walk = Olean_expr.Make (struct
  type t = walker
  let walk = true
  let[@inline] recall w at = Ints.get w.memo (slot w.wd.o at)
  let[@inline] remember w at v = Ints.set w.memo (slot w.wd.o at) v
  let again w at p =
    let d = w.wd in
    if Memo.shared_with d.memo (slot d.o at) w.proof then
      ignore (Terms.expr d.o d p)
  let shared w at =
    let d = w.wd in
    let i = slot d.o at in
    let entry = Ints.get d.memo i in
    if entry > 0 then begin
      record_shared d i (entry - 1);
      term_set w (entry - 1)
    end else begin
      Memo.mark_private d.memo i w.proof;
      -1
    end
  (* A new term's set from its operands': sets, but a constant for
     [const] and the first of [proj], a variable's index for [bound]. *)
  let add w h a b c _ =
    w.count <- w.count + 1;
    let k = h land 15 in
    if k = S.const then single w a
    else if k = S.app || k = S.lam || k = S.pi then union w a b
    else if k = S.let_ then union w a (union w b c)
    else if k = S.proj then union w (single w a) c
    else if k = S.nat || k = S.str then a
    else 0
  let word _ _ _ = 0
  let level_node _ _ _ _ = 0
  let list_id _ _ = 0
  let constant w _ at ptr =
    let i = slot w.wd.o at in
    (* The memo keeps what a Name resolved to, here as in the segment. *)
    let m = Ints.get w.wd.memo i in
    let c = if m > 0 then m - 1 else begin
      let c = constant w.wd.names (name w.wd.on ptr) in Ints.set w.wd.memo i (c + 1); c
    end in
    Dynarray.add_last w.consts_met ((i lsl 32) lor c); c
  let param _ _ _ = 0
  let nat w _ = literal_set w ["Nat"]
  let str w _ = literal_set w string_constants
end)

(* Per domain: by constant, the serial of the last declaration that
   found it, and the last serial handed out. Serials only grow, so the
   table is never cleared. *)
let mentions : (Ints.t ref * int ref) Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> ref (Ints.make 4096 0),ref 0)

(* From a proof, a theorem depends only on the constants of its own
   module it mentions, which [Walk] finds visiting each object of the
   module's proofs once. That loses nothing the order needs: a module
   comes after its imports in [sources] (Olean.closure) and the roots
   are visited module by module in that order, so a constant of an
   import already has its line when a theorem of the module is reached.
   And it is sound even for files where that fails, as for a crafted
   module mentioning a later one: the kernel holds every term of a
   declaration, its proof included, to constants on earlier lines
   ([latest], tested by Nbe.closed whatever inference remembers), so a
   dependency missed here can only make a declaration fail, never let a
   forward reference or a cycle through. Types and values are walked
   whole. The number of newly visited expressions estimates the work
   of checking a theorem. Other declarations return -1. *)
let dependencies d stamp walker mentioned literal serial (e : entry) =
  let nodes = d.seg_nodes.data and found = Dynarray.create () in
  (* A constant is found once per declaration: mentioned.(c) holds the
     serial of the last declaration that found it. *)
  let add c =
    if c >= Ints.length !mentioned then mentioned := Ints.grow !mentioned (c + 1) 0;
    if Ints.get !mentioned c <> serial then begin
      Ints.set !mentioned c serial; Dynarray.add_last found c
    end in
  let known s = add (literal s) in
  let rec visit t =
    if Ints.get stamp t <> serial then begin
      Ints.set stamp t serial;
      let p = S.width * t in
      let k = nodes.S.%(p) land 15 in
      if k = S.const then add nodes.S.%(p+1)
      else if k = S.app || k = S.lam || k = S.pi then (visit nodes.S.%(p+1); visit nodes.S.%(p+2))
      else if k = S.let_ then (visit nodes.S.%(p+1); visit nodes.S.%(p+2); visit nodes.S.%(p+3))
      else if k = S.proj then (add nodes.S.%(p+1); visit nodes.S.%(p+3))
      else if k = S.nat then known "Nat"
      else if k = S.str then List.iter known string_constants
    end in
  visit e.ty;
  let size = match e.kind with
   | S.Defn { value; _ } | Opaque value -> visit value; -1
   | Thm j ->
       let before = walker.count in
       walker.proof <- j;
       let s = Walk.expr d.o walker (Dynarray.get d.seg_proofs j) in
       Array.iter add (Dynarray.get walker.sets s);
       walker.count - before
   | Rec r -> Array.iter (fun (rule : S.rule) -> visit rule.rhs) r.rules; -1
   | _ -> -1 in
  e.deps <- Dynarray.to_array found;
  size

let decode pool names owner (src : source) =
  at src.path (fun () ->
    let d = decoder pool names src in
    let entries = Array.init (Iarray.length src.constants) (fun i ->
      let (key,_,_) as c = Iarray.get src.constants i in
      try entry d owner c with Failure msg -> fail "%s: %s" key msg) in
    let stamp = Ints.make (d.seg_nodes.len / S.width + 1) 0 in
    let mentioned,serials = (Domain.DLS.get [@alert "-unsafe_multidomain"]) mentions in
    let first = !serials in
    serials := first + Array.length entries;
    let ids = Hashtbl.create 8 in
    let literal s = match Hashtbl.find_opt ids s with
      | Some i -> i
      | None -> let i = constant d.names s in Hashtbl.add ids s i; i in
    let proofs = Dynarray.length d.seg_proofs in
    let own = Hashtbl.create (if proofs > 0 then Array.length entries else 1) in
    if proofs > 0 then Array.iter (fun (e : entry) -> Hashtbl.replace own e.id ()) entries;
    let sets = Dynarray.create () in
    Dynarray.add_last sets [||];
    let walker = { wd = d; memo = (if proofs > 0 then take pool (words d.o) else d.memo);
                   proof = 0; own; sets;
                   singles = Hashtbl.create 64;
                   term_sets = Ints.make (if proofs > 0 then d.seg_nodes.len / S.width + 1 else 0) 0;
                   consts_met = Dynarray.create ();
                   literal; count = 0 } in
    let sizes = Array.make proofs 0 in
    Array.iteri (fun i e ->
      let size = dependencies d stamp walker mentioned literal (first + i + 1) e in
      match e.kind with S.Thm j -> sizes.(j) <- size | _ -> ()) entries;
    give pool d.memo;
    if proofs > 0 then give pool walker.memo;
    (* Decoded terms keep nothing of the files. A module's parts are read
       by no one else: those with no proof are given back now, and the
       pages of the others, which workers read again for the proofs. *)
    if proofs = 0 then release src.names.ctx else drop src.names.ctx;
    { nodes = d.seg_nodes; levels = d.seg_levels; lists = d.seg_lists; nats = d.seg_nats;
      strs = d.seg_strs; entries;
      proofs = Array.init proofs (fun j -> Dynarray.get d.seg_proofs j,sizes.(j));
      img = src.names.ctx; terms_met = Dynarray.to_array d.shared_terms;
      consts_met = Dynarray.to_array walker.consts_met })
