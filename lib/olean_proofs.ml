(* Workers decoding proofs from .olean files. Each module's memo seeds
   are frozen once. Only the page lifetime needs coordination. *)
open Compact
open Olean_decode
module S = Store

open Olean_segment
open Olean_expr

(* A proof decoded by a worker into its arena. What the load resolved
   is read from what no one changes after it: by word, the constants
   proofs mention and the terms they share with the module ([known],
   each a word above bit 32 and the value + 1, in order), which start
   each page of the arena's memo; and the universe names. [late] gives a
   new term's [latest] from its kind and operands, as for the store's. *)
type into = { store : S.t; arena : S.arena; o : objects; pages : Ints.t array; known : int array;
              params : (string,int) Hashtbl.t; late : int -> int -> int -> int -> int }

(* The arena's page of a module's memo, made if need be. *)
let page t w =
  let i = w lsr S.page_bits in
  let p = Array.unsafe_get t.pages i in
  if p != S.no_page then p else begin
    let p = S.page t.arena in
    let lo = i lsl S.page_bits in
    let hi = lo + (1 lsl S.page_bits) in
    let k = t.known in
    (* the first entry at or after lo *)
    let rec first a b = if a >= b then a else
      let m = (a + b) / 2 in if k.(m) lsr 32 < lo then first (m + 1) b else first a m in
    let j = ref (first 0 (Array.length k)) in
    while !j < Array.length k && k.(!j) lsr 32 < hi do
      Ints.set p ((k.(!j) lsr 32) - lo) (k.(!j) land 0xFFFFFFFF); incr j
    done;
    t.pages.(i) <- p; p
  end

module Proof = Olean_expr.Make (struct
  type t = into
  let walk = false
  let[@inline] recall t at = let w = slot t.o at in Ints.get (page t w) (w land (1 lsl S.page_bits - 1))
  let[@inline] remember t at v = let w = slot t.o at in Ints.set (page t w) (w land (1 lsl S.page_bits - 1)) v
  let shared _ _ = -1
  let again _ _ _ = ()
  let add t h a b c mask =
    let id = S.alloc t.store t.arena in
    S.set_term t.store id h a b c mask (t.late (h land 15) a b c);
    id
  let[@inline] word t i k = Ints.get t.store.nodes (S.width*i+k)
  let level_node t k a b = S.arena_level t.store t.arena k a b
  let list_id t key = S.arena_list t.store t.arena key
  (* Every constant a proof mentions was met by the walk. *)
  let constant _ _ _ _ = fail "a constant in a proof that its load did not see"
  let param t o ptr =
    let s = name { ctx = o.img; table = Term.Ids.create 4; on_name = (fun _ _ -> ()) } ptr in
    match Hashtbl.find_opt t.params s with Some i -> i | None -> S.arena_param t.store t.arena s
  let nat t n = S.arena_nat t.store t.arena n
  let str t x = S.arena_str t.store t.arena x
  let bytes = str
end)

type t = {
  proofs : S.proof array;
  decode : S.t -> S.arena -> S.proof -> int;
  checked : S.proof -> unit;
  release : unit -> unit;
}

(* [base] is the store the modules extend: its proofs come first, and
   its own [decode] reads them. *)
let create ~jobs ~params ~late (base : S.t) (layout : layout) (segments : segment iarray) decls =
  let { node_base; proof_base; _ } = layout in
  let count = Iarray.length segments in
  (* The proofs stay in their files, read again by the workers that
     check or unfold their theorems. A module's pages are given back
     once the check of every theorem it declares has decoded its proof;
     a module none of whose proofs was chosen is given back now. *)
  let sources = Array.fold_left (fun n (pr : S.proof) -> max n (pr.source + 1)) 0 base.proofs in
  let proofs = Array.make proof_base.(count) { S.source = 0; root = 0; size = 0 } in
  Array.blit base.proofs 0 proofs 0 (Array.length base.proofs);
  Iarray.iteri (fun m (s : segment) -> Array.iteri (fun j (root,size) ->
    proofs.(proof_base.(m) + j) <- { S.source = sources + m; root; size }) s.proofs) segments;
  let left = Array.make count 0 in
  Array.iter (fun (d : S.decl) -> match d.kind with
    | S.Thm p when proofs.(p).source >= sources ->
        let m = proofs.(p).source - sources in left.(m) <- left.(m) + 1
    | _ -> ()) decls;
  let images = Array.init count (fun m ->
    let s = Iarray.get segments m in
    if Array.length s.proofs > 0 && left.(m) = 0 then (release s.img; objects [])
    else objects s.img) in
  let left = Array.map Atomic.make left in
  (* Readers of a module's pages (decoding one of its proofs) against
     giving them back: a count of readers, -1 while the pages are being
     given back, so no domain reads a mapping while it is replaced. *)
  let readers = Array.init count (fun _ -> Atomic.make 0) in
  let rec enter a =
    let c = Atomic.get a in
    if c < 0 || not (Atomic.compare_and_set a c (c + 1)) then (Domain.cpu_relax (); enter a) in
  let rec seize a = if not (Atomic.compare_and_set a 0 (-1)) then (Domain.cpu_relax (); seize a) in
  let known = Parallel.init ~jobs ~grain:1 count (fun m ->
    let s = Iarray.get segments m in
    let base = node_base.(m) in
    let k = Array.append (Array.map (fun x -> x + 1) s.consts_met)
        (Array.map (fun x -> (x land lnot 0xFFFFFFFF) lor (base + (x land 0xFFFFFFFF) + 1)) s.terms_met) in
    Array.sort Int.compare k; k) in
  let decode store arena (pr : S.proof) =
    if pr.source < sources then base.decode store arena pr else
    let m = pr.source - sources in
    let o = images.(m) in
    let pages = S.pages arena m (words o lsr S.page_bits + 1) in
    let a = readers.(m) in
    enter a;
    Fun.protect ~finally:(fun () -> Atomic.decr a) (fun () ->
      Proof.expr o { store; arena; o; pages; known = Iarray.get known m; params; late } pr.root) in
  let checked (pr : S.proof) =
    (* Other domains may still decode this module's proofs (unfolding
       one of its theorems): its pages are given back with them shut out. *)
    let m = pr.source - sources in
    if m < 0 then base.checked pr
    else if Atomic.fetch_and_add left.(m) (-1) = 1 then begin
      let a = readers.(m) in
      seize a;
      Fun.protect ~finally:(fun () -> Atomic.set a 0) (fun () -> drop images.(m).img)
    end in
  let release () = Array.iter (fun (o : objects) -> release o.img) images in
  { proofs; decode; checked; release }
