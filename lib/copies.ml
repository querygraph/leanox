(* Which terms of a store are copies of others.

   A file has each term once, but a term that reads variables is written
   again wherever it stands at another depth: [f #2 #0] and [f #5 #1] say
   the same of two values. They are copies: one term, once each loose
   variable is known by its place among those the term reads. What the
   kernel learns about a term from the values it reads holds for all of
   its copies, so it remembers it under the first of them. On Mathlib 44%
   of the terms that read variables are copies of an earlier one. The
   idea is PluPlu's and Orleans's.

   All domains that write terms share one table. A slot holds everything
   that makes a term a copy: its kind, the first copies of its parts, and
   which of the term's variables each part reads. So nothing rests on a
   hash. Which of a term's copies counts as the first is up to the
   domains, and changes no answer.

   The table of a large file is far larger than any cache, so where a
   slot is decides what it costs to look. A term is looked for near the
   place of its latest part's first copy. Terms written one after the
   other have parts that were, too, and if they are copies then so are
   their parts, of terms that stand together elsewhere. A part of many
   terms fills its places; the rest go where a hash of the key says. *)
module S = Store

type words = (int64, Bigarray.int64_elt, Bigarray.c_layout) Bigarray.Array1.t

(* Two words a slot. The first is the kind and the parts' first copies,
   claimed atomically. The domain that claimed it writes the second next:
   the parts' variables and the term, and a bit that tells it from 0. *)
type t = { slots : words; mask : int }

external reserve : int -> words = "leanox_reserve64"
external unreserve : words -> unit = "leanox_unreserve"
(* Write a word if it is 0; what was there before. *)
external claim : words -> (int [@untagged]) -> (int64 [@unboxed]) -> (int64 [@unboxed])
  = "leanox_claim_boxed" "leanox_claim" [@@noalloc]
(* A key's word travels unboxed: a boxed one would be allocated for every
   term looked for. *)
type word = int64_u
external box : word -> int64 = "%box_int64"
external unbox : int64 -> word = "%unbox_int64"
external popcount : (int [@untagged]) -> (int [@untagged])
  = "leanox_popcount_boxed" "caml_int_popcnt_untagged_to_untagged" [@@noalloc] [@@builtin]

(* A table for about [terms] terms; [give_back] ends it. *)
let create terms =
  let bits = ref 10 in
  while 1 lsl !bits < terms do incr bits done;
  { slots = reserve (2 lsl !bits); mask = (1 lsl !bits) - 1 }
let give_back t = unreserve t.slots

(* A term that reads more variables, or finds no slot, stays itself. *)
let most = 16 and tries = 16

(* The places near a term: two cache lines, shared by [near] terms. *)
let near = 8

(* Every variable alone is a copy of every other. The kernel never asks
   for the copy of one; its parents' keys do. *)
let variable = S.max_terms

(* The places, among the variables in [all], of those in [some]: the bits
   of [some] where [all] has one, moved together. x86 has an instruction
   for it, compact_stubs.c a loop for other processors. *)
external extract : (int64 [@unboxed]) -> (int64 [@unboxed]) -> (int64 [@unboxed])
  = "leanox_extract_boxed" "caml_bmi2_pext_int64" [@@noalloc] [@@builtin]
let[@inline] among some all = Int64.(to_int (extract (of_int some) (of_int all)))

let[@inline] get (a : words) i = Bigarray.Array1.unsafe_get a i

(* The term with this key that got here first. [latest] is the first copy
   of its latest part. *)
let find t term ~latest (parts : word) reads =
  let parts = box parts in
  let mine = Int64.(logor (logor (of_int reads) (shift_left (of_int term) 32)) min_int) in
  let h = Int64.(mul (logxor parts (mul (of_int reads) 0x9E3779B97F4A7C15L)) 0xD6E8FEB86659FD93L) in
  let home = Int64.(to_int (logxor h (shift_right_logical h 32))) in
  let rec look k =
    if k = near + tries then term else begin
      let place =
        if k < near then latest land (- near) + (home + k) land (near - 1) else home + k in
      let p = 2 * (place land t.mask) in
      let there = claim t.slots p parts in
      if Int64.equal there 0L then begin
        Bigarray.Array1.unsafe_set t.slots (p+1) mine; term
      end
      else if Int64.equal there parts then begin
        let second = ref (get t.slots (p+1)) in
        while Int64.equal !second 0L do Domain.cpu_relax (); second := get t.slots (p+1) done;
        if Int64.to_int !second land 0xFFFFFFFF = reads
        then Int64.(to_int (shift_right_logical !second 32)) land 0x7FFFFFFF
        else look (k+1)
      end
      else look (k+1)
    end in
  look 0

(* The first copy of a term just written, whose parts have theirs. The
   first operand of a projection is any number the file has for the name
   of its structure, -1 when it is not known. *)
let first t nodes term =
  let[@inline] word t k = Ints.get nodes (S.width * t + k) in
  let h = word term 0 and all = S.support word term in
  let k = h land 15 in
  if k = S.bound then variable
  else if h lsr S.range_shift <> 0 && all land S.beyond = 0 && popcount all <= most then begin
    let[@inline] key kind x y =
      unbox Int64.(logor (of_int (x lor (y lsl 31))) (shift_left (of_int kind) 62)) in
    let x = word term 1 and y = word term 2 in
    (* Of two parts' first copies, the later one that is no variable. *)
    let[@inline] later a b = if a = variable then b else if b = variable then a else Int.max a b in
    let[@inline] both kind reads =
      let a = word x 5 and b = word y 5 in
      find t term ~latest:(later a b) (key kind a b) reads in
    if k = S.app then
      both 1 (among (S.support word x) all lor (among (S.support word y) all lsl 16))
    else if k = S.lam || k = S.pi then begin
      (* The body's own variable is the first bit of its half. A body
         that reads it beside [most] others does not fit. *)
      let inner = S.support word y in
      let reads = (among (inner lsr 1) all lsl 1) lor (inner land 1) in
      if reads < 1 lsl 16 then
        both (if k = S.lam then 2 else 3) (among (S.support word x) all lor (reads lsl 16))
      else term
    end
    else if k = S.proj && x >= 0 then
      (* All that a projection reads, its structure reads. *)
      let whole = word (word term 3) 5 in
      find t term ~latest:whole (key 0 whole (x + 1)) y
    else term
  end
  else term
