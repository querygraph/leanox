(* The object layout of Lean expressions in a compacted module.
   Each target gives the same traversal a different result: a segment
   term, a set of dependencies or a worker's term. *)
open Compact
open Olean_decode
module S = Store

(* A module's objects, read by address. An object's word is its place
   among the words of all the module's parts: [starts] is where each
   part's words start. Nothing here changes, so every domain may read
   it at once. *)
type objects = { img : image; parts : part array; starts : int array }
let objects img =
  let parts = Array.of_list img in
  let starts = Array.make (Array.length parts + 1) 0 in
  Array.iteri (fun i p -> starts.(i+1) <- starts.(i) + size p.data / 8 + 1) parts;
  { img; parts; starts }
let words o = o.starts.(Array.length o.parts)
let[@inline] slot o at = Array.unsafe_get o.starts (at lsr 40) + (at land 0xFFFFFFFFFF) lsr 3

(* Where an object is: its part's number above bit 40 and its byte
   offset there. Every kind of object has its own addresses, so what
   each decoded to is remembered by address. *)
let where o p =
  let parts = o.parts in
  let k = ref 0 in
  while
    if !k = Array.length parts then fail "address outside compacted regions: 0x%x" p;
    let q = Array.unsafe_get parts !k in
    let i = p - q.base in
    i < q.first || i > q.limit - 8
  do incr k done;
  let pos = p - parts.(!k).base in
  if pos land 7 <> 0 then fail "unaligned object address 0x%x" p;
  (!k lsl 40) lor pos

(* The walk can stop at a term already decoded in the module, and
   promote a term when a second proof reaches it. *)
module type TARGET = sig
  type t
  (* Only the constants mentioned are wanted: levels, level lists and
     the values of literals are not read. *)
  val walk : bool
  val recall : t -> int -> int            (* decoded result + 1, nonpositive on a miss *)
  val remember : t -> int -> int -> unit
  (* In a walk, for an Expr object [where] decoded with the rest of its
     module, what the walk makes of that term, else -1. The walk goes no
     further there: what it needs is read from the term, and a worker
     decoding the proof later gives the proof that term, as decoding the
     proof with the module would have. *)
  val shared : t -> int -> int
  (* An Expr object [where], at the address given, met again. *)
  val again : t -> int -> int -> unit
  (* A new term with its head, operands and support. *)
  val add : t -> int -> int -> int -> int -> int -> int
  val word : t -> int -> int -> int       (* word k of a term added *)
  val level_node : t -> int -> int -> int -> int
  val list_id : t -> int list -> int
  val constant : t -> objects -> int -> int -> int   (* a Name object, at [where] and its address *)
  val param : t -> objects -> int -> int            (* a Name object *)
  val nat : t -> Z.t -> int
  val str : t -> string -> int
end

module Make (T : TARGET) = struct
  let const_at o t ptr =
    let at = where o ptr in
    let m = T.recall t at in
    if m > 0 then m - 1 else begin
      let i = T.constant t o at ptr in
      T.remember t at (i + 1); i
    end

  let rec level o t p =
    if T.walk || p = 1 then 0 else
    let at = where o p in
    let m = T.recall t at in
    if m > 0 then m - 1 else begin
        let ob = locate o.img p in
        let child i = level o t (field ob i) in
        let l = match ob.tag,ob.fields with
          | 0,0 -> 0
          | 1,1 -> T.level_node t S.succ (child 0) 0
          | 2,2 -> let a = child 0 in T.level_node t S.max a (child 1)
          | 3,2 -> let a = child 0 in T.level_node t S.imax a (child 1)
          | 4,1 -> T.level_node t S.param (T.param t o (field ob 0)) 0
          | _ -> fail "invalid level at 0x%x" p in
        T.remember t at (l + 1); l
    end

  let level_list o t ptr =
    if T.walk || ptr = 1 then 0 else
    let at = where o ptr in
    let m = T.recall t at in
    if m > 0 then m - 1 else begin
      let i = T.list_id t (list o.img (level o t) ptr) in
      T.remember t at (i + 1); i
    end

  let rec expr o t p =
    let img = o.img in
    let at = where o p in
    let m = T.recall t at in
    if m > 0 then (T.again t at p; m - 1) else
    let m = if T.walk then T.shared t at else -1 in
    if m >= 0 then (T.remember t at (m + 1); m)
    else begin
      (* The object is read in place: no record is made for it. *)
      let part = o.parts.(at lsr 40) and pos = at land 0xFFFFFFFFFF in
      let data = part.data in
      let tag = u8 data (pos+7) and fields = u8 data (pos+6) in
      let size = u16 data (pos+4) in
      if tag <= 243 && (size < 8+8*fields || size > part.limit-pos) then
        fail "invalid constructor size at 0x%x" p;
      let[@inline] field i =
        let c = word data (pos+8+8*i) in
        if c land 1 = 0 && (c land 7 <> 0 || c >= p) then fail "invalid child 0x%x of 0x%x" c p;
        c in
      let[@inline] small i =
        let c = field i in
        if c land 1 = 0 || c lsr 1 > 0xffffffff then fail "expected small Nat at 0x%x" p;
        c lsr 1 in
      let[@inline] byte off =
        let i = 8 + 8*fields + off in
        if i > size-1 then fail "invalid scalar at 0x%x" p;
        u8 data (pos+i) in
      let head i = T.word t i 0 and support i = T.word t i 4 in
      let loose i = head i lsr S.range_shift and poly i = head i land 16 in
      let add k a b c range flag mask = T.add t (k lor flag lor (range lsl S.range_shift)) a b c mask in
      let r = match tag,fields with
        | 0,1 ->
            let i = small 0 in
            add S.bound i 0 0 (i+1) 0 (S.bound_support i)
        | 3,1 -> add S.sort (level o t (field 0)) 0 0 0 16 0
        | 4,2 ->
            let c = const_at o t (field 0) in
            let us = level_list o t (field 1) in
            add S.const c us 0 0 (if us = 0 then 0 else 16) 0
        | 5,2 ->
            let f = expr o t (field 0) in
            let x = expr o t (field 1) in
            (* The third word of an application is its spine length. *)
            let len = if head f land 15 = S.app then T.word t f 3 + 1 else 1 in
            add S.app f x len (max (loose f) (loose x)) (poly f lor poly x) (support f lor support x)
        | (6|7),3 ->
            if byte 8 > 3 then fail "invalid binder info";
            let dom = expr o t (field 1) in
            let body = expr o t (field 2) in
            add (if tag = 6 then S.lam else S.pi) dom body 0
              (max (loose dom) (loose body - 1)) (poly dom lor poly body)
              (support dom lor S.under (support body))
        | 8,4 ->
            if byte 8 > 1 then fail "invalid boolean at 0x%x" p;
            let ty = expr o t (field 1) in
            let v = expr o t (field 2) in
            let body = expr o t (field 3) in
            add S.let_ ty v body (max (loose v) (max (loose ty) (loose body - 1)))
              (poly ty lor poly v lor poly body)
              (support ty lor support v lor S.under (support body))
        | 9,1 ->
            let lit = locate img (field 0) in
            (match lit.tag,lit.fields with
             | 0,1 -> add S.nat (T.nat t (if T.walk then Z.zero else literal_nat img lit)) 0 0 0 0 0
             | 1,1 -> add S.str (T.str t (if T.walk then "" else string img (Compact.field lit 0))) 0 0 0 0 0
             | _ -> fail "invalid literal at 0x%x" p)
        | 10,2 -> expr o t (field 1)
        | 11,3 ->
            let s = const_at o t (field 0) in
            let x = expr o t (field 2) in
            add S.proj s (S.projection_index (small 1)) x (loose x) (poly x) (support x)
        | _ -> fail "invalid or open Expr %d/%d at 0x%x" tag fields p in
      T.remember t at (r + 1); r
    end
end
