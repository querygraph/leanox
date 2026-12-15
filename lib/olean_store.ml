(* Compiled modules decoded straight into a Store. No term graph is
   built on the OCaml heap. Each module is decoded by one domain into
   its own segment with segment-local term ids. The segments are then
   laid end to end in one array, again in parallel, and the constants
   are put in an order where each follows what it depends on. *)
open Compact
open Olean_decode
module S = Store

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

type segment = {
  nodes : S.buffer;
  levels : S.buffer;
  lists : int array Dynarray.t;
  nats : Z.t Dynarray.t;
  strs : string Dynarray.t;
  entries : entry array;
  proofs : (int * int) array;     (* by theorem of the module: its proof's object and size *)
  img : image;                    (* mapped while it has proofs *)
  terms_met : int array;          (* see [walker] *)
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

(* A module's objects, read by address. An object's word is its place
   among the words of all the module's parts: [starts] is where each
   part's words start. Nothing here changes, so every domain may read
   it at once. *)
(* The constants a string literal stands for: the kernel reads one as
   [String.ofList] of a list of [Char.ofNat] applications. *)
let string_constants = ["String";"Char.ofNat";"String.ofList"]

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

(* Where decoded objects go. The loader writes a module's types and
   values into the module's segment, a worker writes a proof into its
   arena, and the load walks a proof only for the constants it mentions.
   One decoder reads the objects for all three. *)
module type TARGET = sig
  type t
  (* Only the constants mentioned are wanted: levels, level lists and
     the values of literals are not read. *)
  val walk : bool
  val recall : t -> int -> int            (* what the object [where] is decoded to, + 1, or 0 *)
  val remember : t -> int -> int -> unit
  (* In a walk, for an Expr object [where] decoded with the rest of its
     module, what the walk makes of that term, else -1. The walk goes no
     further there: what it needs is read from the term, and a worker
     decoding the proof later gives the proof that term, as decoding the
     proof with the module would have. *)
  val shared : t -> int -> int
  (* An Expr object [where], at the address given, met again. *)
  val again : t -> int -> int -> unit
  (* A new term, for the Expr object [where]: head, operands, support. *)
  val add : t -> int -> int -> int -> int -> int -> int -> int
  val word : t -> int -> int -> int       (* word k of a term added *)
  val level_node : t -> int -> int -> int -> int
  val list_id : t -> int list -> int
  val constant : t -> objects -> int -> int -> int   (* a Name object, at [where] and its address *)
  val param : t -> objects -> int -> int            (* a Name object *)
  val nat : t -> Z.t -> int
  val str : t -> string -> int
end

module Decoder (T : TARGET) = struct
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
      let add k a b c range flag mask = T.add t at (k lor flag lor (range lsl S.range_shift)) a b c mask in
      let r = match tag,fields with
        | 0,1 ->
            let i = small 0 in
            add S.bound i 0 0 (i+1) 0 (if i >= 30 then S.beyond else 1 lsl i)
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
            add S.proj s (small 1) x (loose x) (poly x) (support x)
        | _ -> fail "invalid or open Expr %d/%d at 0x%x" tag fields p in
      T.remember t at (r + 1); r
    end
end

(* A module decoded into its segment, with segment-local ids. *)
type decoder = {
  src : source;
  names : names;
  o : objects;
  on : Olean_decode.names;          (* the module's names read so far *)
  memo : Ints.t;                    (* what each object word decoded to, + 1 *)
  local_params : (string,int) Hashtbl.t;
  level_ids : (int * int * int,int) Hashtbl.t;
  list_ids : (int list,int) Hashtbl.t;
  seg_nodes : S.buffer;
  seg_levels : S.buffer;
  seg_lists : int array Dynarray.t;
  seg_nats : Z.t Dynarray.t;
  seg_strs : string Dynarray.t;
  seg_proofs : int Dynarray.t;      (* the objects of the module's theorems' proofs *)
  (* While the proofs are walked, the terms added, each the object's
     word above bit 32 and the term (see [walker]). *)
  mutable added : int Dynarray.t option;
}

(* Memo buffers, reused from module to module: a domain decoding holds
   one, so the memo's memory is bounded by the modules being decoded at
   once, not by all of them. *)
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
    (* About one node word for every eight bytes of expressions, of
       which proofs, not decoded here, are most. *)
    seg_nodes = S.buffer ~capacity:(Array.fold_left (fun n p -> n + size p.data / 48) 0 parts) ();
    seg_levels = S.buffer (); seg_lists = Dynarray.create ();
    seg_nats = Dynarray.create (); seg_strs = Dynarray.create (); seg_proofs = Dynarray.create ();
    added = None } in
  (* Level 0 is zero and list 0 is empty in every segment. *)
  S.push3 d.seg_levels S.zero 0 0;
  Hashtbl.add d.level_ids (S.zero,0,0) 0;
  Dynarray.add_last d.seg_lists [||]; Hashtbl.add d.list_ids [] 0;
  d

module Into_segment = struct
  type t = decoder
  let walk = false
  let[@inline] recall d at = Ints.get d.memo (slot d.o at)
  let[@inline] remember d at v = Ints.set d.memo (slot d.o at) v
  let shared _ _ = -1
  let again _ _ _ = ()
  let add d at h a b c mask =
    let i = d.seg_nodes.len / S.width in
    S.push5 d.seg_nodes h a b c mask;
    (match d.added with Some l -> Dynarray.add_last l ((slot d.o at lsl 32) lor i) | None -> ());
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
module Segment = Decoder (Into_segment)

(* The proofs of a module walked at load, each object once for the
   module: what the order needs from a proof is the constants of the
   module itself that it mentions (see [dependencies]). By object word,
   the walk remembers, + 1, for an Expr the set of the module's own
   constants below it, for a Name its constant. A set is an index into
   [sets], sorted constants; 0 is the empty set, which most subtrees of
   a proof have.

   The walk also decides which terms of the proofs are the store's: an
   Expr object that two of the module's proofs reach, unless it is a
   term of the module already, is decoded into the module's segment
   when the second proof meets it, and with it everything below it.
   So each object a worker makes a term of in its arena is reached by
   one proof only, and a worker that decodes several proofs of a module
   never meets one of them in another's terms: a proof's terms are the
   same whatever was decoded before it in the session. That is what
   lets a cached proof block (Store_cache) be put in an arena in one
   pass, as Gruszka's blocks are: what a block does not own is the
   store's. *)
type walker = {
  wd : decoder;
  memo : Ints.t;
  owner : Ints.t;                   (* by object word, the proof that first walked it, + 1 *)
  mutable proof : int;              (* the proof walked, + 1 *)
  own : (int,unit) Hashtbl.t;       (* the constants the module declares *)
  sets : int array Dynarray.t;
  singles : (int,int) Hashtbl.t;    (* by own constant, its set *)
  term_sets : Ints.t;               (* by segment term, its set + 1 *)
  (* What objects of the proofs were resolved to at load, by word: the
     segment term of an Expr decoded with the module, the constant of a
     Name. Each a word above bit 32 and the value; each word once, as
     each object is walked once. *)
  terms_met : int Dynarray.t;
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

module Walk = Decoder (struct
  type t = walker
  let walk = true
  let[@inline] recall w at = Ints.get w.memo (slot w.wd.o at)
  let[@inline] remember w at v =
    let i = slot w.wd.o at in Ints.set w.memo i v; Ints.set w.owner i w.proof
  (* Met by a second proof and not yet the module's: decoded there. *)
  let again w at p =
    let i = slot w.wd.o at in
    if Ints.get w.owner i <> w.proof && Ints.get w.wd.memo i = 0 then
      ignore (Segment.expr w.wd.o w.wd p)
  let shared w at =
    let i = slot w.wd.o at in
    let m = Ints.get w.wd.memo i - 1 in
    if m < 0 then -1 else begin
      Dynarray.add_last w.terms_met ((i lsl 32) lor m);
      term_set w m
    end
  (* A new term's set from its operands': sets, but a constant for
     [const] and the first of [proj], a variable's index for [bound]. *)
  let add w _ h a b c _ =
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

(* A proof decoded by a worker into its arena. What the load resolved
   is read from what no one changes after it: by word, the constants
   proofs mention and the terms they share with the module ([known],
   each a word above bit 32 and the value + 1, in order), which start
   each page of the arena's memo; and the universe names. [late] gives a
   new term's [latest] from its kind and operands, as for the store's.
   A [trace], when there is one, gets each new term's id (see Store_cache). *)
type into = { store : S.t; arena : S.arena; o : objects; pages : Ints.t array; known : int array;
              params : (string,int) Hashtbl.t; late : int -> int -> int -> int -> int;
              trace : S.buffer option }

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

module Proof = Decoder (struct
  type t = into
  let walk = false
  let[@inline] recall t at = let w = slot t.o at in Ints.get (page t w) (w land (1 lsl S.page_bits - 1))
  let[@inline] remember t at v = let w = slot t.o at in Ints.set (page t w) (w land (1 lsl S.page_bits - 1)) v
  let shared _ _ = -1
  let again _ _ _ = ()
  let add t _ h a b c mask =
    let i = S.alloc t.store t.arena in
    let nodes = t.store.nodes and p = S.width * i in
    Ints.set nodes p h; Ints.set nodes (p+1) a; Ints.set nodes (p+2) b; Ints.set nodes (p+3) c;
    Ints.set nodes (p+4) mask;
    Ints.set t.store.latest i (t.late (h land 15) a b c);
    (match t.trace with Some b -> S.push b i | None -> ());
    i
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
end)

let entry d owner (key,ptr,internal) =
  let s = d.src.names in
  let h = header d.src ptr in
  let id = constant d.names key in
  begin
    let v = h.value in
    let consts ptr = Array.of_list (list s.ctx (Segment.const_at d.o d) ptr) in
    let cv = ctor s.ctx (field v 0) 3 in
    let own = name s (field cv 0) in
    if own <> key || own = "" then fail "invalid constant key %s for %s" key own;
    let params = list s.ctx (name s) (field cv 1) in
    if List.length params <> List.length (List.sort_uniq String.compare params) then
      fail "duplicate universe parameter";
    let params = Array.of_list (List.map (Into_segment.param_named d) params) in
    let root p = Segment.expr d.o d p in
    let ty = root (field cv 2) in
    let nat = small v in
    let kind,all = match h.tag with
      | 0 -> S.Axiom,[||]
      | 1 ->
          let value = root (field v 1) in
          S.Defn { value; rank = hints s.ctx (field v 2) },consts (field v 3)
      | 2 ->
          (* The proof stays in the file: see [dependencies]. *)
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
          S.Ctor { parent = Segment.const_at d.o d (field v 1); index = nat 2; params = nat 3; fields = nat 4 },[||]
      | 7 ->
          let rule ptr =
            let o = ctor s.ctx ptr 3 in
            { S.ctor = Segment.const_at d.o d (field o 0); fields = small o 1; rhs = root (field o 2) } in
          let params = nat 2 and motives = nat 4 and minors = nat 5 in
          S.Rec { params; indices = nat 3; motives; minors; prefix = params + motives + minors;
                  k = bool v 0; rules = Array.of_list (list s.ctx rule (field v 6));
                  all = consts (field v 1); major = -1 },[||]
      | _ -> fail "invalid constant kind" in
    { id; owner; internal; safety = h.safety; params; ty; kind; all; deps = [||] }
  end

(* The constants a declaration mentions, in order of first mention. *)
(* Per domain: by constant, the serial of the last declaration that
   found it, and the last serial handed out. Serials only grow, so the
   table is never cleared. *)
let mentions : (Ints.t ref * int ref) Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> ref (Ints.make 4096 0),ref 0)

(* A theorem's proof is walked in its objects, in the order its terms
   would be visited, so the constants found and their order are the
   same as if it were decoded. Returns, for a theorem, how many terms
   its proof would add, else -1. *)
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
   whole, as before. *)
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
       walker.proof <- j + 1;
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
                   owner = (if proofs > 0 then take pool (words d.o) else d.memo); proof = 0; own; sets;
                   singles = Hashtbl.create 64;
                   term_sets = Ints.make (if proofs > 0 then d.seg_nodes.len / S.width + 1 else 0) 0;
                   terms_met = Dynarray.create (); consts_met = Dynarray.create ();
                   literal; count = 0 } in
    d.added <- Some walker.terms_met;
    let sizes = Array.make proofs 0 in
    Array.iteri (fun i e ->
      let size = dependencies d stamp walker mentioned literal (first + i + 1) e in
      match e.kind with S.Thm j -> sizes.(j) <- size | _ -> ()) entries;
    give pool d.memo;
    if proofs > 0 then (give pool walker.memo; give pool walker.owner);
    (* Decoded terms keep nothing of the files. A module's parts are read
       by no one else: those with no proof are given back now, and the
       pages of the others, which workers read again for the proofs. *)
    if proofs = 0 then release src.names.ctx else drop src.names.ctx;
    { nodes = d.seg_nodes; levels = d.seg_levels; lists = d.seg_lists; nats = d.seg_nats;
      strs = d.seg_strs; entries;
      proofs = Array.init proofs (fun j -> Dynarray.get d.seg_proofs j,sizes.(j));
      img = src.names.ctx; terms_met = Dynarray.to_array walker.terms_met;
      consts_met = Dynarray.to_array walker.consts_met })

(* Structural equality of two terms of the assembled store. *)
let same (nodes : Ints.t) levels lists nats strs x y =
  let seen = Hashtbl.create 64 in
  let rec level a b =
    a = b || begin
      let k = levels.(3*a) in
      k = levels.(3*b) && (if k = S.param then levels.(3*a+1) = levels.(3*b+1)
                           else level levels.(3*a+1) levels.(3*b+1) && level levels.(3*a+2) levels.(3*b+2))
    end in
  let rec term x y =
    x = y || Hashtbl.mem seen (x,y) || begin
      let p = S.width * x and q = S.width * y in
      let k = Ints.get nodes p land 15 in
      let a i = Ints.get nodes (p+i) and b i = Ints.get nodes (q+i) in
      k = Ints.get nodes q land 15 && begin
        let r =
          if k = S.bound then a 1 = b 1
          else if k = S.sort then level (a 1) (b 1)
          else if k = S.const then
            a 1 = b 1 && (let u = lists.(a 2) and v = lists.(b 2) in
                          Array.length u = Array.length v && Array.for_all2 level u v)
          else if k = S.app || k = S.lam || k = S.pi then term (a 1) (b 1) && term (a 2) (b 2)
          else if k = S.let_ then term (a 1) (b 1) && term (a 2) (b 2) && term (a 3) (b 3)
          else if k = S.nat then Z.equal nats.(a 1) nats.(b 1)
          else if k = S.str then String.equal strs.(a 1) strs.(b 1)
          else a 1 = b 1 && a 2 = b 2 && term (a 3) (b 3) in
        if r then Hashtbl.add seen (x,y) ();
        r
      end
    end in
  term x y

(* What a store cache needs of a load besides the store (Store_cache):
   a proof decoded into a fresh arena with its trace (see [into]); and a
   way to give back the files and the term arrays at once, when the
   store is replaced by the one the cache maps. *)
type extra = {
  traced : S.buffer -> S.arena -> S.proof -> int;
  release : unit -> unit;
}

let phases () =
  if Sys.getenv_opt "LEANOX_STATS" = None then fun _ -> () else
  let last = ref (Unix.gettimeofday ()) in
  fun what -> let now = Unix.gettimeofday () in Printf.eprintf "  %-10s %.3fs\n" what (now -. !last); last := now

(* [path] is canonical and [dirs] its search path; [opened] is told the
   closure as soon as every file is open. *)
let load ~jobs ~dirs ?(opened=ignore) path =
  let phase = phases () in
  let graph = Olean.closure ~jobs ~dirs [path] in
  opened graph;
  let sources = graph.sources in
  phase "open";
  let count = Iarray.length sources in
  let ids = Hashtbl.create 262144 and declared = Dynarray.create () in
  Iarray.iter (fun (src : source) ->
    Iarray.iter (fun (key,_,_) ->
      if not (Hashtbl.mem ids key) then begin
        Hashtbl.add ids key (Dynarray.length declared); Dynarray.add_last declared key
      end) src.constants) sources;
  let names = { ids; declared = Dynarray.length declared; extra = Hashtbl.create 16;
                extra_names = Dynarray.create (); params = Hashtbl.create 64;
                param_names = Dynarray.create (); lock = Mutex.create () } in
  phase "names";
  let pool = { lock = Mutex.create (); free = [] } in
  let segments = Parallel.init ~jobs ~grain:1 count (fun i -> decode pool names i (Iarray.get sources i)) in
  pool.free <- [];
  phase "decode";
  (* Lay the segments end to end. *)
  let bases f =
    let b = Array.make (count + 1) 0 in
    for i = 0 to count - 1 do b.(i+1) <- b.(i) + f (Iarray.get segments i) done; b in
  let node_base = bases (fun s -> s.nodes.len / S.width)
  and level_base = bases (fun s -> s.levels.len / 3)
  and list_base = bases (fun s -> Dynarray.length s.lists)
  and nat_base = bases (fun s -> Dynarray.length s.nats)
  and str_base = bases (fun s -> Dynarray.length s.strs)
  and proof_base = bases (fun s -> Array.length s.proofs) in
  if node_base.(count) > S.max_terms then fail "more than %d terms" S.max_terms;
  let nodes = Ints.reserve (S.width * S.max_terms) in
  let levels = Array.make (3 * level_base.(count)) 0 in
  let lists = Array.make list_base.(count) [||] in
  let nats = Array.make nat_base.(count) Z.zero and strs = Array.make str_base.(count) "" in
  ignore (Parallel.init ~jobs ~grain:1 count (fun m ->
    let s = Iarray.get segments m in
    let tb = node_base.(m) and lb = level_base.(m) and ub = list_base.(m) in
    let lvl x = if x = 0 then 0 else lb + x and lst x = if x = 0 then 0 else ub + x in
    let src = s.nodes.data in
    for i = 0 to s.nodes.len / S.width - 1 do
      let p = S.width * i and q = S.width * (tb + i) in
      let h = src.S.%(p) and a = src.S.%(p+1) and b = src.S.%(p+2) and c = src.S.%(p+3) in
      let k = h land 15 in
      let a,b,c =
        if k = S.app then tb + a,tb + b,c
        else if k = S.lam || k = S.pi then tb + a,tb + b,0
        else if k = S.const then a,lst b,0
        else if k = S.sort then lvl a,0,0
        else if k = S.let_ then tb + a,tb + b,tb + c
        else if k = S.proj then a,b,tb + c
        else if k = S.nat then nat_base.(m) + a,0,0
        else if k = S.str then str_base.(m) + a,0,0
        else a,0,0 in
      Ints.set nodes q h; Ints.set nodes (q+1) a; Ints.set nodes (q+2) b;
      Ints.set nodes (q+3) c; Ints.set nodes (q+4) src.S.%(p+4)
    done;
    for i = 1 to s.levels.len / 3 - 1 do
      let p = 3 * i and q = 3 * (lb + i) in
      let k = s.levels.data.S.%(p) in
      levels.(q) <- k;
      if k = S.param then levels.(q+1) <- s.levels.data.S.%(p+1)
      else begin levels.(q+1) <- lvl s.levels.data.S.%(p+1); levels.(q+2) <- lvl s.levels.data.S.%(p+2) end
    done;
    Dynarray.iteri (fun i xs -> if i > 0 then lists.(ub + i) <- Array.map lvl xs) s.lists;
    Dynarray.iteri (fun i n -> nats.(nat_base.(m) + i) <- n) s.nats;
    Dynarray.iteri (fun i x -> strs.(str_base.(m) + i) <- x) s.strs));
  phase "assemble";
  let total = names.declared + Dynarray.length names.extra_names in
  let name_of i =
    if i < names.declared then Dynarray.get declared i
    else Dynarray.get names.extra_names (i - names.declared) in
  (* Move an entry's terms to their place in the whole. *)
  let placed (e : entry) =
    let tb = node_base.(e.owner) in
    let kind = match e.kind with
      | S.Defn { value; rank } -> S.Defn { value = tb + value; rank }
      | Thm j -> Thm (proof_base.(e.owner) + j)
      | Opaque v -> Opaque (tb + v)
      | Rec r -> Rec { r with rules = Array.map (fun (x : S.rule) -> { x with rhs = tb + x.rhs }) r.rules }
      | k -> k in
    { e with ty = tb + e.ty; kind } in
  let chosen : entry option array = Array.make total None in
  let type_of i = Option.map (fun e -> e.ty) chosen.(i) in
  (* Lean.Environment.subsumesInfo only merges duplicate axioms whose
     types have an already-known proposition as fully applied head. *)
  let proposition ty =
    let kind t = Ints.get nodes (S.width*t) land 15 in
    let rec strip t = if kind t = S.pi then strip (Ints.get nodes (S.width*t+2)) else t in
    let rec spine t n = if kind t = S.app then spine (Ints.get nodes (S.width*t+1)) (n+1) else t,n in
    let h,n = spine (strip ty) 0 in
    kind h = S.const && match type_of (Ints.get nodes (S.width*h+1)) with
    | None -> false
    | Some ty ->
        let rec result t n =
          if n = 0 then kind t = S.sort && Ints.get nodes (S.width*t+1) = 0
          else kind t = S.pi && result (Ints.get nodes (S.width*t+2)) (n-1) in
        result ty n in
  let subsumes (a : entry) (b : entry) =
    a.safety = Safe && b.safety = Safe && a.params = b.params
    && same nodes levels lists nats strs a.ty b.ty
    && match a.kind,b.kind with
    | S.Thm _,S.Thm _ -> a.all = b.all
    | S.Thm _,S.Axiom -> a.all = [|a.id|]
    | S.Axiom,S.Axiom -> proposition a.ty
    | _ -> false in
  let roots = Dynarray.create () in
  Iarray.iter (fun s -> Array.iter (fun (e : entry) ->
    let e = placed e in
    match chosen.(e.id) with
    | None ->
        chosen.(e.id) <- Some e;
        Dynarray.add_last roots e.id
    | Some old ->
        (* Of two that subsume each other (a theorem realized in two
           modules), the first is kept: its proof's dependencies, taken
           relative to its own module (see [dependencies]), are complete
           where it is visited, its module's turn. *)
        if subsumes old e then ()
        else if subsumes e old then chosen.(e.id) <- Some e
        else fail "conflicting imported declaration %s" (name_of e.id)) s.entries) segments;
  phase "choose";
  let find i = match chosen.(i) with
    | None -> fail "unknown olean declaration %s" (name_of i)
    | Some e -> e in
  let named s = match Hashtbl.find_opt ids s with
    | Some i -> i | None -> fail "unknown olean declaration %s" s in
  (* An inductive block is checked as a whole: its types, then their
     constructors, then its recursors. *)
  let inductives all =
    if Array.length all = 0 then fail "empty inductive group";
    let types = Array.to_list (Array.map find all) in
    let ctors = List.concat_map (fun (t : entry) ->
      match t.kind with
      | S.Induct k when k.all = all ->
          List.mapi (fun i c ->
            let e = find c in
            match e.kind with
            | S.Ctor v when v.parent = t.id && v.index = i -> e
            | _ -> fail "invalid constructor %s of %s" (name_of c) (name_of t.id))
            (Array.to_list k.ctors)
      | _ -> fail "inconsistent inductive group %s" (name_of t.id)) types in
    let nested = match (List.hd types).kind with S.Induct k -> k.nested | _ -> assert false in
    let recursor s =
      let e = find (named s) in
      match e.kind with
      | S.Rec k when k.all = all -> e
      | _ -> fail "invalid recursor %s" s in
    let first = name_of all.(0) in
    types @ ctors
    @ List.map (fun t -> recursor (name_of t ^ ".rec")) (Array.to_list all)
    @ List.init nested (fun i -> recursor (Printf.sprintf "%s.rec_%d" first (i+1))) in
  let package (e : entry) =
    let group = match e.kind with
      | S.Induct k -> inductives k.all
      | Rec k -> inductives k.all
      | Ctor k ->
          (match (find k.parent).kind with
           | S.Induct t -> inductives t.all
           | _ -> fail "invalid inductive parent %s" (name_of k.parent))
      | Quot _ ->
          List.map (fun s ->
            let q = find (named s) in
            (match q.kind with S.Quot _ -> () | _ -> fail "invalid quotient package");
            q) ["Quot";"Quot.mk";"Quot.lift";"Quot.ind"]
      | (Defn _ | Opaque _ | Thm _ | Axiom) when e.safety <> Safe && Array.length e.all > 0 ->
          (* Lean adds unsafe and partial definitions as a block: the
             headers, then the values, which may mention each other. *)
          List.map (fun i ->
            let m = find i in
            if m.safety <> e.safety || m.all <> e.all then
              fail "inconsistent mutual block at %s" (name_of i);
            m) (Array.to_list e.all)
      | _ -> [e] in
    if not (List.exists (fun x -> x == e) group) then fail "orphaned block member %s" (name_of e.id);
    group in
  let state = Bytes.make total '\000' and line = ref 0 in
  let lines = Array.make total max_int and order = Dynarray.create () in
  let emit block =
    incr line;
    List.iter (fun (e : entry) ->
      Bytes.set state e.id '\002'; lines.(e.id) <- !line; Dynarray.add_last order e.id) block in
  let rec visit i =
    match Bytes.get state i with
    | '\002' -> ()
    | '\001' -> fail "cyclic definition involving %s" (name_of i)
    | _ ->
        let e = find i in
        let group = package e in
        List.iter (fun (x : entry) ->
          if Bytes.get state x.id <> '\000' then fail "overlapping declaration group at %s" (name_of x.id);
          Bytes.set state x.id '\001') group;
        let quot = match e.kind with S.Quot _ -> true | _ -> false in
        if quot then visit (named "Eq");
        List.iter (fun (x : entry) ->
          Array.iter (fun dep ->
            if not (List.exists (fun (m : entry) -> m.id = dep) group) then visit dep) x.deps) group;
        if quot then List.iter (fun x -> emit [x]) group else emit group in
  Dynarray.iter visit roots;
  phase "order";
  (* By term, the last line a constant it mentions is on, so that the
     kernel's rule that a declaration mentions only earlier lines holds
     whatever its caches answer ([Nbe.closed]): inference tests the line
     of a constant only on a cache miss, and its caches outlive a
     declaration. Kept for every term id: workers write the [latest] of
     the proof terms they decode. Within a module, a term's operands
     come before it. *)
  let latest = Ints.reserve S.max_terms in
  let line c = min lines.(c) 0x3FFFFFFF in
  let line_named s = match Hashtbl.find_opt ids s with Some c -> line c | None -> 0x3FFFFFFF in
  let nat_line = line_named "Nat"
  and str_line = List.fold_left (fun l s -> max l (line_named s)) 0 string_constants in
  let late k a b c =
    if k = S.const then line a
    else if k = S.app || k = S.lam || k = S.pi then max (Ints.get latest a) (Ints.get latest b)
    else if k = S.let_ then max (Ints.get latest a) (max (Ints.get latest b) (Ints.get latest c))
    else if k = S.proj then max (line a) (Ints.get latest c)
    else if k = S.nat then nat_line
    else if k = S.str then str_line
    else 0 in
  ignore (Parallel.init ~jobs ~grain:1 count (fun m ->
    for i = node_base.(m) to node_base.(m+1) - 1 do
      let p = S.width * i in
      Ints.set latest i (late (Ints.get nodes p land 15) (Ints.get nodes (p+1))
                           (Ints.get nodes (p+2)) (Ints.get nodes (p+3)))
    done));
  phase "latest";
  let scopes = Hashtbl.create 64 in
  let decls = Array.init total (fun i ->
    match chosen.(i) with
    | Some e ->
        let scope = match Hashtbl.find_opt scopes e.params with
          | Some s -> s
          | None -> let s = Hashtbl.length scopes + 1 in Hashtbl.add scopes e.params s; s in
        let kind = match e.kind with
          | S.Rec r when Array.length r.rules > 0 ->
              let major = match chosen.(r.rules.(0).ctor) with
                | Some { kind = S.Ctor k; _ } -> k.parent
                | _ -> -1 in
              S.Rec { r with major }
          | k -> k in
        let safety = match e.safety with Safe -> S.safe | Partial -> S.partial | Unsafe -> S.unsafe in
        { S.name = name_of i; params = e.params; scope; ty = e.ty; kind; line = lines.(i); safety }
    | None -> { S.name = name_of i; params = [||]; scope = 0; ty = 0; kind = Unusable "unknown constant"; line = max_int; safety = S.safe }) in
  (* The proofs stay in their files, read again by the workers that
     check or unfold their theorems. A module's pages are given back
     once the check of every theorem it declares has decoded its proof;
     a module none of whose proofs was chosen is given back now. *)
  let proofs = Array.make proof_base.(count) { S.source = 0; root = 0; size = 0 } in
  Iarray.iteri (fun m s -> Array.iteri (fun j (root,size) ->
    proofs.(proof_base.(m) + j) <- { S.source = m; root; size }) s.proofs) segments;
  let left = Array.make count 0 in
  Array.iter (fun (d : S.decl) -> match d.kind with
    | S.Thm p -> left.(proofs.(p).source) <- left.(proofs.(p).source) + 1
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
  let decode ?trace store arena (pr : S.proof) =
    let o = images.(pr.source) in
    let pages = S.pages arena pr.source (words o lsr S.page_bits + 1) in
    let a = readers.(pr.source) in
    enter a;
    Fun.protect ~finally:(fun () -> Atomic.decr a) (fun () ->
      Proof.expr o { store; arena; o; pages; known = Iarray.get known pr.source; params = names.params; late;
                     trace } pr.root) in
  let checked (pr : S.proof) =
    (* Other domains may still decode this module's proofs (unfolding
       one of its theorems): its pages are given back with them shut out. *)
    if Atomic.fetch_and_add left.(pr.source) (-1) = 1 then begin
      let a = readers.(pr.source) in
      seize a;
      Fun.protect ~finally:(fun () -> Atomic.set a 0) (fun () -> drop images.(pr.source).img)
    end in
  phase "decls";
  let constant s = Option.value ~default:(-1) (Hashtbl.find_opt ids s) in
  let cases = S.cases_of nodes decls in
  let terms = node_base.(count) in
  let store =
    { S.nodes; terms; latest; levels; lists; nats; strs; params = Dynarray.to_array names.param_names; decls;
      order = Dynarray.to_array order; ids; ops = S.operations decls; cases; matchers = S.matchers_of nodes decls cases;
      known = S.known constant; proofs; chunks = S.chunks terms; decode = (fun s a p -> decode s a p); checked } in
  store,
  { traced = (fun trace arena pr -> decode ~trace store arena pr);
    release = (fun () ->
      Array.iter (fun o -> release o.img) images;
      Ints.unreserve nodes; Ints.unreserve latest) }
