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

type decoder = {
  src : source;
  names : names;
  parts : part array;
  memo : Ints.t;                    (* local term id + 1 at each object word of every part *)
  starts : int array;               (* where each part's words start in memo *)
  constants : (int,int) Hashtbl.t;  (* Name object -> constant *)
  local_params : (string,int) Hashtbl.t;
  level_at : (int,int) Hashtbl.t;
  level_ids : (int * int * int,int) Hashtbl.t;
  list_ids : (int list,int) Hashtbl.t;
  seg_nodes : S.buffer;
  seg_levels : S.buffer;
  seg_lists : int array Dynarray.t;
  seg_nats : Z.t Dynarray.t;
  seg_strs : string Dynarray.t;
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
  let parts = Array.of_list src.names.ctx in
  let starts = Array.make (Array.length parts + 1) 0 in
  Array.iteri (fun i p -> starts.(i+1) <- starts.(i) + size p.data / 8 + 1) parts;
  let d = {
    src; names; parts; starts;
    memo = take pool starts.(Array.length parts);
    constants = Hashtbl.create 256; local_params = Hashtbl.create 8;
    level_at = Hashtbl.create 64; level_ids = Hashtbl.create 64; list_ids = Hashtbl.create 64;
    (* About one node word for every eight bytes of expressions. *)
    seg_nodes = S.buffer ~capacity:(Array.fold_left (fun n p -> n + size p.data / 12) 0 parts) ();
    seg_levels = S.buffer (); seg_lists = Dynarray.create ();
    seg_nats = Dynarray.create (); seg_strs = Dynarray.create () } in
  (* Level 0 is zero and list 0 is empty in every segment. *)
  S.push3 d.seg_levels S.zero 0 0;
  Hashtbl.add d.level_ids (S.zero,0,0) 0;
  Dynarray.add_last d.seg_lists [||]; Hashtbl.add d.list_ids [] 0;
  d

(* Where an object is: its part's number above bit 40 and its byte
   offset there. Every kind of object has its own addresses, so one
   array per part, indexed by offset, remembers what each decoded to. *)
let where d p =
  let parts = d.parts in
  let k = ref 0 in
  while
    let q = Array.unsafe_get parts !k in
    let i = p - q.base in
    i < q.first || i > q.limit - 8
  do
    incr k;
    if !k = Array.length parts then fail "address outside compacted regions: 0x%x" p
  done;
  let pos = p - parts.(!k).base in
  if pos land 7 <> 0 then fail "unaligned object address 0x%x" p;
  (!k lsl 40) lor pos

let[@inline] recall d at = Ints.get d.memo (Array.unsafe_get d.starts (at lsr 40) + (at land 0xFFFFFFFFFF) lsr 3)
let[@inline] remember d at v = Ints.set d.memo (Array.unsafe_get d.starts (at lsr 40) + (at land 0xFFFFFFFFFF) lsr 3) v

let const_at d ptr =
  let at = where d ptr in
  let m = recall d at in
  if m > 0 then m - 1 else begin
    let i = constant d.names (name d.src.names ptr) in
    remember d at (i + 1); i
  end

let param_of d s =
  match Hashtbl.find_opt d.local_params s with
  | Some i -> i
  | None -> let i = param d.names s in Hashtbl.add d.local_params s i; i

let level_node d k a b =
  match Hashtbl.find_opt d.level_ids (k,a,b) with
  | Some i -> i
  | None ->
      let i = d.seg_levels.len / 3 in
      S.push3 d.seg_levels k a b;
      Hashtbl.add d.level_ids (k,a,b) i; i

let rec level d p =
  if p = 1 then 0 else
  let at = where d p in
  let m = recall d at in
  if m > 0 then m - 1 else begin
      let o = locate d.src.names.ctx p in
      let child i = level d (field o i) in
      let l = match o.tag,o.fields with
        | 0,0 -> 0
        | 1,1 -> level_node d S.succ (child 0) 0
        | 2,2 -> let a = child 0 in level_node d S.max a (child 1)
        | 3,2 -> let a = child 0 in level_node d S.imax a (child 1)
        | 4,1 -> level_node d S.param (param_of d (name d.src.names (field o 0))) 0
        | _ -> fail "invalid level at 0x%x" p in
      remember d at (l + 1); l
  end

let level_list d ptr =
  if ptr = 1 then 0 else
  let at = where d ptr in
  let m = recall d at in
  if m > 0 then m - 1 else begin
    let key = list d.src.names.ctx (level d) ptr in
    let i = match Hashtbl.find_opt d.list_ids key with
      | Some i -> i
      | None ->
          let i = Dynarray.length d.seg_lists in
          Dynarray.add_last d.seg_lists (Array.of_list key); Hashtbl.add d.list_ids key i; i in
    remember d at (i + 1); i
  end

let part_index d (region : part) =
  let rec go i = if d.parts.(i) == region then i else go (i+1) in
  go 0

let rec expr d p =
  let img = d.src.names.ctx in
  let at = where d p in
  let m = recall d at in
  if m > 0 then m - 1
  else begin
    (* The object is read in place: no record is made for it. *)
    let part = d.parts.(at lsr 40) and pos = at land 0xFFFFFFFFFF in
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
    let nodes = d.seg_nodes in
    let head i = nodes.data.S.%(S.width*i) and support i = nodes.data.S.%(S.width*i+4) in
    let loose i = head i lsr S.range_shift and poly i = head i land 16 in
    let add k a b c range flag mask =
      let i = nodes.len / S.width in
      S.push5 nodes (k lor flag lor (range lsl S.range_shift)) a b c mask; i in
    let r = match tag,fields with
      | 0,1 ->
          let i = small 0 in
          add S.bound i 0 0 (i+1) 0 (if i >= 30 then S.beyond else 1 lsl i)
      | 3,1 -> add S.sort (level d (field 0)) 0 0 0 16 0
      | 4,2 ->
          let c = const_at d (field 0) in
          let us = level_list d (field 1) in
          add S.const c us 0 0 (if us = 0 then 0 else 16) 0
      | 5,2 ->
          let f = expr d (field 0) in
          let x = expr d (field 1) in
          (* The third word of an application is its spine length. *)
          let fp = S.width * f in
          let len = if nodes.data.S.%(fp) land 15 = S.app then nodes.data.S.%(fp+3) + 1 else 1 in
          add S.app f x len (max (loose f) (loose x)) (poly f lor poly x) (support f lor support x)
      | (6|7),3 ->
          if byte 8 > 3 then fail "invalid binder info";
          let dom = expr d (field 1) in
          let body = expr d (field 2) in
          add (if tag = 6 then S.lam else S.pi) dom body 0
            (max (loose dom) (loose body - 1)) (poly dom lor poly body)
            (support dom lor S.under (support body))
      | 8,4 ->
          if byte 8 > 1 then fail "invalid boolean at 0x%x" p;
          let ty = expr d (field 1) in
          let v = expr d (field 2) in
          let body = expr d (field 3) in
          add S.let_ ty v body (max (loose v) (max (loose ty) (loose body - 1)))
            (poly ty lor poly v lor poly body)
            (support ty lor support v lor S.under (support body))
      | 9,1 ->
          let lit = locate img (field 0) in
          (match lit.tag,lit.fields with
           | 0,1 ->
               Dynarray.add_last d.seg_nats (literal_nat img lit);
               add S.nat (Dynarray.length d.seg_nats - 1) 0 0 0 0 0
           | 1,1 ->
               Dynarray.add_last d.seg_strs (string img (Compact.field lit 0));
               add S.str (Dynarray.length d.seg_strs - 1) 0 0 0 0 0
           | _ -> fail "invalid literal at 0x%x" p)
      | 10,2 -> expr d (field 1)
      | 11,3 ->
          let s = const_at d (field 0) in
          let x = expr d (field 2) in
          add S.proj s (small 1) x (loose x) (poly x) (support x)
      | _ -> fail "invalid or open Expr %d/%d at 0x%x" tag fields p in
    remember d at (r + 1); r
  end

let entry d owner (key,ptr,internal) =
  let s = d.src.names in
  let h = header d.src ptr in
  let id = constant d.names key in
  begin
    let v = h.value in
    let consts ptr = Array.of_list (list s.ctx (const_at d) ptr) in
    let cv = ctor s.ctx (field v 0) 3 in
    let own = name s (field cv 0) in
    if own <> key || own = "" then fail "invalid constant key %s for %s" key own;
    let params = list s.ctx (name s) (field cv 1) in
    if List.length params <> List.length (List.sort_uniq String.compare params) then
      fail "duplicate universe parameter";
    let params = Array.of_list (List.map (param_of d) params) in
    let root p = expr d p in
    let ty = root (field cv 2) in
    let nat = small v in
    let kind,all = match h.tag with
      | 0 -> S.Axiom,[||]
      | 1 ->
          let value = root (field v 1) in
          S.Defn { value; rank = hints s.ctx (field v 2) },consts (field v 3)
      | 2 -> S.Thm (root (field v 1)),consts (field v 2)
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
          S.Ctor { parent = const_at d (field v 1); index = nat 2; params = nat 3; fields = nat 4 },[||]
      | 7 ->
          let rule ptr =
            let o = ctor s.ctx ptr 3 in
            { S.ctor = const_at d (field o 0); fields = small o 1; rhs = root (field o 2) } in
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

let dependencies d stamp mentioned literal serial (e : entry) =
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
      else if k = S.str then (known "String"; known "Char.ofNat"; known "String.ofList")
    end in
  visit e.ty;
  (match e.kind with
   | S.Defn { value; _ } | Thm value | Opaque value -> visit value
   | Rec r -> Array.iter (fun (rule : S.rule) -> visit rule.rhs) r.rules
   | _ -> ());
  e.deps <- Dynarray.to_array found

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
    Array.iteri (fun i e -> dependencies d stamp mentioned literal (first + i + 1) e) entries;
    give pool d.memo;
    (* Decoded terms keep nothing of the files: this module's parts are
       read by no one else, so they are given back now. *)
    release src.names.ctx;
    { nodes = d.seg_nodes; levels = d.seg_levels; lists = d.seg_lists; nats = d.seg_nats;
      strs = d.seg_strs; entries })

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

let load ~jobs ?(includes=[]) path =
  let t0 = Unix.gettimeofday () in
  let phase = if Sys.getenv_opt "LEANOX_STATS" = None then fun _ -> () else
    let last = ref t0 in fun what -> let now = Unix.gettimeofday () in Printf.eprintf "  %-10s %.3fs\n" what (now -. !last); last := now in
  let path = Unix.realpath path in
  let graph = Olean.closure ~jobs ~dirs:(Olean.search_path path includes) [path] in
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
  and str_base = bases (fun s -> Dynarray.length s.strs) in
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
      | Thm v -> Thm (tb + v)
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
        if subsumes e old then chosen.(e.id) <- Some e
        else if not (subsumes old e) then fail "conflicting imported declaration %s" (name_of e.id)) s.entries) segments;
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
  phase "decls";
  let constant s = Option.value ~default:(-1) (Hashtbl.find_opt ids s) in
  let cases = S.cases_of nodes decls in
  { S.nodes; latest = Ints.make 0 0; levels; lists; nats; strs; params = Dynarray.to_array names.param_names; decls;
    order = Dynarray.to_array order; ids; ops = S.operations decls; cases; matchers = S.matchers_of nodes decls cases; known = S.known constant }
