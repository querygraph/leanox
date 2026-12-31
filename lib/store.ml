(* The frozen terms of an environment as flat integer arrays. Every
   domain reads them without synchronization and the collector never
   traces them. A term, level, level list or constant is an index.

   A term takes seven words: a head, three operands, a support mask in
   two halves with the term's first copy between them (see Copies),
   itself when no other is known.
   The head packs the kind in bits 0-3, a flag in bit 4 that is set when
   the term mentions a universe level, and from bit 6 up the loose bound
   variable range (zero for a closed term). Bit 5 is not used. Bit i of the support mask is set when
   the term mentions loose bound variable i. Bit 60 stands for every
   variable from 60 up. Every word fits in 32 bits. *)
type rule = { ctor : int; fields : int; rhs : int }
type kind =
  | Axiom
  | Defn of { value : int; rank : int }
  | Thm of int              (* its proof, by index into [proofs] *)
  | Opaque of int
  | Induct of { params : int; indices : int; ctors : int array; recursive : bool;
                all : int array; nested : int; features : Edition.features }
  | Ctor of { parent : int; index : int; params : int; fields : int; annotated : int list }  (* as in Env *)
  | Rec of { params : int; indices : int; prefix : int; k : bool; rules : rule array;
             major : int; all : int array; motives : int; minors : int }
  | Quot of int
  | Unusable of string     (* named but not checkable, with the reason *)
(* How far a declaration is trusted. One may mention only declarations
   at its own level or below: nothing safe mentions a partial or unsafe
   one, and nothing partial an unsafe one. *)
let safe = 0 and partial = 1 and unsafe = 2

type decl = { name : string; params : int array; scope : int; ty : int; kind : kind; line : int;
              safety : int }

type known = {
  nat : int; nat_zero : int; nat_succ : int; string : int; string_of_list : int;
  char : int; char_of_nat : int; list_nil : int; list_cons : int;
  byte_array : int; array_mk : int; uint8 : int; uint8_of_nat : int;
  bool_true : int; bool_false : int; eager_reduce : int;
}

(* A definition that is a case analysis: its recursor, and how many
   arguments it takes before the minor premise it picks is applied. *)
type cases = { recursor : int; arity : int }
(* A definition whose body, under [arity] lambdas, is a casesOn applied
   to the terms [args]. *)
type matcher = { cases_on : int; arity : int; args : int array }
(* A definition whose body, under [arity] lambdas, is a projection of its
   variable [from], as those are that a structure command makes, or a
   constructor of [parent] applied to its parameters and [fields], as an
   instance is. *)
type shape =
  | Getter of { arity : int; parent : int; index : int; from : int }
  | Maker of { arity : int; parent : int; fields : int array }

(* A growing run of 32-bit words off the heap. Filling one does not
   wake the collector, and a store there needs no memory barrier. *)
type buffer = { mutable data : Ints.t; mutable len : int }

(* A theorem's proof. Proofs are most of an environment and each is
   read about once, by the check of its theorem, so a loader may leave
   them in their files: [source] is then the module the proof is read
   from and [root] its object there (for a store mapped from its cache,
   Store_cache, the proof's own index, naming its block), decoded or
   relocated on demand into the arena of the worker that needs it. With
   [source] negative, [root] is a term of the store. [size] is about how
   many terms the proof takes. *)
type proof = { source : int; root : int; size : int }

(* The term ids above a store's terms, handed out in chunks. A worker
   writes only into chunks it holds and gives them back when its session
   ends; no other domain reads them meanwhile. *)
type chunks = { next : int Atomic.t; lock : Mutex.t; mutable free : int list }

type nat_op = NotArithmetic | Successor | Binary of Primitive.operation
  | Byte_count | Byte_at   (* on a byte array literal, from 4.38 *)

type t = {
  edition : Edition.t;              (* whose rules check it *)
  nodes : Ints.t;
  terms : int;                      (* the store's terms; ids from here are chunks *)
  (* By term, the last line on which a constant it mentions is declared
     (for a literal, the constants it stands for). A store loaded from
     .olean files keeps it for every term id: a worker writes it for the
     proof terms it decodes. One read from an export in one pass has it
     only where it can matter (Export_store.latest_lines), else zero. *)
  latest : Ints.t;
  levels : int array;               (* three words: kind, two operands *)
  lists : int array array;          (* level lists *)
  nats : Z.t array;
  strs : string array;
  params : string array;            (* universe parameter names *)
  decls : decl array;               (* by constant *)
  order : int array;                (* the constants to check, dependencies first *)
  ids : (string,int) Hashtbl.t;     (* constants by name *)
  files : string array;             (* the .olean files read; none for an export *)
  home : int array;                 (* by constant, the file it was taken from *)
  spans : (int * int) array;        (* by file, its first term and the end of its terms *)
  ops : nat_op array;   (* native Nat operations by constant *)
  cases : cases option array;       (* by constant, see cases_of *)
  matchers : matcher option array;  (* by constant, see matchers_of *)
  shapes : shape option array;      (* by constant, see shapes_of *)
  known : known;
  proofs : proof array;
  chunks : chunks;
  (* Decode a proof left in its file (or relocate its cached block)
     into an arena; and note that its
     theorem's check has decoded it, so that the file's pages may go
     once every proof there has been. *)
  decode : t -> arena -> proof -> int;
  checked : proof -> unit;
}

(* What a worker decodes from the files in one session: proof terms in
   the chunks it holds, and the levels, level lists, literals and
   universe names they introduce, numbered after the store's own. All
   of it is forgotten, and the chunks given back, when the session ends. *)
and arena = {
  mutable next : int;               (* the next free id of the current chunk *)
  mutable stop : int;
  mutable held : int list;          (* where the chunks held start *)
  (* By source module and page of its object words, what each object
     decoded to, + 1: pages are made as the session reads the module. *)
  mutable pages : Ints.t array array;
  mutable touched : int list;       (* the modules with pages *)
  mutable spare : Ints.t list;      (* pages of earlier sessions *)
  decoded : Int_table.t;            (* by proof, its term *)
  alevels : buffer;
  level_ids : Int_table.t;
  alists : int array Dynarray.t;
  list_ids : (int list,int) Hashtbl.t;
  anats : Z.t Dynarray.t;
  astrs : string Dynarray.t;
  aparams : string Dynarray.t;
  param_ids : (string,int) Hashtbl.t;
}

let bound = 0 and sort = 1 and const = 2 and app = 3 and lam = 4 and pi = 5
and let_ = 6 and nat = 7 and str = 8 and proj = 9 and bytes = 10

(* The constants a literal of kind [k] stands for. Until 4.37 a string
   is [String.ofList] of a list of [Char.ofNat] applications. From 4.38
   its first field is the byte array of its UTF-8 encoding, whose data
   is an array of [UInt8.ofNat] applications. *)
let literal_constants (edition : Edition.t) k =
  if k = nat then ["Nat"]
  else if k = str then (match edition with
    | Lean_4_37 -> ["String";"Char.ofNat";"String.ofList"]
    | Lean_4_38 -> ["String"])
  else if k = bytes then ["ByteArray";"UInt8.ofNat"]
  else []
let width = 7

(* Which operands are references is a property of the term layout.
   Placing module segments, writing proof blocks and relocating them
   use different maps over the same operands. The third operand of
   an application is a length, and constant ids are already global. *)
let[@inline always] map_operands ~term ~level ~levels ~nat:literal ~str:text k x y z =
  if k = app || k = lam || k = pi then #(term x,term y,z)
  else if k = let_ then #(term x,term y,term z)
  else if k = const then #(x,levels y,z)
  else if k = sort then #(level x,y,z)
  else if k = proj then #(x,y,term z)
  else if k = nat then #(literal x,y,z)
  else if k = str || k = bytes then #(text x,y,z)
  else #(x,y,z)

(* Term ids are 32-bit: the term array of a store is a reservation for
   all of them, the store's terms first. Ids above the store's are free
   for workers to claim (Store.Chunks), so every domain reads every term
   of the one array with one read. *)
let max_terms = 1 lsl 31 - 1
let range_shift = 6

(* A support mask has a bit for each variable below [near]. The next bit
   stands for all others. It takes two words: 30 bits, and the 31 above. *)
let near = 60
let beyond = 1 lsl near
let[@inline] low_support m = m land (1 lsl 30 - 1) and[@inline] high_support m = m lsr 30
let[@inline always] support word t = word t 4 lor (word t 6 lsl 30)

(* Ints.get sign-extends each word. Check the input at the leaves,
   before narrowing it. All enclosing terms can only preserve or
   decrease the largest loose range of their children. *)
let max_operand = Int32.to_int Int32.max_int
let[@inline] bound_support i =
  if i < 0 || i >= max_operand lsr range_shift then
    failwith "bound variable range exceeds the term header";
  if i >= near then beyond else 1 lsl i

let[@inline] projection_index i =
  if i < 0 || i > max_operand then failwith "invalid projection index";
  i

(* The support of a binder body seen from outside the binder. *)
let under m = if m land beyond <> 0 then (m lsr 1) lor beyond lor (beyond lsr 1) else m lsr 1

(* The numbers of all else than terms, and lines, are below [most]. A
   worker numbers its own after the store's, so with [most] of each the
   sum still fits 32 bits. [numbered] is the number of the next thing
   after [n] of a kind. *)
let most = 1 lsl 30
let numbered what n =
  if n >= most then failwith ("too many " ^ what ^ " to number"); n
let next what xs = numbered what (Dynarray.length xs)

let zero = 0 and succ = 1 and max = 2 and imax = 3 and param = 4

let ( .%() ) = Ints.get and ( .%()<- ) = Ints.set
let buffer ?(capacity=1024) () = { data = Ints.make (Stdlib.max 16 capacity) 0; len = 0 }
(* A buffer in reserved address space, for one whose bound is known but
   loose: a page takes memory only once written, and it grows past the
   bound like any other. *)
let reserved capacity = { data = Ints.reserve (Stdlib.max 16 capacity); len = 0 }
(* Give a buffer's array back now, leaving the buffer empty. *)
let release b = let data = b.data in b.data <- Ints.make 0 0; b.len <- 0; Ints.free data
let room b n = if b.len + n > Ints.length b.data then b.data <- Ints.grow b.data n 0
let push b x = room b 1; b.data.%(b.len) <- x; b.len <- b.len + 1
let push3 b x y z =
  room b 3;
  let data = b.data and p = b.len in
  data.%(p) <- x; data.%(p+1) <- y; data.%(p+2) <- z; b.len <- p + 3
(* A term of a segment or a block. Its first copy is found in the store. *)
let push_term b x y z u v =
  room b width;
  let data = b.data and p = b.len in
  data.%(p) <- x; data.%(p+1) <- y; data.%(p+2) <- z; data.%(p+3) <- u; data.%(p+4) <- low_support v;
  data.%(p+5) <- 0; data.%(p+6) <- high_support v; b.len <- p + width

(* Term ids for workers: a chunk at a time, from those given back or
   else from one counter. Only the 32-bit id space itself is a limit. *)
let chunk = 1 lsl 16
let chunks terms = { next = Atomic.make terms; lock = Mutex.create (); free = [] }
let claim c =
  match Mutex.protect c.lock (fun () ->
    match c.free with x :: rest -> c.free <- rest; Some x | [] -> None) with
  | Some x -> x
  | None ->
      let x = Atomic.fetch_and_add c.next chunk in
      if x > max_terms - chunk then failwith "Store: the 2^31-1 term ids are exhausted";
      x

let page_bits = 8
let no_page = Ints.make 0 0
(* The pages of a module of [count] pages. *)
let pages a m count =
  if m >= Array.length a.pages then begin
    let b = Array.make (Stdlib.max (m + 1) (2 * Array.length a.pages)) [||] in
    Array.blit a.pages 0 b 0 (Array.length a.pages); a.pages <- b
  end;
  let d = a.pages.(m) in
  if Array.length d > 0 then d else begin
    let d = Array.make count no_page in
    a.pages.(m) <- d; a.touched <- m :: a.touched; d
  end
(* A page of zeros. *)
let page a =
  match a.spare with
  | p :: rest -> a.spare <- rest; Ints.fill p 0; p
  | [] -> Ints.make (1 lsl page_bits) 0

let arena () = {
  next = 0; stop = 0; held = [];
  pages = [||]; touched = []; spare = []; decoded = Int_table.create 8;
  alevels = buffer (); level_ids = Int_table.create 6;
  alists = Dynarray.create (); list_ids = Hashtbl.create 64;
  anats = Dynarray.create (); astrs = Dynarray.create ();
  aparams = Dynarray.create (); param_ids = Hashtbl.create 8 }

let next_chunk s a =
  let base = claim s.chunks in
  a.held <- base :: a.held;
  a.next <- base;
  a.stop <- base + chunk

(* The file decoder discovers one term at a time. *)
let alloc s a =
  if a.next = a.stop then next_chunk s a;
  let i = a.next in a.next <- i + 1; i

(* A cached proof has a known size. Reserve all its ids at once in
   exactly the order [alloc] would hand them out. The first run fills
   the current chunk. Every further run starts at a chunk boundary.
   There is no per-term relocation table. *)
type span = { start : int; first : int; rest : int array }

let reserve_terms s a n =
  if n < 0 then invalid_arg "Store.reserve_terms";
  if n > 0 && a.next = a.stop then next_chunk s a;
  let start = a.next in
  let first = min n (a.stop - start) in
  a.next <- start + first;
  let rest =
    if n = first then [||] else
    Array.init ((n - first + chunk - 1) / chunk) (fun i ->
      next_chunk s a;
      let base = a.next in
      a.next <- base + min chunk (n - first - i * chunk);
      base) in
  { start; first; rest }

let[@inline] span_id span i =
  if i < span.first then span.start + i else
  let j = i - span.first in
  span.rest.(j / chunk) + j mod chunk

(* All words of a term but its first copy. *)
let[@inline] write_words nodes id h x y z mask =
  let p = width * id in
  nodes.%(p) <- h;
  nodes.%(p+1) <- x;
  nodes.%(p+2) <- y;
  nodes.%(p+3) <- z;
  nodes.%(p+4) <- low_support mask;
  nodes.%(p+6) <- high_support mask

let[@inline] write_term nodes latest id h x y z mask line =
  write_words nodes id h x y z mask;
  nodes.%(width * id + 5) <- id;
  latest.%(id) <- line

let[@inline] set_term s id h x y z mask line =
  write_term s.nodes s.latest id h x y z mask line

(* Children already have their latest lines. The source supplies the
   lines of constants and of what a literal of a kind stands for. *)
let[@inline always] latest_line latest ~line ~literal k a b c =
  let max = Int.max in
  if k = const then line a
  else if k = app || k = lam || k = pi then max latest.%(a) latest.%(b)
  else if k = let_ then max latest.%(a) (max latest.%(b) latest.%(c))
  else if k = proj then max (line a) latest.%(c)
  else if k = nat || k = str || k = bytes then literal k
  else 0

(* The last session of a worker only needs to return its chunks. *)
let release_chunks s a =
  if a.held <> [] then
    Mutex.protect s.chunks.lock (fun () -> s.chunks.free <- List.rev_append a.held s.chunks.free);
  a.held <- []; a.next <- 0; a.stop <- 0

let clear s a =
  release_chunks s a;
  List.iter (fun m ->
    Array.iter (fun p -> if p != no_page then a.spare <- p :: a.spare) a.pages.(m);
    a.pages.(m) <- [||]) a.touched;
  a.touched <- []; Int_table.clear a.decoded;
  a.alevels.len <- 0; Int_table.clear a.level_ids;
  Dynarray.clear a.alists; Hashtbl.reset a.list_ids;
  Dynarray.clear a.anats; Dynarray.clear a.astrs;
  Dynarray.clear a.aparams; Hashtbl.reset a.param_ids

(* The arena's levels, lists, literals and universe names, numbered
   after the store's. Level 0 and list 0 are the store's. *)
let arena_level s a k x y =
  let r = Int_table.find a.level_ids k x y in
  if r >= 0 then r else begin
    let i = Array.length s.levels / 3 + numbered "levels" (a.alevels.len / 3) in
    push3 a.alevels k x y; Int_table.add a.level_ids k x y i; i
  end
let arena_list s a key =
  match Hashtbl.find_opt a.list_ids key with
  | Some i -> i
  | None ->
      let i = Array.length s.lists + next "level lists" a.alists in
      Dynarray.add_last a.alists (Array.of_list key); Hashtbl.add a.list_ids key i; i
let arena_nat s a n =
  let i = Array.length s.nats + next "numerals" a.anats in Dynarray.add_last a.anats n; i
let arena_str s a x =
  let i = Array.length s.strs + next "strings" a.astrs in Dynarray.add_last a.astrs x; i
let arena_param s a name =
  match Hashtbl.find_opt a.param_ids name with
  | Some i -> i
  | None ->
      let i = Array.length s.params + next "universe names" a.aparams in
      Dynarray.add_last a.aparams name; Hashtbl.add a.param_ids name i; i

(* What an inductive block says of itself is checked with the block. By
   then a worker on another declaration may have computed with it, so
   the counts have a bound from the start. Sums of them are small, and
   making room for that many binders is cheap. *)
let most_binders = 1 lsl 20
let bounded kind =
  let check n = if n < 0 || n > most_binders then failwith "a block with too many binders" in
  (match kind with
   | Induct k -> check k.params; check k.indices
   | Ctor k -> check k.params; check k.fields
   | Rec r ->
       List.iter check [r.params; r.indices; r.motives; r.minors];
       Array.iter (fun (rule : rule) -> check rule.fields) r.rules
   | _ -> ());
  kind

(* Terms hold these numbers in 32 bits, whoever made the store. *)
let check_numbers s =
  let check what n = if n > most then failwith ("too many " ^ what ^ " to number") in
  check "declarations" (Array.length s.decls);
  check "levels" (Array.length s.levels / 3); check "level lists" (Array.length s.lists);
  check "numerals" (Array.length s.nats); check "strings" (Array.length s.strs);
  check "universe names" (Array.length s.params)

(* Reading them: one test, for what is read rarely and remembered. *)
let[@inline] level_at s a l k =
  let n = Array.length s.levels in
  if 3 * l < n then Array.unsafe_get s.levels (3*l+k) else a.alevels.data.%(3*l-n+k)
let list_at s a i =
  let n = Array.length s.lists in if i < n then s.lists.(i) else Dynarray.get a.alists (i - n)
let nat_at s a i = let n = Array.length s.nats in if i < n then s.nats.(i) else Dynarray.get a.anats (i - n)
let str_at s a i = let n = Array.length s.strs in if i < n then s.strs.(i) else Dynarray.get a.astrs (i - n)
let param_at s a i =
  let n = Array.length s.params in if i < n then s.params.(i) else Dynarray.get a.aparams (i - n)

(* A theorem's proof term, decoded into the arena when it is not yet. *)
let proof s a p =
  let pr = s.proofs.(p) in
  if pr.source < 0 then pr.root else begin
    let r = Int_table.find a.decoded p 0 0 in
    if r >= 0 then r else begin
      let r = s.decode s a pr in
      Int_table.add a.decoded p 0 0 r; r
    end
  end
(* The check of theorem's own proof has decoded it. *)
let checked s p = let pr = s.proofs.(p) in if pr.source >= 0 then s.checked pr

(* A table by constant that continues [table], made for the first of
   DECLS, over the rest. *)
let continue ~jobs table f decls =
  let first = Array.length table in
  Parallel.init ~jobs ~grain:4096 (Array.length decls)
    (fun c -> if c < first then table.(c) else f c decls.(c))
  |> Iarray.to_array

let operations ?(jobs=1) ?(first=[||]) (edition : Edition.t) decls =
  continue ~jobs first (fun _ d ->
    if d.name = "Nat.succ" then Successor else
    match Primitive.binary d.name with
    | Some (_,op) -> Binary op
    | None ->
        match edition,d.name with
        | Lean_4_38,"ByteArray.size" -> Byte_count
        | Lean_4_38,"ByteArray.getAsNat!" -> Byte_at
        | _ -> NotArithmetic) decls

(* Is a definition a casesOn: lambdas over the parameters, motive,
   indices, major premise and minor premises, whose body is its recursor
   (with one motive) applied to them in the recursor's order, each minor
   premise wrapped in lambdas over exactly what the recursor's rule passes
   it (the fields, then an induction hypothesis per recursive field) and
   applied to the fields alone? Then, applied to enough arguments with
   the major premise a constructor, it is the picked minor premise
   applied to the fields and the arguments after: what unfolding, the
   rule and beta would give. The universe levels do not matter: they
   reach only the induction hypotheses, which the wrapper drops. Read
   from the value, not the name. *)
let kind_at nodes t = nodes.%(width*t) land 15 and op_at nodes t k = nodes.%(width*t+k)
(* A term under its leading lambdas, and how many there are. *)
let lambdas nodes t =
  let rec go t l = if kind_at nodes t = lam then go (op_at nodes t 2) (l + 1) else t, l in go t 0
(* An application's head and arguments. *)
let spine nodes t =
  let rec go t acc = if kind_at nodes t = app then go (op_at nodes t 1) (op_at nodes t 2 :: acc) else t, Array.of_list acc in
  go t []

let cases_of ?(jobs=1) ?(first=[||]) (nodes : Ints.t) decls =
  let kind = kind_at nodes and op = op_at nodes in
  let rec strip t n = if n > 0 && kind t = lam then strip (op t 2) (n - 1) else t, n in
  let lambdas = lambdas nodes and spine = spine nodes in
  let bv t i = kind t = bound && op t 1 = i in
  let shape value =
    let body, l = lambdas value in
    let f, args = spine body in
    if kind f <> const then None else
    let recursor = op f 1 in
    match decls.(recursor).kind with
    | Rec { params = np; indices = ni; motives = 1; minors = nm; rules; prefix; _ }
      when Array.length rules = nm && l = np + 1 + ni + 1 + nm && Array.length args = l ->
        let var pos = l - 1 - pos in
        let ok = ref true in
        for i = 0 to np do if not (bv args.(i) (var i)) then ok := false done;
        for k = 0 to ni do
          if not (bv args.(np + 1 + nm + k) (var (np + 1 + k))) then ok := false done;
        Array.iteri (fun j (r : rule) ->
          (* the rule's right-hand side: lambdas over the prefix and the
             fields, then the minor premise applied to what it takes *)
          let rhs, left = strip r.rhs (prefix + r.fields) in
          let _, passed = spine rhs in
          let a, k = lambdas args.(np + 1 + j) in
          let g, fs = spine a in
          if left <> 0 || k <> Array.length passed || Array.length fs <> r.fields
             || not (bv g (var (np + 1 + ni + 1 + j) + k))
          then ok := false
          else Array.iteri (fun i x -> if not (bv x (k - 1 - i)) then ok := false) fs) rules;
        if !ok then Some { recursor; arity = l } else None
    | _ -> None in
  continue ~jobs first (fun _ d -> match d.kind with Defn { value; _ } -> shape value | _ -> None) decls

(* Is a definition a matcher: lambdas over a casesOn applied to at least
   its arguments? Applied to enough arguments, only the casesOn's major
   premise and the minor premise it picks need values. *)
let matchers_of ?(jobs=1) ?(first=[||]) nodes decls (cases : cases option array) =
  (* [Nbe.matcher] evaluates the arguments on their own, in the frame of
     the definition's lambdas: nothing in them may reach beyond it. *)
  let closed t = nodes.%(width * t) lsr range_shift = 0 in
  continue ~jobs first (fun n d -> match d.kind with
    | Defn { value; _ } when closed value ->
        let body, arity = lambdas nodes value in
        let f, args = spine nodes body in
        if kind_at nodes f <> const || op_at nodes f 1 = n then None else
        (match cases.(op_at nodes f 1) with
         | Some c when Array.length args >= c.arity -> Some { cases_on = op_at nodes f 1; arity; args }
         | _ -> None)
    | _ -> None) decls

(* Is a definition a projection function, or an instance and the like? Then
   a field can be had without the value of what holds it. *)
let shapes_of ?(jobs=1) ?(first=[||]) nodes decls =
  let kind = kind_at nodes and op = op_at nodes in
  let closed t = nodes.%(width * t) lsr range_shift = 0 in
  continue ~jobs first (fun _ d -> match d.kind with
    | Defn { value; _ } when closed value ->
        let body, arity = lambdas nodes value in
        if kind body = proj && op body 1 >= 0 && kind (op body 3) = bound then
          Some (Getter { arity; parent = op body 1; index = op body 2; from = arity - 1 - op (op body 3) 1 })
        else if kind body = app || kind body = const then begin
          let f, args = spine nodes body in
          if kind f <> const || op f 1 < 0 then None else
          match decls.(op f 1).kind with
          | Ctor { parent; params; fields; _ } when fields > 0 && Array.length args = params + fields ->
              Some (Maker { arity; parent; fields = Array.sub args params fields })
          | _ -> None
        end
        else None
    | _ -> None) decls

let known constant = {
  nat = constant "Nat"; nat_zero = constant "Nat.zero"; nat_succ = constant "Nat.succ";
  string = constant "String"; string_of_list = constant "String.ofList";
  char = constant "Char"; char_of_nat = constant "Char.ofNat";
  list_nil = constant "List.nil"; list_cons = constant "List.cons";
  byte_array = constant "ByteArray"; array_mk = constant "Array.mk";
  uint8 = constant "UInt8"; uint8_of_nat = constant "UInt8.ofNat";
  bool_true = constant "Bool.true"; bool_false = constant "Bool.false";
  eager_reduce = constant "eagerReduce" }

(* A constant that is named but not declared. *)
let undeclared name =
  { name; params = [||]; scope = 0; ty = 0; kind = Unusable "unknown constant"; line = max_int;
    safety = safe }

(* The store of no module, to extend (Olean_store.extend). *)
let empty edition =
  { edition; nodes = Ints.reserve (width * max_terms); terms = 0; latest = Ints.reserve max_terms;
    levels = [||]; lists = [||]; nats = [||]; strs = [||]; params = [||]; decls = [||];
    order = [||]; ids = Hashtbl.create 1; files = [||]; home = [||]; spans = [||]; ops = [||]; cases = [||];
    matchers = [||]; shapes = [||]; known = known (fun _ -> -1); proofs = [||]; chunks = chunks 0;
    decode = (fun _ _ _ -> invalid_arg "Store.decode: an empty store"); checked = ignore }

(* A line as [latest] keeps it, and as a worker's limit is given: both
   sides of that comparison come from here. A constant that is not
   declared has the line [max_int] and stands after all others. Clipping
   a real line would let a declaration use a later one. *)
let[@inline] line_word line = if line = max_int then most else numbered "lines" line
(* By literal kind, the last line of the constants [names] gives it. *)
let literal_lines names line_named =
  let line k = List.fold_left (fun l s -> Stdlib.max l (line_named s)) 0 (names k) in
  let nat_line = line nat and str_line = line str and bytes_line = line bytes in
  fun k -> if k = nat then nat_line else if k = str then str_line else bytes_line
