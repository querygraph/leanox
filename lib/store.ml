(* The frozen terms of an environment as flat integer arrays. Every
   domain reads them without synchronization and the collector never
   traces them. A term, level, level list or constant is an index.

   A term takes five words: a head, three operands and a support mask.
   The head packs the kind in bits 0-3, a flag in bit 4 that is set when
   the term mentions a universe level, a flag in bit 5 that is set when
   the term has several parents or is where an evaluation starts (so its
   value is worth remembering), and above them the loose bound variable
   range (zero for a closed term). Bit i of the support mask is set when
   the term mentions loose bound variable i. Bit 30 stands for every
   variable from 30 up. Every word fits in 32 bits. *)
type rule = { ctor : int; fields : int; rhs : int }
type kind =
  | Axiom
  | Defn of { value : int; rank : int }
  | Thm of int              (* its proof, by index into [proofs] *)
  | Opaque of int
  | Induct of { params : int; indices : int; ctors : int array; recursive : bool;
                all : int array; nested : int; reflexive : bool }
  | Ctor of { parent : int; index : int; params : int; fields : int }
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
  bool_true : int; bool_false : int;
}

(* A definition that is a case analysis: its recursor, and how many
   arguments it takes before the minor premise it picks is applied. *)
type cases = { recursor : int; arity : int }
(* A definition whose body, under [arity] lambdas, is a casesOn applied
   to the terms [args]. *)
type matcher = { cases_on : int; arity : int; args : int array }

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

type t = {
  nodes : Ints.t;
  terms : int;                      (* the store's terms; ids from here are chunks *)
  (* By term, the last line on which a constant it mentions is declared
     (for a literal, the constants it stands for). A store loaded from
     .olean files keeps it for every term id: a worker writes it for the
     proof terms it decodes. *)
  latest : Ints.t;
  levels : int array;               (* three words: kind, two operands *)
  lists : int array array;          (* level lists *)
  nats : Z.t array;
  strs : string array;
  params : string array;            (* universe parameter names *)
  decls : decl array;               (* by constant *)
  order : int array;                (* the constants to check, dependencies first *)
  ids : (string,int) Hashtbl.t;     (* constants by name *)
  ops : Primitive.operation option array;   (* native Nat operations by constant *)
  cases : cases option array;       (* by constant, see cases_of *)
  matchers : matcher option array;  (* by constant, see matchers_of *)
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
and let_ = 6 and nat = 7 and str = 8 and proj = 9
let width = 5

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
  else if k = str then #(text x,y,z)
  else #(x,y,z)

(* Term ids are 32-bit: the term array of a store is a reservation for
   all of them, the store's terms first. Ids above the store's are free
   for workers to claim (Store.Chunks), so every domain reads every term
   of the one array with one read. *)
let max_terms = 1 lsl 31 - 1
let range_shift = 6
let beyond = 1 lsl 30
(* The support of a binder body seen from outside the binder. *)
let under m = if m land beyond <> 0 then (m lsr 1) lor beyond lor (beyond lsr 1) else m lsr 1
let zero = 0 and succ = 1 and max = 2 and imax = 3 and param = 4

let ( .%() ) = Ints.get and ( .%()<- ) = Ints.set
let buffer ?(capacity=1024) () = { data = Ints.make (Stdlib.max 16 capacity) 0; len = 0 }
let room b n = if b.len + n > Ints.length b.data then b.data <- Ints.grow b.data n 0
let push b x = room b 1; b.data.%(b.len) <- x; b.len <- b.len + 1
let push3 b x y z =
  room b 3;
  let data = b.data and p = b.len in
  data.%(p) <- x; data.%(p+1) <- y; data.%(p+2) <- z; b.len <- p + 3
let push5 b x y z u v =
  room b 5;
  let data = b.data and p = b.len in
  data.%(p) <- x; data.%(p+1) <- y; data.%(p+2) <- z; data.%(p+3) <- u; data.%(p+4) <- v;
  b.len <- p + 5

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

let[@inline] set_term s id h x y z mask latest =
  let nodes = s.nodes and p = width * id in
  nodes.%(p) <- h;
  nodes.%(p+1) <- x;
  nodes.%(p+2) <- y;
  nodes.%(p+3) <- z;
  nodes.%(p+4) <- mask;
  s.latest.%(id) <- latest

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
    let i = Array.length s.levels / 3 + a.alevels.len / 3 in
    push3 a.alevels k x y; Int_table.add a.level_ids k x y i; i
  end
let arena_list s a key =
  match Hashtbl.find_opt a.list_ids key with
  | Some i -> i
  | None ->
      let i = Array.length s.lists + Dynarray.length a.alists in
      Dynarray.add_last a.alists (Array.of_list key); Hashtbl.add a.list_ids key i; i
let arena_nat s a n = Dynarray.add_last a.anats n; Array.length s.nats + Dynarray.length a.anats - 1
let arena_str s a x = Dynarray.add_last a.astrs x; Array.length s.strs + Dynarray.length a.astrs - 1
let arena_param s a name =
  match Hashtbl.find_opt a.param_ids name with
  | Some i -> i
  | None ->
      let i = Array.length s.params + Dynarray.length a.aparams in
      Dynarray.add_last a.aparams name; Hashtbl.add a.param_ids name i; i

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

let operations decls = Array.map (fun d -> Option.map snd (Primitive.binary d.name)) decls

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

let cases_of (nodes : Ints.t) decls =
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
  Array.map (fun d -> match d.kind with Defn { value; _ } -> shape value | _ -> None) decls

(* Is a definition a matcher: lambdas over a casesOn applied to at least
   its arguments? Applied to enough arguments, only the casesOn's major
   premise and the minor premise it picks need values. *)
let matchers_of nodes decls (cases : cases option array) =
  Array.mapi (fun n d -> match d.kind with
    | Defn { value; _ } ->
        let body, arity = lambdas nodes value in
        let f, args = spine nodes body in
        if kind_at nodes f <> const || op_at nodes f 1 = n then None else
        (match cases.(op_at nodes f 1) with
         | Some c when Array.length args >= c.arity -> Some { cases_on = op_at nodes f 1; arity; args }
         | _ -> None)
    | _ -> None) decls
let known constant = {
  nat = constant "Nat"; nat_zero = constant "Nat.zero"; nat_succ = constant "Nat.succ";
  string = constant "String"; string_of_list = constant "String.ofList";
  char = constant "Char"; char_of_nat = constant "Char.ofNat";
  list_nil = constant "List.nil"; list_cons = constant "List.cons";
  bool_true = constant "Bool.true"; bool_false = constant "Bool.false" }

let of_env (env : Env.t) =
  let open Term in
  let count = Iarray.length env.decls in
  let ids = Hashtbl.create (2 * count) in
  Iarray.iteri (fun i (d : Env.decl) -> Hashtbl.replace ids d.name i) env.decls;
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let params = Hashtbl.create 64 and param_names = Dynarray.create () in
  let param_id s = match Hashtbl.find_opt params s with
    | Some i -> i
    | None ->
        let i = Dynarray.length param_names in
        Hashtbl.add params s i; Dynarray.add_last param_names s; i in
  let levels = buffer () and level_ids = Hashtbl.create 256 in
  let level_node k a b = match Hashtbl.find_opt level_ids (k,a,b) with
    | Some i -> i
    | None ->
        let i = levels.len / 3 in
        push3 levels k a b;
        Hashtbl.add level_ids (k,a,b) i; i in
  ignore (level_node zero 0 0);
  let rec level = function
    | Level.Zero -> 0
    | Succ a -> level_node succ (level a) 0
    | Max (a,b) -> let a = level a in level_node max a (level b)
    | Imax (a,b) -> let a = level a in level_node imax a (level b)
    | Param p -> level_node param (param_id p) 0 in
  let lists = Dynarray.create () and list_ids = Hashtbl.create 256 in
  let level_list us =
    let key = List.map level us in
    match Hashtbl.find_opt list_ids key with
    | Some i -> i
    | None ->
        let i = Dynarray.length lists in
        Dynarray.add_last lists (Array.of_list key); Hashtbl.add list_ids key i; i in
  ignore (level_list []);
  let nodes = buffer () and nats = Dynarray.create () and strs = Dynarray.create () in
  let latest = buffer () in
  let line_of name = match Hashtbl.find_opt ids name with
    | Some i -> (Iarray.get env.decls i).line
    | None -> 0x3FFFFFFF in
  let nat_line = line_of "Nat" and string_line = line_of "String" in
  let seen = Ids.create 65536 in
  let support i = nodes.data.%(width*i+4) in
  let rec term (e : Term.t) =
    match Ids.find_opt seen e.id with
    | Some i -> i
    | None ->
        let last i = latest.data.%(i) in
        let late = ref 0 in
        let term e = let i = term e in late := Stdlib.max !late (last i); i in
        let k,a,b,c,m = match e.node with
          | Bound i -> bound,i,0,0,(if i >= 30 then beyond else 1 lsl i)
          | Sort u -> sort,level u,0,0,0
          | Const (s,us) -> late := line_of s; const,constant s,level_list us,0,0
          | App (f,x) ->
              let f = term f in let x = term x in
              (* The third word of an application is its spine length. *)
              let len = if nodes.data.%(width*f) land 15 = app then nodes.data.%(width*f+3) + 1 else 1 in
              app,f,x,len,support f lor support x
          | Lam (d,body) ->
              let d = term d in let body = term body in
              lam,d,body,0,support d lor under (support body)
          | Pi (d,body) ->
              let d = term d in let body = term body in
              pi,d,body,0,support d lor under (support body)
          | Let (ty,v,body) ->
              let ty = term ty in let v = term v in let body = term body in
              let_,ty,v,body,support ty lor support v lor under (support body)
          | Nat n -> late := nat_line; Dynarray.add_last nats n; nat,Dynarray.length nats - 1,0,0,0
          | Str s -> late := string_line; Dynarray.add_last strs s; str,Dynarray.length strs - 1,0,0,0
          | Proj (s,i,x) -> let x = term x in late := Stdlib.max !late (line_of s); proj,constant s,i,x,support x
          | Local _ -> failwith "local constant in a declaration" in
        let i = nodes.len / width in
        push5 nodes (k lor (if e.poly then 16 else 0) lor (e.loose lsl range_shift)) a b c m;
        push latest (Stdlib.min !late 0x3FFFFFFF);
        Ids.add seen e.id i; i in
  let scopes = Hashtbl.create 64 and proofs = Dynarray.create () in
  let decls = Array.init count (fun i ->
    let d : Env.decl = Iarray.get env.decls i in
    let params = Array.of_list (List.map param_id d.params) in
    let scope = match Hashtbl.find_opt scopes params with
      | Some s -> s
      | None -> let s = Hashtbl.length scopes + 1 in Hashtbl.add scopes params s; s in
    let root e = term e in
    let ty = root d.ty in
    let kind = match d.kind with
      | Env.Axiom -> Axiom
      | Definition (rank,v) -> Defn { value = root v; rank }
      | Theorem v ->
          let root = root v in
          Dynarray.add_last proofs { source = -1; root; size = abs (root - ty) };
          Thm (Dynarray.length proofs - 1)
      | Opaque v -> Opaque (root v)
      | Inductive k ->
          Induct { params = k.params; indices = k.indices; recursive = k.recursive;
                   ctors = Array.of_list (List.map constant k.ctors);
                   all = Array.of_list (List.map constant k.all); nested = k.nested;
                   reflexive = k.reflexive }
      | Constructor k ->
          Ctor { parent = constant k.parent; index = k.index; params = k.params; fields = k.fields }
      | Recursor r ->
          let rules = Array.of_list (List.map (fun (x : Env.rule) ->
            { ctor = constant x.ctor; fields = x.fields; rhs = root x.rhs }) r.rules) in
          let major = match r.rules with
            | [] -> -1
            | x::_ ->
                (match Env.Names.find_opt x.ctor env.names with
                 | Some { kind = Constructor k; _ } -> constant k.parent
                 | _ -> -1) in
          Rec { params = r.params; indices = r.indices; prefix = r.prefix; k = r.k; rules; major;
                all = Array.of_list (List.map constant r.all); motives = r.motives; minors = r.minors }
      | Quotient ->
          Quot (match d.name with
            | "Quot" -> 0 | "Quot.mk" -> 1 | "Quot.lift" -> 2 | _ -> 3) in
    { name = d.name; params; scope; ty; kind; line = d.line; safety = safe }) in
  let terms = nodes.len / width in
  if terms > max_terms then failwith "Store: too many terms";
  let nodes =
    let r = Ints.reserve (width * max_terms) in
    Bigarray.Array1.blit (Bigarray.Array1.sub nodes.data 0 nodes.len) (Bigarray.Array1.sub r 0 nodes.len); r in
  let cases = cases_of nodes decls in
  { nodes; terms; latest = Ints.sub latest.data latest.len; levels = Array.init levels.len (fun i -> levels.data.%(i));
    lists = Dynarray.to_array lists; nats = Dynarray.to_array nats; strs = Dynarray.to_array strs;
    params = Dynarray.to_array param_names; decls; order = Array.init count Fun.id; ids;
    ops = operations decls; cases; matchers = matchers_of nodes decls cases; known = known constant;
    proofs = Dynarray.to_array proofs; chunks = chunks terms;
    decode = (fun _ _ _ -> invalid_arg "Store.decode: every proof is a term");
    checked = ignore }
