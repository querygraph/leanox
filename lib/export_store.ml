(* Export ids can be sparse, out of order and aliased by metadata.
   Reader validates them and resolves each edge to a dense, one-based
   index here. Only declaration roots and their descendants reach the
   checker, in exactly the same order as when freezing an Env.t. *)
module Graph = struct
  (* Applications and binders have just two links. Keep these records
     inline in pages. Less common nodes retain their full payload,
     including integer operands that have not yet been range checked. *)
  type form = Apply | Lambda | Forall | Other of int Term.shape
  type entry = #(form * int * int)
  type page = entry array
  external alloc : int -> entry -> page = "%makearray_dynamic"
  external get : page -> int -> entry = "%array_safe_get"
  external set : page -> int -> entry -> unit = "%array_safe_set"

  let size = 4096
  type t = { pages : page Dynarray.t; mutable length : int }
  let create () = { pages=Dynarray.create (); length=0 }
  let page t i = Dynarray.get t.pages (i / size)
  let add t entry =
    let i = t.length in
    if i = max_int then failwith "term id space exhausted";
    if i mod size = 0 then Dynarray.add_last t.pages (alloc size entry)
    else set (page t i) (i mod size) entry;
    t.length <- i+1;
    t.length

  let make t = function
    | Term.App (f,x) -> add t #(Apply,f,x)
    | n -> add t #(Other n,0,0)

  let abstraction t kind ty body =
    let form = match kind with Record.Lambda -> Lambda | Forall _ -> Forall in
    add t #(form,ty,body)

  let[@inline always] node t id =
    let i = id-1 in
    let #(form,a,b) = get (page t i) (i mod size) in
    match form with
    | Apply -> Term.App (a,b)
    | Lambda -> Lam (a,b)
    | Forall -> Pi (a,b)
    | Other n -> n
end

(* A syntax check may follow references into other declarations.
   Materialize just those terms in the requesting domain. Retain the
   original names for diagnostics even if a reference does not resolve. *)
type t = { store : Store.t; graph : Graph.t; decls : int Env.declaration iarray }

let store t = t.store

(* Only a graph read keeps the syntax; a one-pass read has none. *)
let syntax t =
  if t.graph.length = 0 && Iarray.length t.decls > 0 then
    invalid_arg "Export_store.syntax: read with ~direct:false";
  let a = Term.arena ~shared:true in
  let terms = Term.Ids.create 256 and decls = Term.Ids.create 64 in
  let rec term id = match Term.Ids.find_opt terms id with
    | Some e -> e
    | None ->
        let e = Term.make a (Term.map_children term (Graph.node t.graph id)) in
        Term.Ids.add terms id e; e in
  let decl i = match Term.Ids.find_opt decls i with
    | Some d -> d
    | None ->
        let d = Env.map_terms term (Iarray.get t.decls i) in
        Term.Ids.add decls i d; d in
  let find name = Option.map decl (Hashtbl.find_opt t.store.ids name) in
  { (Env.of_list ~edition:t.store.edition ~last_id:0 []) with fallback=Some find },decl

let load ~jobs fill =
  let graph = Graph.create () in
  let declare ~name ~params ~line ty kind =
    { (Env.signature ~name ~params ~line ty) with kind } in
  let edition,ds = Reader.decode ~iter:(Record_stream.iter ~jobs fill) ~layout:One_based
    ~make:(Graph.make graph) ~abstraction:(Graph.abstraction graph) ~declare () in
  let decls = Iarray.of_list ds in
  let store = Store_pack.of_graph ~edition ~last_id:graph.length ~node:(Graph.node graph) decls in
  {store; graph; decls}

(* One pass: a regular export numbers its expressions 0, 1, 2, ... in
   file order, every child before its parent, so expression [ie] is
   store term [ie] and nothing maps one to the other.

   Workers write every expression where it belongs: a leaf's header
   (which depends only on its kind and, for a constant, on whether it
   has universe levels) and a composite's children. A worker also seals
   a composite, deriving its header from its children's, when those are
   sealed: in its own block, or in an earlier batch. As soon as a batch
   is decoded, the coordinator seals the rest in ascending order, before
   the next batch starts. While the next batch is decoded, it gives the
   records the workers passed on (names, levels, constants, literals,
   declarations) to [Reader.decode], which validates every record as the
   graph reader would; the coordinator then writes leaf payloads (level,
   level list and literal ids), which sealing never reads, and checks
   each expression the workers wrote against the one [Reader.decode]
   makes. Constant and projection names are fixed up once every
   declaration is known, then each term's latest line.

   Anything irregular (sparse, repeated or forward ids, an alias, an
   undefined name, a worker's term that disagrees) and any failure give
   the file back to [load], so its verdict and diagnostics are the graph
   reader's (FASTER, 2026-12-21). *)
exception Unwritable

(* One block, decoded on a worker. *)
type placed = {
  scratch : Buffer.t;
  passed : (int * int * Record.t) Dynarray.t;  (* line in block, expressions before, record *)
  deferred : int Dynarray.t;   (* composites left for the coordinator to seal *)
  mutable sealed : Bytes.t;    (* per expression of the block: sealed by the worker *)
  mutable records : int;
  mutable first : int;         (* the block's first expression id, or -1 *)
  mutable exprs : int;
  mutable need : int;          (* the largest binder name not defined earlier in the block *)
  mutable regular : bool;
}

let placed () = { scratch = Buffer.create 256; passed = Dynarray.create ();
                  deferred = Dynarray.create (); sealed = Bytes.create 1024; records = 0;
                  first = -1; exprs = 0; need = 0; regular = true }

let json_int key xs = match List.assoc_opt key xs with Some (`Int i) -> i | _ -> -1
let json_id key = function
  | Record.Json (`Assoc xs) -> json_int key xs
  | _ -> -1

(* Derive term [i]'s header from its children, which are sealed. A
   leaf's header is final when written. *)
let seal word nodes latest i =
  let p = Store.width * i in
  let k = Ints.get nodes p and x = Ints.get nodes (p+1)
  and y = Ints.get nodes (p+2) and z = Ints.get nodes (p+3) in
  let write (n : Store_node.t) =
    Store.write_term nodes latest i (n.#kind lor n.#flags) n.#x n.#y n.#z n.#support 0 in
  if k = Store.app then write (Store_node.app word x y)
  else if k = Store.lam || k = Store.pi then write (Store_node.binder word k x y)
  else if k = Store.let_ then write (Store_node.let_ word x y z)
  else if k = Store.proj then write (Store_node.proj word x y z)

let leaf_header (n : Store_node.t) = n.#kind lor n.#flags

(* What a worker may take as sealed: every term below [below], and the
   terms of the batch before its own that their workers sealed, flagged
   in [recent] from [below] on. The coordinator seals the rest of that
   batch meanwhile; a worker never reads those. *)
type horizon = { mutable below : int; mutable recent : Bytes.t; mutable above : int }

let place nodes latest ~horizon (buf : Record.block) s =
  s.records <- 0; s.first <- -1; s.exprs <- 0; s.need <- 0; s.regular <- true;
  let word = Store.op_at nodes and names = ref 0 in
  let below = horizon.below and recent = horizon.recent and above = horizon.above in
  let expression id =
    if s.first < 0 then s.first <- id;
    if id <> s.first + s.exprs || id >= Store.max_terms then s.regular <- false;
    if s.exprs = Bytes.length s.sealed then
      s.sealed <- Bytes.extend s.sealed 0 (Bytes.length s.sealed);
    s.exprs <- s.exprs + 1 in
  let mark id done_ = Bytes.unsafe_set s.sealed (s.exprs - 1) (if done_ then '\001' else '\000');
    ignore id in
  let is_sealed c =
    c < below
    || (c < above && Bytes.get recent (c - below) = '\001')
    || (c >= s.first && Bytes.get s.sealed (c - s.first) = '\001') in
  let leaf id h x =
    expression id;
    if s.regular then Store.write_term nodes latest id h x 0 0
        (if h land 15 = Store.bound then Store.bound_support x else 0) 0;
    mark id true in
  let composite id k x y z children =
    expression id;
    if List.exists (fun c -> c < 0 || c >= id) children then s.regular <- false;
    if s.regular then begin
      let p = Store.width * id in
      Ints.set nodes p k; Ints.set nodes (p+1) x; Ints.set nodes (p+2) y; Ints.set nodes (p+3) z;
      if List.for_all is_sealed children then (seal word nodes latest id; mark id true)
      else (Dynarray.add_last s.deferred id; mark id false)
    end else mark id false in
  let pass r = Dynarray.add_last s.passed (s.records, s.exprs, r) in
  let json xs =
    let id = json_int "ie" xs in
    if id >= 0 then begin
      let get v key = match v with `Assoc ys -> json_int key ys | _ -> -1 in
      match List.find_opt (fun (key,_) -> key <> "ie") xs with
      | Some ("bvar", `Int i) -> leaf id (leaf_header (Store_node.bound i)) i
      | Some ("sort", _) -> leaf id (leaf_header (Store_node.sort 0)) 0
      | Some ("natVal", _) -> leaf id (leaf_header (Store_node.nat 0)) 0
      | Some ("strVal", _) -> leaf id (leaf_header (Store_node.str 0)) 0
      | Some ("byteArrayVal", _) -> leaf id (leaf_header (Store_node.bytes 0)) 0
      | Some ("const", `Assoc ys) ->
          let us = match List.assoc_opt "us" ys with Some (`List []) -> 0 | _ -> 1 in
          leaf id (leaf_header (Store_node.const (-1) us)) (-1)
      | Some ("app", v) -> let f = get v "fn" and a = get v "arg" in
          composite id Store.app f a 0 [f; a]
      | Some (("lam" | "forallE") as k, v) ->
          let ty = get v "type" and body = get v "body" in
          composite id (if k = "lam" then Store.lam else Store.pi) ty body 0 [ty; body]
      | Some ("letE", v) ->
          let ty = get v "type" and value = get v "value" and body = get v "body" in
          composite id Store.let_ ty value body [ty; value; body]
      | Some ("proj", v) -> let x = get v "struct" in
          composite id Store.proj (-1) (get v "idx") x [x]
      | _ -> expression id; s.regular <- false; mark id false
    end;
    names := max !names (json_int "in" xs) in
  let rec loop i =
    if i < buf.length then begin
      let #(r,next) = Record.next buf ~scratch:s.scratch i in
      (match r with
       | Application (id,f,x) -> composite id Store.app f x 0 [f; x]
       | Binder {id; kind; name; ty; body} ->
           if name > !names then s.need <- max s.need name;
           composite id (match kind with Lambda -> Store.lam | Forall _ -> Store.pi) ty body 0 [ty; body]
       | Name_string {id; _} | Name_number {id; _} -> names := max !names id; pass r
       | Constant {id; levels; _} ->
           pass r;
           leaf id (leaf_header (Store_node.const (-1) (if levels = [] then 0 else 1))) (-1)
       | Json (`Assoc xs) -> pass r; json xs
       | Json _ | Invalid _ -> pass r);
      s.records <- s.records + 1;
      loop next
    end in
  loop 0;
  Buffer.reset s.scratch;
  s

(* A regular export's names, a prefix and a part each, spelled only
   when asked for: most are only ever prefixes of others. *)
module Names = struct
  type part = Text of string | Number of int
  type t = { prefixes : int Dynarray.t; parts : part Dynarray.t;
             spelled : string option Dynarray.t }

  let create () = { prefixes = Dynarray.create (); parts = Dynarray.create ();
                    spelled = Dynarray.create () }
  let length t = Dynarray.length t.prefixes

  let add t prefix part spelled =
    Dynarray.add_last t.prefixes prefix; Dynarray.add_last t.parts part;
    Dynarray.add_last t.spelled spelled

  (* As Reader.decode spells a name record. *)
  let rec spell t i = match Dynarray.get t.spelled i with
    | Some s -> s
    | None ->
        let pre = spell t (Dynarray.get t.prefixes i) in
        let part = match Dynarray.get t.parts i with
          | Text s -> Env.name_part s
          | Number n -> string_of_int n in
        let s = if pre = "" then part else pre ^ "." ^ part in
        Dynarray.set t.spelled i (Some s); s

  (* The table [Reader.decode] sees: ids must come densely, in order. *)
  let table t : string Export_ids.t = {
    add = (fun i s -> if i <> length t then raise Unwritable; add t (-1) (Text "") (Some s));
    find = (fun i ->
      if i >= 0 && i < length t then spell t i
      else failwith (Printf.sprintf "undefined name id %d" i)) }
end

(* Seconds spent in [f], added to [total]. *)
let timed total f =
  let t = Unix.gettimeofday () in
  Fun.protect ~finally:(fun () -> total := !total +. Unix.gettimeofday () -. t) f

let one_pass ~jobs fill =
  let t0 = Unix.gettimeofday () and t_seal = ref 0. and t_consume = ref 0. in
  let b = Store_pack.builder () in
  let nodes = b.nodes and latest = b.latest in
  let word = Store.op_at nodes in
  let defined = ref 0 and line = ref 0 in
  let horizon = { below = 0; recent = Bytes.empty; above = 0 } in
  let names = Names.create () in
  (* Levels as [Reader.decode] defines them, each interned once. *)
  let levels = Dynarray.create () and level_ids = Dynarray.create () in
  let level_table : Level.t Export_ids.t = {
    add = (fun i l ->
      if i <> Dynarray.length levels then raise Unwritable;
      Dynarray.add_last levels l; Dynarray.add_last level_ids (Store_pack.level b l));
    find = (fun i ->
      if i >= 0 && i < Dynarray.length levels then Dynarray.get levels i
      else failwith (Printf.sprintf "undefined level id %d" i)) } in
  (* Constants and projections name their declaration: by name id, or
     spelled where [Reader.decode] made the term. *)
  let by_id = Dynarray.create () and by_name = Dynarray.create () in
  let named name i = Dynarray.add_last by_name (i - 1,name); i in
  (* The term [Reader.decode] defines must be the one a worker wrote. *)
  let at () = let i = !defined in if i >= Store.max_terms then raise Unwritable; Store.width * i in
  let agree p k = if Ints.get nodes p land 15 <> k then raise Unwritable in
  let leaf (n : Store_node.t) =
    let p = at () in
    if Ints.get nodes p <> leaf_header n then raise Unwritable;
    Ints.set nodes (p+1) n.#x; Ints.set nodes (p+2) n.#y;
    !defined + 1 in
  let composite k x y z =
    let p = at () in
    agree p k;
    if Ints.get nodes (p+1) <> x || Ints.get nodes (p+2) <> y || Ints.get nodes (p+3) <> z
    then raise Unwritable;
    !defined + 1 in
  let make shape = try match (shape : int Term.shape) with
    | App (f,x) ->
        let p = at () in agree p Store.app;
        if Ints.get nodes (p+1) <> f-1 || Ints.get nodes (p+2) <> x-1 then raise Unwritable;
        !defined + 1
    | Bound i -> leaf (Store_node.bound i)
    | Sort u -> leaf (Store_node.sort (Store_pack.level b u))
    | Const _ -> raise Unwritable  (* the coordinator places every constant *)
    | Let (ty,v,body,_) -> composite Store.let_ (ty-1) (v-1) (body-1)
    | Nat n -> leaf (Store_node.nat (Store_pack.nat b n))
    | Str s -> leaf (Store_node.str (Store_pack.str b s))
    | Bytes s -> leaf (Store_node.bytes (Store_pack.str b s))
    | Proj (name,i,x) ->
        let p = at () in agree p Store.proj;
        if Ints.get nodes (p+2) <> Store.projection_index i || Ints.get nodes (p+3) <> x-1
        then raise Unwritable;
        named name (!defined + 1)
    | Lam _ | Pi _ | Local _ -> raise Unwritable
    with Failure _ -> raise Unwritable in
  let abstraction kind ty body =
    let p = at () in
    agree p (match kind with Record.Lambda -> Store.lam | Forall _ -> Store.pi);
    if Ints.get nodes (p+1) <> ty-1 || Ints.get nodes (p+2) <> body-1 then raise Unwritable;
    !defined + 1 in
  let exprs : int Export_ids.t = {
    add = (fun i v -> if i <> !defined || v <> i + 1 then raise Unwritable; incr defined);
    find = (fun i ->
      if i >= 0 && i < !defined then i + 1
      else failwith (Printf.sprintf "undefined expression id %d" i)) } in
  (* What a batch's workers could not seal is sealed in order beside
     the decoding of the next batch, by one domain: off the coordinator,
     which meanwhile consumes that same batch. The two may meet at a
     term: sealing rewrites its children as they are and its header
     with the same kind, and consuming reads only those. The workers of
     the next batch read sealed terms only, and by the batch after,
     this one is all sealed. *)
  let unsealed = ref [: :] in
  let seal_rest () = timed t_seal @@ fun () ->
    Iarray.iter (fun s ->
      if s.regular then Dynarray.iter (seal word nodes latest) s.deferred;
      Dynarray.clear s.deferred) !unsealed;
    unsealed := [: :] in
  (* Right after a batch, before the next: everything before it is
     sealed, and its workers' flags say which of its own terms are. *)
  let joined batch =
    unsealed := batch;
    let below = horizon.above in
    let count = Iarray.fold_left (fun n s -> n + s.exprs) 0 batch in
    let recent = Bytes.make count '\000' in
    ignore (Iarray.fold_left (fun at s ->
      if s.regular && at + s.exprs <= count then Bytes.blit s.sealed 0 recent at s.exprs;
      at + s.exprs) 0 batch);
    horizon.below <- below; horizon.recent <- recent; horizon.above <- below + count in
  (* Names and constants, checked as [Reader.decode] checks them. *)
  let name id prefix part =
    if id <> Names.length names || prefix < 0 || prefix >= id then raise Unwritable;
    Names.add names prefix part None in
  let constant id name us =
    if id <> !defined || name < 0 || name >= Names.length names
       || List.exists (fun u -> u < 0 || u >= Dynarray.length levels) us then raise Unwritable;
    let us = Store_pack.level_list_of_ids b (List.map (Dynarray.get level_ids) us) in
    ignore (leaf (Store_node.const (-1) us));
    exprs.add id (id + 1);
    Dynarray.add_last by_id (id,name) in
  let consume emit s = timed t_consume @@ fun () ->
    if not s.regular || (s.exprs > 0 && s.first <> !defined) || s.need >= Names.length names then
      raise Unwritable;
    let base = !defined and start = !line in
    Dynarray.iter (fun (i,before,r) ->
      defined := base + before;
      match r with
      | Record.Name_string {id; prefix; part} -> name id prefix (Names.Text part)
      | Name_number {id; prefix; index} -> name id prefix (Names.Number index)
      | Constant {id; name; levels} -> constant id name levels
      | Json (`Assoc [("const",`Assoc c); ("ie",`Int id)]) ->
          (match List.assoc_opt "name" c, List.assoc_opt "us" c with
           | Some (`Int name), Some (`List us) ->
               constant id name (List.map (function `Int u -> u | _ -> raise Unwritable) us)
           | _ -> raise Unwritable)
      | r -> emit (start + i + 1) r) s.passed;
    Dynarray.clear s.passed;
    (* Every expression of the block was given to [exprs.add]: the
       workers' through the counter, the rest by [Reader.decode]. *)
    defined := base + s.exprs;
    line := start + s.records in
  let iter emit =
    Record_stream.pipeline ~joined ~aside:seal_rest ~jobs fill ~state:placed
      ~decode:(place nodes latest ~horizon) ~consume:(consume emit);
    seal_rest () in
  let declare ~name ~params ~line ty kind =
    { (Env.signature ~name ~params ~line ty) with kind } in
  let edition,ds = try Reader.decode ~names:(Names.table names) ~levels:level_table ~exprs ~iter ~layout:One_based ~make ~abstraction ~declare ()
    with Failure _ | Invalid_argument _ -> raise Unwritable in
  let t_read = Unix.gettimeofday () in
  b.terms <- !defined;
  let decls = Iarray.of_list ds in
  let ids = Store_pack.constants decls in
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let fix i c = Ints.set nodes (Store.width * i + 1) c in
  let resolved = Array.make (Names.length names) (-2) in
  Dynarray.iter (fun (i,n) ->
    if resolved.(n) = -2 then resolved.(n) <- constant (Names.spell names n);
    fix i resolved.(n)) by_id;
  Dynarray.iter (fun (i,name) -> fix i (constant name)) by_name;
  let t_fix = Unix.gettimeofday () in
  (* Latest lines, in ascending order, beside [finish], which reads
     neither them nor anything they write. *)
  let latest_lines () =
    let line,literal = Store_pack.lines ids decls in
    for i = 0 to b.terms - 1 do
      let p = Store.width * i in
      let at k = Ints.get nodes (p + k) in
      Ints.set latest i
        (Store.latest_line latest ~line ~literal (at 0 land 15) (at 1) (at 2) (at 3))
    done in
  let store = ref None in
  ignore (Parallel.init ~jobs:(Stdlib.min jobs 2) ~grain:1 2 (fun k ->
    if k = 0 then latest_lines ()
    else store := Some (Store_pack.finish ~edition b ids ~term:(fun e -> e - 1) decls)));
  let store = Option.get !store in
  if Sys.getenv_opt "LEANOX_STATS" <> None then
    Printf.eprintf "one pass: read %.2f fixups %.2f latest lines and finish %.2f (seals %.2f, consume %.2f)\n%!"
      (t_read -. t0) (t_fix -. t_read) (Unix.gettimeofday () -. t_fix) !t_seal !t_consume;
  {store; graph = Graph.create (); decls}

let read ~jobs ic = load ~jobs (Record_stream.channel ic)
(* A file can be read twice, so it goes through [one_pass] unless that
   gives it back; LEANOX_DIRECT=0 forces the graph, to compare. *)
let file ?(direct=Sys.getenv_opt "LEANOX_DIRECT" <> Some "0") ~jobs path =
  let read_with f = In_channel.with_open_bin path (fun ic -> f ~jobs (Record_stream.channel ic)) in
  if direct then (try read_with one_pass with Unwritable -> read_with load)
  else read_with load
