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
   a composite, deriving its header from its children's, once those are
   sealed, by whichever domain. It comes back at the end of its block to
   those that were not. What is left then waits for another domain's
   block, and one domain seals it in ascending order beside the decoding
   of the next batch. Meanwhile the coordinator gives the
   records the workers passed on (names, levels, constants, literals,
   declarations) of the batch before to [Reader.decode], which validates every record as the
   graph reader would; the coordinator then writes leaf payloads (level,
   level list and literal ids), which sealing never reads, and checks
   each expression the workers wrote against the one [Reader.decode]
   makes. Constant and projection names are fixed up once every
   declaration is known, then the latest lines that can matter.

   Anything irregular (sparse, repeated or forward ids, an alias, an
   undefined name, a worker's term that disagrees) and any failure give
   the file back to [load], so its verdict and diagnostics are the graph
   reader's (FASTER, 2026-12-21). *)
exception Unwritable

(* A record, its line in the block, and how many of the block's
   expressions and names come before it. *)
type passed = { line : int; exprs : int; names : int; record : Record.t }

(* One block, decoded on a worker. *)
type placed = {
  scratch : Buffer.t;
  expected : Record.Expected.t; (* the next expression's id *)
  names : Export_names.t;      (* the block's *)
  passed : passed Dynarray.t;  (* the records for [Reader.decode], in order *)
  deferred : int Dynarray.t;   (* composites not yet sealed, ascending *)
  mutable records : int;
  mutable first : int;         (* the block's first expression id, or -1 *)
  mutable limit : int;          (* exclusive end of this worker's range *)
  mutable exprs : int;
  mutable need : int;          (* the largest binder name not defined earlier in the block *)
}

let placed () = { scratch = Buffer.create 256; expected = Record.Expected.create ();
                  names = Export_names.create (); passed = Dynarray.create ();
                  deferred = Dynarray.create (); records = 0;
                  first = -1; limit = 0; exprs = 0; need = 0 }

let json_int key xs = match Reader.field key xs with Some (`Int i) -> i | _ -> -1
let json_id key = function
  | Record.Json (`Assoc xs) -> json_int key xs
  | _ -> -1

(* A term is sealed when its last word, its first copy, is no longer 0.
   That word is published after all others, so a domain that finds a term
   sealed can read it, whoever wrote it. Only term 0 may be its own first
   copy and look unsealed: its parents wait until it is known to be. *)
let publish nodes copies i = Ints.publish nodes (Store.width * i + 5) (Copies.first copies nodes i)
let[@inline] is_sealed nodes i = Ints.published nodes (Store.width * i + 5) <> 0

(* Write term [i], whose children are sealed: its header is derived from
   theirs. A leaf's header is final when written. *)
let[@inline always] seal nodes copies i k x y z =
  let[@inline] word t k = Ints.get nodes (Store.width * t + k) in
  let[@inline always] write (n : Store_node.t) =
    Store.write_words nodes i (n.#kind lor n.#flags) n.#x n.#y n.#z n.#support in
  if k = Store.app then write (Store_node.app word x y)
  else if k = Store.lam || k = Store.pi then write (Store_node.binder word k x y)
  else if k = Store.let_ then write (Store_node.let_ word x y z)
  else if k = Store.proj then write (Store_node.proj word x y z);
  publish nodes copies i

(* The same for a term that had to wait: its words are there already. *)
let seal_late nodes copies i =
  let p = Store.width * i in
  seal nodes copies i (Ints.get nodes p) (Ints.get nodes (p+1)) (Ints.get nodes (p+2)) (Ints.get nodes (p+3))

let leaf_header (n : Store_node.t) = n.#kind lor n.#flags

(* While a batch is decoded: its first term is [above], and every term
   below [below], where the batch before starts, is sealed. *)
type horizon = { mutable below : int; mutable above : int }

(* Seal those of the block's deferred terms whose children are sealed,
   and again while that helps: other domains seal theirs meanwhile. *)
let rec settle nodes copies ~below s =
  let word i k = Ints.get nodes (Store.width * i + k) in
  let ready c = c < below || is_sealed nodes c in
  let before = Dynarray.length s.deferred and kept = ref 0 in
  for at = 0 to before - 1 do
    let i = Dynarray.get s.deferred at in
    let k = word i 0 in
    if (k = Store.proj || ready (word i 1) && ready (word i 2))
       && ((k <> Store.proj && k <> Store.let_) || ready (word i 3))
    then seal_late nodes copies i
    else begin Dynarray.set s.deferred !kept i; incr kept end
  done;
  Dynarray.truncate s.deferred !kept;
  if !kept > 0 && !kept < before then settle nodes copies ~below s

(* Claim disjoint ranges before touching shared storage. Probe only as
   far as the first expression in each block, using the same grammar as
   placement. Then write to each page of the batch: its workers look at
   each other's terms, and must not be the first to touch a page by a
   read (see leanox_claim). Nobody looks into the last block. The last nonempty block may grow to capacity. At the join
   we check exact counts before allowing another batch to start. *)
let partition nodes horizon n block =
  let rec first buf scratch pos =
    if pos >= buf.Record.length then -1 else
    let #(r,next) = Record.next buf ~scratch pos in
    match r.#Record.kind with
    | Apply | Abstract _ -> r.#id
    | Name _ -> first buf scratch next
    | Other (Constant {id; _}) -> id
    | Other r ->
        let id = json_id "ie" r in
        if id >= 0 then id else first buf scratch next in
  let limit = ref Store.max_terms in
  for i = n - 1 downto 0 do
    let buf,s = block i in
    s.first <- first buf s.scratch 0;
    s.limit <- !limit;
    if s.first >= 0 then begin
      if s.first < horizon.above || s.first >= !limit then raise Unwritable;
      limit := s.first
    end
  done;
  let last = ref (n - 1) in
  while !last > 0 && (snd (block !last)).first < 0 do decr last done;
  Ints.touch nodes (Store.width * horizon.above) (Store.width * (snd (block !last)).first)

let place nodes copies ~horizon (buf : Record.block) s =
  s.records <- 0; s.exprs <- 0; s.need <- 0;
  let names = s.names in
  Export_names.clear names;
  let below = horizon.below in
  let expression id =
    if id <> s.first + s.exprs || id >= s.limit then raise Unwritable;
    s.exprs <- s.exprs + 1;
    Record.Expected.next s.expected in
  let leaf id h x =
    expression id;
    Store.write_words nodes id h x 0 0
        (if h land 15 = Store.bound then Store.bound_support x else 0);
    publish nodes copies id in
  let[@inline] composite id k x y z =
    expression id;
    (* Validate every child even if another one is still unsealed. *)
    let child c =
      if c < 0 || c >= id then raise Unwritable;
      c < below || is_sealed nodes c in
    let ready =
      if k = Store.proj then child z
      else begin
        let a = child x and b = child y in
        (k <> Store.let_ || child z) && a && b
      end in
    if ready then seal nodes copies id k x y z
    else begin
      let p = Store.width * id in
      Ints.set nodes p k; Ints.set nodes (p+1) x; Ints.set nodes (p+2) y; Ints.set nodes (p+3) z;
      Dynarray.add_last s.deferred id
    end in
  let pass record =
    Dynarray.add_last s.passed { line = s.records; exprs = s.exprs; names = names.length; record } in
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
          let us = match Reader.field "us" ys with Some (`List []) -> 0 | _ -> 1 in
          leaf id (leaf_header (Store_node.const (-1) us)) (-1)
      | Some ("app", v) -> let f = get v "fn" and a = get v "arg" in
          composite id Store.app f a 0
      | Some (("lam" | "forallE") as k, v) ->
          let ty = get v "type" and body = get v "body" in
          composite id (if k = "lam" then Store.lam else Store.pi) ty body 0
      | Some ("letE", v) ->
          let ty = get v "type" and value = get v "value" and body = get v "body" in
          composite id Store.let_ ty value body
      | Some ("proj", v) -> let x = get v "struct" in
          (* The name's number, until the declarations are known. *)
          composite id Store.proj (get v "typeName") (get v "idx") x
      | _ -> raise Unwritable
    end;
    let id = json_int "in" xs in
    if id >= 0 then Export_names.expect names id in
  let rec loop i =
    let #(f,a,next) = Record.application buf s.expected i in
    if next >= 0 then begin
      composite s.expected.id Store.app f a 0;
      s.records <- s.records + 1;
      loop next
    end
    else if i < buf.length then begin
      let #(r,next) = Record.next buf ~scratch:s.scratch i in
      (match r.#Record.kind with
       | Apply -> composite r.#id Store.app r.#a r.#b 0
       | Abstract kind ->
           if r.#name > Export_names.last names then s.need <- Int.max s.need r.#name;
           composite r.#id (match kind with Lambda -> Store.lam | Forall _ -> Store.pi) r.#a r.#b 0
       | Name part ->
           let state = match part with Text -> Export_names.text | Number -> Export_names.number in
           Export_names.add names r.#id ~prefix:r.#name state buf.data r.#a r.#b
       | Other r ->
           pass r;
           match r with
           | Constant {id; levels; _} ->
               leaf id (leaf_header (Store_node.const (-1) (if levels = [] then 0 else 1))) (-1)
           | Json (`Assoc xs) -> json xs
           | Json _ | Invalid _ -> ()
           (* [Record.next] hands these over as numbers. *)
           | Application _ | Binder _ | Name_string _ | Name_number _ -> raise Unwritable);
      s.records <- s.records + 1;
      loop next
    end in
  Record.Expected.start s.expected (Int.max 0 s.first);
  loop 0;
  settle nodes copies ~below s;
  Buffer.reset s.scratch;
  s

(* Seconds spent in [f], added to [total]. *)
let timed total f =
  let t = Unix.gettimeofday () in
  Fun.protect ~finally:(fun () -> total := !total +. Unix.gettimeofday () -. t) f

(* The latest lines of an export's terms, where they can matter. A term
   is written before whatever uses it, so a constant that a declaration
   must not see yet was declared after the term that names it, and every
   term from that one up to the declaration's lies between the two. So
   only the terms from a constant's to its declaration need a line; the
   others keep zero, as if they named nothing. [ahead] has these ranges,
   from a first term to the end of the terms before the declaration. *)
let latest_lines nodes latest ~line ~literal ahead =
  let ranges = Dynarray.to_array ahead in
  Array.sort (fun (a,_) (b,_) -> Int.compare a b) ranges;
  ignore (Array.fold_left (fun reached (start,stop) ->
    for i = Int.max start reached to stop - 1 do
      let at k = Ints.get nodes (Store.width * i + k) in
      Ints.set latest i
        (Store.latest_line latest ~line ~literal (at 0 land 15) (at 1) (at 2) (at 3))
    done;
    Int.max reached stop) 0 ranges)

let one_pass ~jobs ~size fill =
  let t0 = Unix.gettimeofday () and t_seal = ref 0. and t_consume = ref 0. in
  let b = Store_pack.builder () in
  let nodes = b.nodes in
  Ints.prefer_small b.latest;
  let copies = Copies.create (size / 96) in
  Fun.protect ~finally:(fun () -> Copies.give_back copies) @@ fun () ->
  let defined = ref 0 and line = ref 0 in
  let horizon = { below = 0; above = 0 } and left = ref 0 in
  let names = Export_names.create () in
  Fun.protect ~finally:(fun () -> Export_names.give_back names) @@ fun () ->
  (* Levels as [Reader.decode] defines them, each interned once. *)
  let levels = Dynarray.create () and level_ids = Dynarray.create () in
  let level_table : Level.t Export_ids.t = {
    add = (fun i l ->
      if i <> Dynarray.length levels then raise Unwritable;
      Dynarray.add_last levels l; Dynarray.add_last level_ids (Store_pack.level b l));
    find = (fun i ->
      if i >= 0 && i < Dynarray.length levels then Dynarray.get levels i
      else failwith (Printf.sprintf "undefined level id %d" i)) } in
  (* Constants and projections name their declaration. A constant's term
     has the number of its name until the declarations are known, and
     [Reader.decode] spells the name for a projection. *)
  let by_id = Dynarray.create () and by_name = Dynarray.create () in
  let named name i = Dynarray.add_last by_name (i - 1,name); i in
  (* The term [Reader.decode] defines must be the one a worker wrote. *)
  let at () = let i = !defined in if i >= Store.max_terms then raise Unwritable; Store.width * i in
  let agree p k = if Ints.get nodes p land 15 <> k then raise Unwritable in
  (* By kind of literal, the first term. *)
  let literals = Array.make 16 (-1) in
  let leaf (n : Store_node.t) =
    let p = at () in
    if literals.(n.#kind) < 0 then literals.(n.#kind) <- !defined;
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
     with the same kind, and consuming reads only those. By the batch
     after, this one is all sealed. *)
  let unsealed = ref [: :] in
  let seal_rest () = timed t_seal @@ fun () ->
    Iarray.iter (fun s ->
      left := !left + Dynarray.length s.deferred;
      Dynarray.iter (seal_late nodes copies) s.deferred;
      Dynarray.clear s.deferred) !unsealed;
    unsealed := [: :] in
  (* Right after a batch, before the next: everything before it is
     sealed. Its blocks must follow each other without a gap. *)
  let joined batch =
    unsealed := batch;
    let below = horizon.above in
    let above = Iarray.fold_left (fun at s ->
      if s.exprs > 0 && s.first <> at then raise Unwritable;
      at + s.exprs) below batch in
    horizon.below <- below; horizon.above <- above in
  (* A constant, checked as [Reader.decode] checks it. *)
  let constant id name us =
    if id <> !defined || name < 0 || name >= names.known
       || List.exists (fun u -> u < 0 || u >= Dynarray.length levels) us then raise Unwritable;
    let us = Store_pack.level_list_of_ids b (List.map (Dynarray.get level_ids) us) in
    ignore (leaf (Store_node.const name us));
    exprs.add id (id + 1);
    Dynarray.add_last by_id id in
  let consume emit s = timed t_consume @@ fun () ->
    let named = names.length in
    if s.need >= named then raise Unwritable;
    Export_names.append names s.names;
    let base = !defined and start = !line in
    Dynarray.iter (fun (r : passed) ->
      defined := base + r.exprs;
      names.known <- named + r.names;
      match r.record with
      | Record.Constant {id; name; levels} -> constant id name levels
      | Json (`Assoc [("const",`Assoc c); ("ie",`Int id)]) ->
          (match Reader.field "name" c, Reader.field "us" c with
           | Some (`Int name), Some (`List us) ->
               constant id name (List.map (function `Int u -> u | _ -> raise Unwritable) us)
           | _ -> raise Unwritable)
      | record -> emit (start + r.line + 1) record) s.passed;
    Dynarray.clear s.passed;
    names.known <- names.length;
    (* Every expression of the block was given to [exprs.add]: the
       workers' through the counter, the rest by [Reader.decode]. *)
    defined := base + s.exprs;
    line := start + s.records in
  let iter emit =
    Record_stream.pipeline ~prepare:(partition nodes horizon) ~joined ~aside:seal_rest ~jobs fill ~state:placed
      ~decode:(place nodes copies ~horizon) ~consume:(consume emit);
    seal_rest () in
  (* By declaration, how many terms came before it. *)
  let before = Dynarray.create () in
  let declare ~name ~params ~line ty kind =
    Dynarray.add_last before !defined;
    { (Env.signature ~name ~params ~line ty) with kind } in
  let edition,ds = try Reader.decode ~names:(Export_names.table names) ~levels:level_table ~exprs ~iter ~layout:One_based ~make ~abstraction ~declare ()
    with Failure _ | Invalid_argument _ -> raise Unwritable in
  let t_read = Unix.gettimeofday () in
  b.terms <- !defined;
  let decls = Iarray.of_list ds in
  let ids = Store_pack.constants decls in
  let constant name = Option.value ~default:(-1) (Hashtbl.find_opt ids name) in
  let ahead = Dynarray.create () in
  let mentions i c =
    let stop = if c < 0 then b.terms else Dynarray.get before c in
    if i < stop then Dynarray.add_last ahead (i,stop) in
  let fix i c = Ints.set nodes (Store.width * i + 1) c; mentions i c in
  let resolved = Array.make names.length (-2) in
  Dynarray.iter (fun i ->
    let n = Ints.get nodes (Store.width * i + 1) in
    if resolved.(n) = -2 then resolved.(n) <- constant (Export_names.spell names n);
    fix i resolved.(n)) by_id;
  Dynarray.iter (fun (i,name) -> fix i (constant name)) by_name;
  let t_fix = Unix.gettimeofday () in
  (* Latest lines, in ascending order, beside [finish], which reads
     neither them nor anything they write. *)
  let latest_lines () =
    let line,literal = Store_pack.lines ids decls in
    Array.iteri (fun k first ->
      if first >= 0 then
        List.iter (fun name -> mentions first (constant name)) (Store_pack.literal_names k)) literals;
    latest_lines nodes b.latest ~line ~literal ahead in
  let store = ref None in
  ignore (Parallel.init ~jobs:(Stdlib.min jobs 2) ~grain:1 2 (fun k ->
    if k = 0 then latest_lines ()
    else store := Some (Store_pack.finish ~jobs ~edition b ids ~term:(fun e -> e - 1) decls)));
  let store = Option.get !store in
  if Sys.getenv_opt "LEANOX_STATS" <> None then
    Printf.eprintf "one pass: read %.2f fixups %.2f latest lines and finish %.2f (%d late seals %.2f, consume %.2f)\n%!"
      (t_read -. t0) (t_fix -. t_read) (Unix.gettimeofday () -. t_fix) !left !t_seal !t_consume;
  {store; graph = Graph.create (); decls}

(* What is read stays: the collector has little to find until the end, and
   looks for it less often meanwhile. *)
let patiently f =
  let usual = Gc.get () in
  Gc.set { usual with space_overhead = Int.max usual.space_overhead 1000 };
  Fun.protect ~finally:(fun () -> Gc.set usual) f

let read ~jobs ic = load ~jobs (Record_stream.channel ic)
(* A file can be read twice, so it goes through [one_pass] unless that
   gives it back; LEANOX_DIRECT=0 forces the graph, to compare. *)
let file ?(direct=Sys.getenv_opt "LEANOX_DIRECT" <> Some "0") ~jobs path =
  let graph () = In_channel.with_open_bin path (read ~jobs) in
  let one_pass () = In_channel.with_open_bin path (fun ic ->
    let size = Int64.to_int (In_channel.length ic) and fd = Unix.descr_of_in_channel ic in
    let read data pos len at = try Cache_io.pread_bytes fd data pos len at with
      | Unix.Unix_error (e,_,_) -> raise (Sys_error (path ^ ": " ^ Unix.error_message e)) in
    patiently (fun () -> one_pass ~jobs ~size (Record_stream.file ~size read))) in
  if direct then (try one_pass () with Unwritable -> graph ()) else graph ()
