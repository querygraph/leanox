(* A store kept from an earlier run, brought up to date with its files.

   A module can be kept when its file, and every module it imports, is
   as it was. The rest are dropped, as is what the root no longer
   reaches, and the files now in their place are decoded on top
   (Olean_store.extend), as if the kept modules had just been loaded.
   Kept declarations keep their numbers and lines. A dropped constant's
   number is never given to another, so no term can come to mean
   something else, and [apply] verifies that no kept term names one. *)
module S = Store

type source = {
  path : string;
  imports : string list;
  parts : (string * Cache_io.stamp) list;
}

(* The files a store was read from. *)
type files = {
  modules : (string * string) array;     (* every import, by name, and the file it resolved to *)
  sources : source array;                (* imports first *)
  together : int list array;             (* the sources that declare one same constant *)
}

let survey (graph : Olean.graph) =
  let owners = Hashtbl.create 4096 in
  Iarray.iteri (fun i (src : Olean_decode.source) ->
    Iarray.iter (fun (key,_,_) ->
      let l = Option.value ~default:[] (Hashtbl.find_opt owners key) in
      if not (List.mem i l) then Hashtbl.replace owners key (i :: l)) src.constants) graph.sources;
  let together = Hashtbl.fold (fun _ l acc ->
    match l with [] | [_] -> acc | l -> l :: acc) owners [] in
  { modules = Array.of_seq (Hashtbl.to_seq graph.modules);
    together = Array.of_list (List.sort_uniq compare together);
    sources = Array.init (Iarray.length graph.sources) (fun i ->
      let src = Iarray.get graph.sources i in
      { path = src.path; imports = src.imports;
        parts = List.map (fun (path,_) -> path,Cache_io.stamp path) (Olean.parts_of src) }) }

(* Which sources cannot be kept, and where an import leads: to the
   source it was, or nowhere if it is now found elsewhere. *)
type state = { files : files; stale : bool array; import : string -> int option }

let unchanged state = not (Array.mem true state.stale)

(* Extend [stale] to what imports it. *)
let settle t =
  Array.iteri (fun i src ->
    if not t.stale.(i) then
      t.stale.(i) <- List.exists (fun name ->
        match t.import name with Some j -> t.stale.(j) | None -> true) src.imports) t.files.sources

let inspect ~jobs ~dirs files =
  let changed = Parallel.init ~jobs ~grain:64 (Array.length files.sources) (fun i ->
    List.exists (fun (path,st) ->
      match Cache_io.stamp path with s -> s <> st | exception _ -> true) files.sources.(i).parts) in
  let in_place = Parallel.init ~jobs ~grain:64 (Array.length files.modules) (fun i ->
    let name,path = files.modules.(i) in
    match Olean.locate_module dirs name with Some q -> q = path | None | exception _ -> false) in
  let numbers = Hashtbl.create (2 * Array.length files.sources) in
  Array.iteri (fun i src -> Hashtbl.replace numbers src.path i) files.sources;
  let modules = Hashtbl.create (2 * Array.length files.modules) in
  Array.iteri (fun i (name,path) ->
    if Iarray.get in_place i then
      Option.iter (Hashtbl.replace modules name) (Hashtbl.find_opt numbers path)) files.modules;
  let t = { files; stale = Array.init (Array.length files.sources) (Iarray.get changed);
            import = Hashtbl.find_opt modules } in
  settle t;
  t

(* What to decode, and which sources to keep. *)
type plan = { state : state; root : string; graph : Olean.graph; kept : bool array }

(* Decoding again up to this part of the files costs less than writing
   a cache of the whole. *)
let share = 8

(* None when too much has changed. A constant that several modules
   declare is in the store as one of them has it, so they are kept
   together or not at all, whether one is dropped because it changed or
   because nothing imports it any more. *)
let rec make ~jobs ~dirs root state =
  let fresh name = match state.import name with Some i -> state.stale.(i) | None -> true in
  let graph = Olean.closure ~jobs ~dirs ~known:(fun name -> not (fresh name)) [root] in
  let kept = Array.make (Array.length state.stale) false in
  let rec keep name =
    match state.import name with
    | Some i when not state.stale.(i) && not kept.(i) ->
        kept.(i) <- true; List.iter keep state.files.sources.(i).imports
    | _ -> () in
  Iarray.iter (fun (src : Olean_decode.source) -> List.iter keep src.imports) graph.sources;
  let divided = List.filter (fun l ->
    List.exists (Array.get kept) l && not (List.for_all (Array.get kept) l))
    (Array.to_list state.files.together) in
  if divided <> [] then begin
    List.iter (List.iter (fun i -> state.stale.(i) <- true)) divided;
    settle state;
    make ~jobs ~dirs root state
  end else
  let size = List.fold_left (fun n (_,(st : Cache_io.stamp)) -> n + st.size) 0 in
  let whole = Array.fold_left (fun n src -> n + size src.parts) 0 state.files.sources in
  let decoded = Iarray.fold_left (fun n src ->
    List.fold_left (fun n (_,(p : Compact.part)) -> n + Compact.size p.data) n (Olean.parts_of src))
    0 graph.sources in
  if share * decoded > whole then None else Some { state; root; graph; kept }

(* A file decoded again can declare what a kept module declares too:
   the kept one is then decoded again beside it. *)
let rec resolve ~jobs ~dirs (store : S.t) plan =
  let clashes = Hashtbl.create 8 in
  Iarray.iter (fun (src : Olean_decode.source) ->
    Iarray.iter (fun (key,_,_) ->
      match Hashtbl.find_opt store.ids key with
      | Some c when plan.kept.(store.home.(c)) -> Hashtbl.replace clashes store.home.(c) ()
      | _ -> ()) src.constants) plan.graph.sources;
  if Hashtbl.length clashes = 0 then Some plan else begin
    let state = plan.state in
    Hashtbl.iter (fun i () -> state.stale.(i) <- true) clashes;
    settle state;
    Option.bind (make ~jobs ~dirs plan.root state) (resolve ~jobs ~dirs store)
  end

(* STORE without the constants for which [live] is false, and with the
   files that remain. *)
let prune (store : S.t) kept live =
  let number = Array.make (Array.length kept) 0 and files = Dynarray.create () in
  Array.iteri (fun i path ->
    if kept.(i) then (number.(i) <- Dynarray.length files; Dynarray.add_last files path)) store.files;
  let only none table = Array.mapi (fun c x -> if live c then x else none) table in
  Array.iteri (fun c (d : S.decl) -> if not (live c) then Hashtbl.remove store.ids d.name) store.decls;
  { store with
    decls = Array.mapi (fun c (d : S.decl) -> if live c then d else S.undeclared d.name) store.decls;
    order = Array.of_seq (Seq.filter live (Array.to_seq store.order));
    files = Dynarray.to_array files;
    spans = Array.of_seq (Seq.filter_map (fun i -> if kept.(i) then Some store.spans.(i) else None)
                            (Seq.init (Array.length kept) Fun.id));
    home = Array.mapi (fun c f -> if live c then number.(f) else 0) store.home;
    ops = only S.NotArithmetic store.ops; cases = only None store.cases;
    matchers = only None store.matchers; shapes = only None store.shapes }

(* Does a term of these files name a constant that is gone? Not if every
   module imports what it names. Proofs are held to it as they are read:
   their terms are only as visible as the constants they name, and one
   that is gone is on no line. *)
let dangling ~jobs (store : S.t) =
  let grain = 1 lsl 18 in
  let pieces = Dynarray.create () in
  Array.iter (fun (first,stop) ->
    let rec cut i = if i < stop then (Dynarray.add_last pieces (i,min stop (i + grain)); cut (i + grain)) in
    cut first) store.spans;
  let found = Parallel.init ~jobs ~grain:8 (Dynarray.length pieces) (fun k ->
    let first,stop = Dynarray.get pieces k in
    let rec look i =
      i < stop && begin
        let p = S.width * i in
        let kind = Ints.get store.nodes p land 15 in
        (kind = S.const || kind = S.proj) && begin
          let c = Ints.get store.nodes (p + 1) in
          c >= 0 && store.decls.(c).line = max_int
        end || look (i + 1)
      end in
    look first) in
  Iarray.exists Fun.id found

(* The constants that literals and native arithmetic stand for: with
   one of these dropped, kept terms would change meaning. *)
let grounded (k : S.known) live =
  List.for_all (fun c -> c < 0 || live c)
    [k.nat; k.nat_zero; k.nat_succ; k.string; k.string_of_list; k.char; k.char_of_nat;
     k.list_nil; k.list_cons; k.byte_array; k.array_mk; k.uint8; k.uint8_of_nat;
     k.bool_true; k.bool_false; k.eager_reduce]

(* STORE as its files are now and how many modules were decoded, or None
   when it is better loaded again. *)
let apply ~jobs ~dirs (store : S.t) plan =
  match resolve ~jobs ~dirs store plan with
  | None -> None
  | Some { graph; kept; _ } ->
      let live c = store.decls.(c).line < max_int && kept.(store.home.(c)) in
      (* A name the kept modules mention and none declared: declared now,
         it is theirs to see, which only a full load arranges. *)
      let missing = Hashtbl.create 16 in
      Array.iter (fun (d : S.decl) -> if d.line = max_int then Hashtbl.replace missing d.name ()) store.decls;
      let appears = Hashtbl.length missing > 0 && Iarray.exists (fun (src : Olean_decode.source) ->
        Iarray.exists (fun (key,_,_) -> Hashtbl.mem missing key) src.constants) graph.sources in
      let other = match Olean.release graph with
        | Some r -> r.edition <> store.edition | None -> false in
      if other || appears || not (grounded store.known live) then None else
      let base = prune store kept live in
      if dangling ~jobs base then None
      else Some (fst (Olean_store.extend ~jobs base graph),Iarray.length graph.sources)
