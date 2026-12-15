(* Direct module import, adapted from slean-olean/{closure,decls,export}.
   Import full module data, as leanexport does for a non-module client. *)
open Env
open Olean_decode
let fail = Compact.fail

let module_header path = at path (fun () ->
  let main = Compact.part path in
  let image = [main] in
  let root = Compact.ctor image main.root 5 in
  Compact.bool root 0,imports_of {ctx=image;table=Term.Ids.create 32;on_name=(fun _ _ -> ())} root)

let search_dirs dir includes =
  let rec ancestors dir =
    if Sys.file_exists (Filename.concat dir "Init.olean") then [dir] else
    let parent = Filename.dirname dir in
    if parent = dir then [] else ancestors parent in
  let env = match Sys.getenv_opt "LEAN_PATH" with
    | None -> []
    | Some p -> List.filter ((<>) "") (String.split_on_char ':' p) in
  includes @ (dir::env) @ ancestors dir

let search_path path includes = search_dirs (Filename.dirname path) includes

let locate_module dirs name =
  if name = "" || String.contains name '/' || String.contains name '\000' ||
     List.mem "" (String.split_on_char '.' name) then fail "invalid module name %S" name;
  let rel = (String.map (function '.' -> '/' | c -> c) name) ^ ".olean" in
  List.find_map (fun dir ->
    let file = Filename.concat dir rel in
    if Sys.file_exists file then Some (Unix.realpath file) else None) dirs

let resolve dirs name =
  match locate_module dirs name with
  | Some p -> p
  | None -> fail "missing module %s (set -I DIR or LEAN_PATH)" name

type graph = {
  sources : source iarray;
  ids : (string,int) Hashtbl.t;
  edges : int list iarray;
  modules : (string,string) Hashtbl.t;
}

(* Open all roots together. Canonical paths deduplicate shared imports
   even when one of them is also a top-level input. *)
let closure ~jobs ~dirs paths =
  let files = Hashtbl.create 128 and modules = Hashtbl.create 128 in
  (* Discovery is a shared queue, not a sequence of levels: a file's
     imports are read as soon as the file is, so a domain never waits
     for the slowest file of a level. The lock guards the tables, the
     queue and the count of files being read; reading and resolving
     happen outside it. The order is fixed afterwards from the roots. *)
  let lock = Mutex.create () and wake = Condition.create () in
  let queue = Queue.create () and reading = ref 0 and failure = ref None in
  let offer p = if not (Hashtbl.mem files p) then begin Hashtbl.add files p None; Queue.add p queue end in
  List.iter offer paths;
  let rec work () =
    Mutex.lock lock;
    while Queue.is_empty queue && !reading > 0 && !failure = None do Condition.wait wake lock done;
    if Queue.is_empty queue || !failure <> None then begin
      Condition.broadcast wake; Mutex.unlock lock
    end else begin
      let p = Queue.pop queue in
      incr reading;
      Mutex.unlock lock;
      let found = try Ok (read p) with ex -> Error ex in
      Mutex.lock lock;
      let fresh = match found with
        | Error ex -> if !failure = None then failure := Some ex; []
        | Ok src ->
            Hashtbl.replace files p (Some src);
            List.filter (fun name ->
              not (Hashtbl.mem modules name) && (Hashtbl.add modules name ""; true)) src.imports in
      Mutex.unlock lock;
      let resolved = try Ok (List.map (fun name -> name,resolve dirs name) fresh) with ex -> Error ex in
      Mutex.lock lock;
      (match resolved with
       | Error ex -> if !failure = None then failure := Some ex
       | Ok rs -> List.iter (fun (name,q) -> Hashtbl.replace modules name q; offer q) rs);
      decr reading;
      Condition.broadcast wake;
      Mutex.unlock lock;
      work ()
    end in
  let jobs = max 1 (min jobs Parallel.capacity) in
  if jobs = 1 then work () else Parallel.with_pool (fun dispatch -> dispatch (jobs - 1) work);
  Option.iter raise !failure;
  let seen = Hashtbl.create 128 and ordered = Dynarray.create () in
  let ids = Hashtbl.create 128 in
  let rec visit p =
    match Hashtbl.find_opt seen p with
    | Some true -> ()
    | Some false -> fail "cyclic olean import at %s" p
    | None ->
        Hashtbl.add seen p false;
        let src = Option.get (Hashtbl.find files p) in
        List.iter (fun n -> visit (Hashtbl.find modules n)) src.imports;
        Hashtbl.add ids p (Dynarray.length ordered);
        Dynarray.add_last ordered src;
        Hashtbl.replace seen p true in
  List.iter visit paths;
  let sources = Iarray.init (Dynarray.length ordered) (Dynarray.get ordered) in
  let edges = Iarray.map (fun src ->
    List.map (fun n -> Hashtbl.find ids (Hashtbl.find modules n)) src.imports) sources in
  {sources;ids;edges;modules}

type decoded = { info : constant; deps : string list }
type slot = {
  owner : int;
  internal : bool;
  key : string;
  header : header;
  mutable result : decoded option;
}

let decode decoder slot =
  match slot.result with
  | Some x -> x
  | None ->
      let x = at decoder.label (fun () ->
        try
          (match slot.header.safety with
           | Safe -> () | Unsafe -> fail "unsafe declaration" | Partial -> fail "partial definition");
          let info = constant decoder slot.key slot.header in
          {info;deps=dependencies ~expand_strings:true info.decl}
        with Failure msg -> fail "%s: %s" slot.key msg) in
      slot.result <- Some x; x

(* Lean.Environment.subsumesInfo only merges duplicate axioms whose
   types have an already-known proposition as fully applied head. *)
let proposition lookup ty =
  let open Term in
  let rec strip t = match t.node with Pi (_,b) -> strip b | _ -> t in
  let head,args = spine (strip ty) in
  let rec result ty args = match ty.node,args with
    | Sort Level.Zero,[] -> true
    | Pi (_,b),_::rest -> result b rest
    | _ -> false in
  match head.node with
  | Const (n,_) -> Option.fold ~none:false ~some:(fun d -> result d.ty args) (lookup n)
  | _ -> false

let subsumes lookup a b =
  let x = a.info.decl and y = b.info.decl in
  x.params = y.params && Term.same x.ty y.ty &&
  match x.kind,y.kind with
  | Theorem _,Theorem _ -> a.info.all = b.info.all
  | Theorem _,Axiom -> a.info.all = [x.name]
  | Axiom,Axiom -> proposition lookup x.ty
  | _ -> false

let index ~jobs ?(include_extra=fun _ -> false) ?(include_defaults=false) ?(eager=fun _ -> true) ?(include_private=fun _ -> false) ~full sources =
  let count = Iarray.length sources in
  let decoders = Iarray.mapi (fun i src -> create src i count) sources in
  (* A worker owns its module's pointer caches. Rooted reads defer term
     materialization until dependency traversal reaches a constant. *)
  let groups = Parallel.init ~jobs ~grain:1 count (fun owner ->
    let decoder = Iarray.get decoders owner in
    let src = Iarray.get sources owner in
    let materialize = full && eager owner in
    let entries = Iarray.map (fun (key,ptr,internal) ->
      let header = at src.path (fun () -> header src ptr) in
      let slot = {owner;key;header;internal;result=None} in
      if materialize && header.safety = Safe then ignore (decode decoder slot);
      slot) src.constants in
    if materialize then begin
      Term.Ids.reset decoder.exprs; Term.Ids.reset decoder.levels;
      Term.Ids.reset decoder.hidden; Term.Ids.reset src.names.table
    end;
    entries) in
  let get slot = decode (Iarray.get decoders slot.owner) slot in
  let slots = Hashtbl.create 65536 and roots = ref [] in
  let existing n = Option.map (fun slot -> (get slot).info.decl) (Hashtbl.find_opt slots n) in
  Iarray.iter (Iarray.iter (fun slot ->
    let n = slot.key in
    match Hashtbl.find_opt slots n with
    | None ->
        Hashtbl.add slots n slot;
        if full && slot.header.safety <> Unsafe &&
           (not slot.internal ||
            (slot.header.safety = Safe && include_extra n) ||
            (include_defaults && String.ends_with ~suffix:"._default" n &&
             not (String.starts_with ~prefix:"_private." n)) ||
            (* import all exposes the private logical declarations.
               Compiler-only partial workers are not extra roots. If a
               user selects one, or a checked term depends on it, decode
               still rejects that edge just as it rejects unsafe code. *)
            (include_private slot.owner && slot.header.safety=Safe &&
             String.starts_with ~prefix:"_private." n))
        then roots := n::!roots
    | Some old ->
        let a = get slot and b = get old in
        if subsumes existing a b then Hashtbl.replace slots n slot
        else if not (subsumes existing b a) then fail "conflicting imported declaration %s" n)) groups;
  let find name = match Hashtbl.find_opt slots name with
    | None -> fail "unknown olean declaration %s" name
    | Some slot -> get slot in
  find,List.rev !roots,decoders

let package find d =
  let inductives all =
    let first = match all with [] -> fail "empty inductive group" | n::_ -> n in
    let types = List.map find all in
    let ctors = List.concat_map (fun t ->
      let owner = t.info.decl.name in
      match t.info.decl.kind with
      | Inductive k when k.all = all ->
          List.mapi (fun i name ->
            let c = find name in
            match c.info.decl.kind with
            | Constructor v when v.parent = owner && v.index = i -> c
            | _ -> fail "invalid constructor %s of %s" name owner) k.ctors
      | _ -> fail "inconsistent inductive group %s" owner) types in
    let nested = match (List.hd types).info.decl.kind with
      | Inductive k -> k.nested | _ -> assert false in
    let recursor name =
      let r = find name in
      match r.info.decl.kind with
      | Recursor k when k.all = all -> r
      | _ -> fail "invalid recursor %s" name in
    let recs = List.map (fun n -> recursor (n ^ ".rec")) all @
      List.init nested (fun i -> recursor (Printf.sprintf "%s.rec_%d" first (i+1))) in
    types @ ctors @ recs in
  let decl = d.info.decl in
  let group = match decl.kind with
    | Inductive k -> inductives k.all
    | Recursor k -> inductives k.all
    | Constructor k ->
        (match (find k.parent).info.decl.kind with
         | Inductive t -> inductives t.all
         | _ -> fail "invalid inductive parent %s" k.parent)
    | Quotient -> List.map (fun n ->
        let q = find n in
        if q.info.decl.kind <> Quotient then fail "invalid quotient package";
        q) ["Quot";"Quot.mk";"Quot.lift";"Quot.ind"]
    | _ -> [d] in
  if not (List.exists (fun x -> x == d) group) then fail "orphaned block member %s" decl.name;
  group

let order find roots =
  let state = Hashtbl.create 8192 and line = ref 0 and rev = ref [] in
  let emit block =
    incr line;
    List.iter (fun d ->
      let decl = d.info.decl in
      Hashtbl.replace state decl.name true;
      rev := {decl with line= !line} :: !rev) block in
  let rec visit name =
    match Hashtbl.find_opt state name with
    | Some true -> ()
    | Some false -> fail "cyclic definition involving %s" name
    | None ->
        let d = find name in
        let group = package find d in
        List.iter (fun x ->
          let n = x.info.decl.name in
          if Hashtbl.mem state n then fail "overlapping declaration group at %s" n;
          Hashtbl.add state n false) group;
        let quot = d.info.decl.kind = Quotient in
        if quot then visit "Eq";
        List.iter (fun x ->
          List.iter (fun dep ->
            if not (List.exists (fun m -> m.info.decl.name = dep) group) then visit dep)
            x.deps) group;
        if quot then List.iter (fun x -> emit [x]) group else emit group in
  List.iter visit roots;
  List.rev !rev

(* Every file of the graph: each module with its .server and .private
   parts when it has them. *)
let parts graph =
  Iarray.to_list graph.sources |> List.concat_map (fun (src : source) ->
    match src.names.ctx with
    | [p] -> [src.path,p]
    | [private_;server;main] -> [src.path,main;src.path ^ ".server",server;src.path ^ ".private",private_]
    | _ -> assert false)

(* Their exact bytes, copied out of the mappings: a mapping is not a
   snapshot of a file that changes later. *)
let snapshot graph = List.map (fun (path,(p : Compact.part)) -> path,Compact.contents p.data) (parts graph)

let environment ?include_extra ?(include_defaults=false) ~jobs ~roots graph =
  let find,defaults,decoders = index ~jobs ?include_extra ~include_defaults ~full:(roots=[]) graph.sources in
  let ds = order find (if roots=[] then defaults else roots) in
  let last_id = Iarray.fold_left (fun n d -> max n d.arena.next) 0 decoders in
  Env.of_list ~last_id ds

let load ~jobs ?(includes=[]) ?(roots=[]) ?(metadata=fun _ e -> e) path =
  let path = Unix.realpath path in
  let graph = closure ~jobs ~dirs:(search_path path includes) [path] in
  let files = List.map fst (parts graph) in
  metadata graph (environment ~jobs ~roots graph),files

let file ~jobs ?includes ?roots path = fst (load ~jobs ?includes ?roots path)
