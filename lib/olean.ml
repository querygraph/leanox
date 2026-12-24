(* Direct module import, adapted from slean-olean/{closure,decls,export}.
   Import full module data, as leanexport does for a non-module client. *)
open Env
open Olean_decode
let fail = Compact.fail

let module_header path = at path (fun () ->
  let main = Compact.part path in
  let image = [main] in
  let root = Compact.module_root image main in
  Compact.bool root 0,imports_of {ctx=image;table=Term.Ids.create 32;on_name=(fun _ _ -> ())} root)

(* Where Lean itself looks: LEAN_PATH, then the toolchain's library
   under LEAN_SYSROOT. `lake env` sets both. *)
let environment_dirs () =
  let path = match Sys.getenv_opt "LEAN_PATH" with
    | None -> []
    | Some p -> List.filter ((<>) "") (String.split_on_char ':' p) in
  match Sys.getenv_opt "LEAN_SYSROOT" with
  | Some root when root <> "" -> path @ [Filename.concat root "lib/lean"]
  | _ -> path

let search_dirs dir includes =
  let rec ancestors dir =
    if Sys.file_exists (Filename.concat dir "Init.olean") then [dir] else
    let parent = Filename.dirname dir in
    if parent = dir then [] else ancestors parent in
  (* The file's own directory is a guess at its root, so what the
     caller and the environment name come first: a nested module's
     directory may hold another Init. *)
  includes @ environment_dirs () @ (dir :: ancestors dir)

let search_path path includes = search_dirs (Filename.dirname path) includes

let locate_module dirs name =
  Option.map Unix.realpath (Module_files.locate dirs name ".olean")

(* A module named as Lean names it, found as an import would be. *)
let module_file includes name = locate_module (includes @ environment_dirs ()) name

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

(* The one Lean release whose files a closure holds, if any. *)
let release graph =
  Iarray.fold_left (fun found (src : source) ->
    let r = Compact.origin src.names.ctx in
    match found with
    | Some r' when r' != r -> fail "%s is a file of Lean %s among those of %s" src.path r.version r'.Compact.version
    | _ -> Some r) None graph.sources

(* Only the kernel's own loader reads other releases (Olean_store). *)
let require_target graph = match release graph with
  | Some r when r != Compact.target ->
      fail "this command needs files of Lean %s, not %s" Compact.version r.version
  | _ -> ()

(* The modules that [known] names, and what only they import, are left
   out. *)
let closure ~jobs ~dirs ?(known=fun _ -> false) paths =
  let imports (src : source) = List.filter (fun name -> not (known name)) src.imports in
  let sources,ids,modules = Module_files.discover ~jobs ~kind:"olean"
    ~read ~imports ~resolve:(resolve dirs) paths in
  let edges = Iarray.map (fun src ->
    List.map (fun n -> Hashtbl.find ids (Hashtbl.find modules n)) (imports src)) sources in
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

let index ~jobs ?(release_after_decode=false) ?(include_extra=fun _ -> false)
    ?(include_defaults=false) ?(eager=fun _ -> true) ?(include_private=fun _ -> false)
    ~full sources =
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
      Term.Ids.reset decoder.hidden; Term.Ids.reset src.names.table;
      (* Every safe slot now owns its decoded result. All other slots
         fail on their safety tag before reading any mapped fields. *)
      if release_after_decode then Compact.release src.names.ctx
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
            (include_defaults && (String.ends_with ~suffix:"._default" n ||
                                  String.ends_with ~suffix:"._inherited_default" n) &&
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

(* Every file of a module, and of the graph: the module with its .server
   and .private parts when it has them. *)
let parts_of (src : source) =
  match src.names.ctx with
  | [p] -> [src.path,p]
  | [private_;server;main] -> [src.path,main;src.path ^ ".server",server;src.path ^ ".private",private_]
  | _ -> assert false
let parts graph = List.concat_map parts_of (Iarray.to_list graph.sources)

(* Their exact bytes, copied out of the mappings: a mapping is not a
   snapshot of a file that changes later. *)
let snapshot graph = List.map (fun (path,(p : Compact.part)) -> path,Compact.contents p.data) (parts graph)

let environment ?release_after_decode ?include_extra ?(include_defaults=false) ~jobs ~roots graph =
  let find,defaults,decoders = index ~jobs ?release_after_decode ?include_extra
    ~include_defaults ~full:(roots=[]) graph.sources in
  let ds = order find (if roots=[] then defaults else roots) in
  let last_id = Iarray.fold_left (fun n d -> max n d.arena.next) 0 decoders in
  let edition = match release graph with
    | Some r -> r.edition | None -> Compact.target.edition in
  Env.of_list ~edition ~last_id ds

let load ~jobs ?(includes=[]) ?(roots=[]) ?metadata path =
  let path = Unix.realpath path in
  let graph = closure ~jobs ~dirs:(search_path path includes) [path] in
  let files = List.map fst (parts graph) in
  (* Only this load owns the mappings. A metadata consumer still
     needs the graph after decoding, as does a rooted traversal. *)
  let env = environment ~release_after_decode:(Option.is_none metadata) ~jobs ~roots graph in
  match metadata with
  | None -> env,files
  | Some enrich -> enrich graph env,files

let file ~jobs ?includes ?roots path = fst (load ~jobs ?includes ?roots path)
