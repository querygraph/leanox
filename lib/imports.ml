(* Binary declarations have a single global position and term identity.
   Source files see a persistent view containing just their imports. *)
open Env

module Seen = Set.Make(Int)

type block = {
  id : int;
  imports : block list;
  (* The public part uses the same kernel types but may hide bodies. *)
  interface : (Module_header.import list * decl list * Olean_extensions.entry list * string list) option;
  own : decl list;
  quote_only : string list;
  metadata : Olean_extensions.entry list option;
}

type view = Env.t * Seen.t
type t = {
  decls : decl iarray;
  max_fields : int;
  last_id : int;
  initial : block option;
  inline_attrs : inline_attr Names.t;
  by_path : block Names.t;
  module_names : string Names.t;
  (* Only the build coordinator constructs or reuses these views. *)
  starts : (int,view) Hashtbl.t;
  mutable after_initial : (int * view) option;
}

let empty = Env.of_list ~last_id:0 []

let add env d =
  match Names.find_opt d.name env.names with
  | Some existing when existing == d -> env
  | Some existing when existing.ty == d.ty && existing.line=d.line ->
      (* Olean.index has already reconciled repeated library theorems.
         Two public views may wrap that same declaration separately. *)
      (match existing.kind,d.kind with
       | Axiom,Theorem _ -> {env with names=Names.add d.name d env.names}
       | (Axiom | Theorem _),Axiom -> env
       | _ -> failwith ("duplicate declaration " ^ d.name))
  | Some _ -> failwith ("duplicate declaration " ^ d.name)
  | None -> {env with names=Names.add d.name d env.names}

let publish (env:Env.t) b =
  let env = match b.quote_only with
    | [] -> env
    | ns -> {env with quote_only=List.fold_left (fun m n -> Names.add n () m) env.quote_only ns} in
  match b.metadata with
  | None -> List.fold_left Application.index_one env b.own
  | Some entries -> List.fold_left Olean_extensions.publish env entries

let rec merge ((env,seen) as view) b =
  if Seen.mem b.id seen then view else
  let env,seen = List.fold_left merge (env,seen) b.imports in
  publish (List.fold_left add env b.own) b,Seen.add b.id seen

let insert base ((env,seen) as view) b =
  if not (Seen.is_empty seen && Names.is_empty env.names) then begin
    (* A typical source starts with implicit Init followed by import Lean.
       Reuse only the exact initial maps. Identical sets of binaries can
       otherwise conceal different local declarations or instance order.
       Retain one extension to bound memory for unrelated imports. *)
    match base.initial with
    | Some seed when (match Hashtbl.find_opt base.starts seed.id with
        | Some (initial,visited) -> env == initial && seen == visited
        | None -> false) ->
        (match base.after_initial with
         | Some (id,cached) when id=b.id -> cached
         | _ ->
             let result = merge view b in
             base.after_initial <- Some (b.id,result);
             result)
    | _ -> merge view b
  end else
  match Hashtbl.find_opt base.starts b.id with
  | Some start -> start
  | None ->
      let start = merge view b in
      Hashtbl.add base.starts b.id start;
      start

(* An imported record can contribute at most one generated proof per
   constructor field. Flattening may add fields from stored parents. *)
let field_bound n (d:decl) = match d.kind with
  | Constructor k -> max n k.fields
  | _ when String.ends_with ~suffix:"._flat_ctor" d.name -> max n (List.length d.labels)
  | _ -> n

let simple ?metadata (env:Env.t) =
  let initial = {id=0;imports=[];interface=None;quote_only=[];metadata;own=Iarray.to_list env.decls} in
  let starts = Hashtbl.create 1 in
  Hashtbl.add starts 0 (publish env initial,Seen.singleton 0);
  (* The kernel-only Init export omits compiler attributes. Preserve
     short-circuit evaluation of monadic Boolean notation there too. *)
  let inline_attrs = match metadata with
    | Some attrs -> Olean_extensions.add_attrs Names.empty attrs
    | None -> List.fold_left (fun attrs name ->
        if Names.mem name env.names then Names.add name MacroInline attrs else attrs)
        Names.empty ["andM";"orM"] in
  {initial=Some initial;max_fields=Iarray.fold_left field_bound 0 env.decls;inline_attrs;starts;after_initial=None;by_path=Names.empty;module_names=Names.empty;decls=env.decls;last_id=env.last_id}

(* Lean stores generated simp equations such as Nat.not_le._simp_1
   under internal names. The attribute is their only incoming edge.
   Inherited literals also need their flattened constructor. Select
   these as checked imports, leaving restricted
   prelude roots and each module's public interface in control of scope. *)
let extension_roots entries =
  let roots = Hashtbl.create 256 in
  Iarray.iter (List.iter (function
    | Olean_extensions.Simp (id,SimpTheorem _) when not (String.starts_with ~prefix:"_private." id) ->
        Hashtbl.replace roots id ()
    | Structure (id,{parents=_::_;_}) when not (String.starts_with ~prefix:"_private." id) ->
        Hashtbl.replace roots (id ^ ".mk._flat_ctor") ()
    | _ -> ())) entries;
  Hashtbl.mem roots

let decode ~jobs ~modular ~all_paths (graph:Olean.graph) entries initial roots paths =
  let count = Iarray.length graph.sources in
  let id = Hashtbl.find graph.ids in
  let reach paths =
    let visited = Array.make count false in
    let rec visit i =
      if not visited.(i) then begin
        visited.(i) <- true;
        List.iter visit (Iarray.get graph.edges i)
      end in
    List.iter (fun p -> visit (id p)) paths;
    visited in
  (* Eager workers own the ordinary imports. Retain the other modules'
     pointer caches for lazy decoding of the requested prelude terms. *)
  let ordinary = reach paths in
  let eager i = roots = [] || ordinary.(i) in
  let full = Array.make count false in
  let rec visit_all i =
    if not full.(i) then begin
      full.(i) <- true;
      let src = Iarray.get graph.sources i in
      List.iter2 (fun spec child -> if spec.Module_header.all then visit_all child)
        src.header (Iarray.get graph.edges i)
    end in
  List.iter (fun p -> visit_all (id p)) all_paths;
  let find,defaults,decoders = Olean.index ~jobs ~include_extra:(extension_roots entries) ~include_defaults:true ~eager ~include_private:(Array.get full)
      ~full:true graph.sources in
  (* A restricted prelude must not filter ordinary imports or gain
     declarations from another root. *)
  let selected,partial = match roots with
    | [] -> defaults,None
    | _ ->
        let seed = reach (Option.to_list initial) in
        let available = Hashtbl.create 65536 and included = Hashtbl.create 65536 in
        Iarray.iteri (fun i (s:Olean_decode.source) ->
          Iarray.iter (fun (name,_,_) ->
            if seed.(i) then Hashtbl.replace available name ();
            if ordinary.(i) then Hashtbl.replace included name ()) s.constants) graph.sources;
        let restricted name =
          if not (Hashtbl.mem available name) then failwith ("unknown prelude declaration " ^ name);
          find name in
        let partial = Hashtbl.create 1024 in
        List.iter (fun d -> Hashtbl.add partial d.name ()) (Olean.order restricted roots);
        roots @ List.filter (Hashtbl.mem included) defaults,Some partial in
  let ds = Olean.order find selected in
  let last_id = Iarray.fold_left (fun n (d:Olean_decode.decoder) ->
    max n d.arena.next) 0 decoders in
  let chosen = Hashtbl.create (List.length ds) in
  let max_fields = List.fold_left (fun n d ->
    Hashtbl.add chosen d.name d; field_bound n d) 0 ds in
  (* Read the separate exported constant tables on the same domain
     budget. Never substitute an interface axiom into the kernel export. *)
  (* A name quotation needs to resolve e.g. the unsafe axiom lcCast.
     Keep these names separate from the checked declaration map, and
     obtain the public set from the actual interface of each module. *)
  let quote_only (src:Olean_decode.source) =
    Iarray.fold_left (fun acc (name,ptr,internal) ->
      if not internal && not (Hashtbl.mem chosen name) &&
         (Olean_decode.header src ptr).safety=Unsafe then name::acc else acc) [] src.constants in
  let interfaces = Parallel.init ~jobs ~grain:1 count (fun i ->
    let src = Iarray.get graph.sources i in
    if not (modular && src.modular) then None else
    let iface = Olean_decode.public src in
    let own = Iarray.fold_right (fun (name,ptr,_) acc ->
      match Hashtbl.find_opt chosen name with
      | None -> acc
      | Some d ->
          let h = Olean_decode.header iface ptr in
          (if h.tag=0 then {d with kind=Axiom} else d)::acc) iface.constants [] in
    let metadata = List.filter (fun e -> Hashtbl.mem chosen (Olean_extensions.key e))
        (Olean_extensions.read iface) in
    Some (src.header,own,metadata,quote_only iface)) in
  let blocks = Dynarray.create () and by_path = ref Names.empty in
  Iarray.iteri (fun i (s:Olean_decode.source) ->
    let own = Iarray.fold_right (fun (name,_,_) acc ->
      match Hashtbl.find_opt chosen name with
      | Some d -> d::acc | None -> acc) s.constants [] in
    let own = List.stable_sort (fun x y -> Int.compare x.line y.line) own in
    let imports = List.map (Dynarray.get blocks) (Iarray.get graph.edges i) in
    let metadata = Some (List.filter (fun e -> Hashtbl.mem chosen (Olean_extensions.key e)) (Iarray.get entries i)) in
    let b = {id=i;imports;own;metadata;quote_only=quote_only s;interface=Iarray.get interfaces i} in
    Dynarray.add_last blocks b;
    by_path := Names.add s.path b !by_path) graph.sources;
  let initial = match partial with
    | None -> Option.map (fun p -> Dynarray.get blocks (id p)) initial
    | Some set ->
        let seed = reach (Option.to_list initial) in
        let metadata = Iarray.mapi (fun i es -> if seed.(i) then
          List.filter (fun e -> Hashtbl.mem set (Olean_extensions.key e)) es else []) entries in
        Some {id=count;imports=[];interface=None;quote_only=[];metadata=Some (List.concat (Iarray.to_list metadata));
              own=List.filter (fun d -> Hashtbl.mem set d.name) ds} in
  let inline_attrs = Iarray.fold_left Olean_extensions.add_attrs Names.empty entries in
  let module_names = Hashtbl.fold (fun name path acc -> Names.add path name acc)
      graph.modules Names.empty in
  {decls=Iarray.of_list ds;max_fields;last_id;initial;inline_attrs;by_path= !by_path;module_names;starts=Hashtbl.create 8;after_initial=None}

(* File contents alone do not identify the seed. A source edit can
   switch from explicit imports only to an implicit Init with the same
   transitive files. *)
type key = {
  all_paths : string list;
  modular : bool;
  uses_initial : bool;
  fragment : Parser.prelude;
  initial : string option;
  paths : string list;
  files : (string * string) list;
  bindings : (string * string) list;
}

(* Validate paths as well as exact bytes. A new file in a directory
   earlier in the search path can supersede a transitive dependency.
   On a hit we can skip graph decoding and all its domain barriers. *)
let unchanged ~jobs dirs key =
  let bindings = Iarray.of_list key.bindings and files = Iarray.of_list key.files in
  let all entries check =
    Parallel.init ~jobs ~grain:4 (Iarray.length entries)
      (fun i -> check (Iarray.get entries i)) |> Iarray.for_all Fun.id in
  all bindings (fun (name,p) -> Olean.locate_module dirs name = Some p) &&
  all files (fun (path,bytes) ->
    try String.equal bytes (In_channel.with_open_bin path In_channel.input_all)
    with Sys_error _ -> false)

let prepare ~jobs ?on_binary ?previous ?(includes=[]) ?(roots=[]) prelude (project:Project.t) =
  let paths = project.binaries in
  let modular = Iarray.exists (fun (s:Project.source) -> s.modular) project.sources in
  let uses_initial = Iarray.exists (fun (s:Project.source) -> s.initial) project.sources in
  let initial = if not uses_initial then None else match prelude with
    | Some p -> Some (Unix.realpath p)
    | None when paths <> [] -> Some (Olean.resolve project.dirs "Init")
    | None when project.explicit_init -> Olean.locate_module project.dirs "Init"
    | None -> None in
  let dirs = match paths,initial with
    | [],Some p -> Olean.search_path p includes
    | _,Some p -> project.dirs @ Olean.search_path p []
    | _,None -> project.dirs in
  let check_locals bindings =
    List.iter (fun (name,_) ->
      if Names.mem name project.locals then
        failwith ("compiled dependency imports local source module " ^ name)) bindings in
  let all_paths = Iarray.fold_left (fun paths (src:Project.source) ->
    let specs = List.filter (fun i -> i.Module_header.id<>"Init") src.header in
    List.fold_left2 (fun paths spec dep -> match dep with
      | Project.Binary p when spec.Module_header.all -> p::paths
      | _ -> paths) paths specs src.dependencies) [] project.sources in
  let fragment =
    if uses_initial && paths=[] && initial=None then
      project.fragment
    else Parser.Core in
  let key files bindings = {all_paths;modular;uses_initial;fragment;initial;paths;files;bindings} in
  let binary = Option.fold ~none:false ~some:(fun p -> Filename.check_suffix p ".olean") initial in
  if roots <> [] && not binary then failwith "--prelude-root requires a binary prelude";
  match previous with
  | Some (k,base) when k.fragment=fragment && k.all_paths=all_paths && k.modular=modular && k.uses_initial = uses_initial && k.initial = initial && k.paths = paths
                       && unchanged ~jobs dirs k ->
      check_locals k.bindings;
      k,(fun () -> base)
  | _ ->
      match paths,initial with
      | [],None ->
          key [] [],(fun () -> simple (if not uses_initial then empty else match fragment with
            | Core -> Export.prelude ()
            | Loops -> Loops_prelude.load ()
            | Ranges -> Ranges_prelude.load ()))
      | [],Some p when not binary ->
          let bytes = In_channel.with_open_bin p In_channel.input_all in
          key [p,bytes] [],(fun () -> simple (Export.of_string ~jobs bytes))
      | _,Some _ when not binary -> failwith "binary imports require a binary or default prelude"
      | _ ->
          let graph = Olean.closure ~jobs ~dirs (Option.to_list initial @ paths) in
          Olean.require_target graph;
          Option.iter (fun collect -> collect graph) on_binary;
          let bindings = List.of_seq (Hashtbl.to_seq graph.modules) in
          check_locals bindings;
          let materialize () =
            let entries = Olean_extensions.collect ~jobs graph in
            if paths = [] && not modular then simple ~metadata:(List.concat (Iarray.to_list entries))
              (Olean.environment ~jobs ~include_extra:(extension_roots entries) ~include_defaults:true ~roots graph)
            else decode ~jobs ~modular ~all_paths graph entries initial roots paths in
          key (Olean.snapshot graph) bindings,materialize
