(* The session fixes the fuel, entry path, axiom policy and search root.
   The previous snapshot is read-only throughout a build. Only publish
   the new graph after all declaration checks and validators succeed. *)
open Env

type stats = {
  files : int;
  parsed : int;
  commands : int;
  elaborated : int;
  declarations : int;
  checked : int;
  axioms : int;
}

type result = { env : Env.t; project : Project.t; stats : stats }
type certificate = { decl : decl; primitive : bool; reads : Reads.t }
type snapshot = {
  result : result;
  prelude_bytes : Imports.key;
  base : Imports.t;
  entries : Native.table;
  certificates : (string,certificate) Hashtbl.t;
}
type t = {
  path : string;
  root : string option;
  prelude : string option;
  includes : string list;
  roots : string list;
  jobs : int;
  fuel : int;
  no_axioms : bool;
  mutable previous : snapshot option;
}

let create ~jobs ~fuel ?root ?prelude ?(includes=[]) ?(roots=[]) ?(no_axioms=false) path =
  if jobs < 1 || fuel < 1 then invalid_arg "jobs and fuel must be positive";
  {path;root;prelude;includes;roots;jobs;fuel;no_axioms;previous=None}

let reset s = s.previous <- None

let verify ~jobs ~fuel previous env =
  let required = Primitive.required env in
  let n = Iarray.length env.decls in
  let batch = Parallel.init ~jobs ~grain:1 n (fun i ->
    let decl = Iarray.get env.decls i in
    let primitive = Names.mem decl.name required in
    match Hashtbl.find_opt previous decl.name with
    | Some old when old.primitive = primitive && Reads.same_decl decl old.decl &&
                    Reads.valid env decl.line old.reads -> old,true
    | _ ->
        let error,reads = Reads.record env decl.line (fun snapshot ->
          Kernel.verdict ~required ~fuel snapshot decl) in
        (match error with
         | None -> {decl;primitive;reads},false
         | Some (d,msg) -> failwith (Printf.sprintf "kernel rejected %s (position %d): %s"
             d.name d.line msg))) in
  let next = Hashtbl.create n and checked = ref 0 in
  Iarray.iter (fun (cert,hit) ->
    if not hit then incr checked;
    Hashtbl.add next cert.decl.name cert) batch;
  next,!checked

let rebuild s project prelude_bytes decode previous =
  let jobs = s.jobs and fuel = s.fuel in
  let base,offset,entries,certificates = match previous with
    | None ->
        let base : Imports.t = decode () in
        base,base.last_id,Hashtbl.create 0,Hashtbl.create 0
    | Some p -> p.base,p.result.env.last_id,p.entries,p.certificates in
  let cache = Native.{previous=entries;current=Hashtbl.create (Hashtbl.length entries);reused=0} in
  let env = Native.build ~jobs ~fuel ~cache ~base:{base with last_id=offset} project in
  let axioms = Iarray.fold_left (fun count d -> match d.kind with
    | Axiom ->
        if s.no_axioms then failwith ("disallowed axiom " ^ d.name);
        count+1
    | _ -> count) 0 env.decls in
  let certificates,checked = verify ~jobs ~fuel certificates env in
  let commands = Hashtbl.length cache.current in
  let stats = {files=Iarray.length project.sources;parsed=project.parsed;commands;
               elaborated=commands-cache.reused;declarations=Iarray.length env.decls;
               checked;axioms} in
  {result={env;project;stats};prelude_bytes;base;entries=cache.current;certificates}

let check ?validate_source ?(validate=fun _ _ -> ()) s =
  let files = match s.previous with None -> Names.empty | Some p -> p.result.project.files in
  let project = Project.load ~jobs:s.jobs ?root:s.root ~includes:s.includes ~previous:files s.path in
  let previous = Option.map (fun p -> p.prelude_bytes,p.base) s.previous in
  let prelude_bytes,decode =
    Imports.prepare ?previous ~jobs:s.jobs ~includes:s.includes ~roots:s.roots s.prelude project in
  let previous = match s.previous with
    | Some p when p.prelude_bytes == prelude_bytes -> Some p
    | _ -> None in
  let snapshot = match previous with
    | Some p when project.parsed = 0 && p.result.project.root = project.root &&
        Iarray.length project.sources = p.result.stats.files &&
        Iarray.for_all2 (fun (a:Project.source) (b:Project.source) ->
          a.path = b.path && a.dependencies = b.dependencies && a.initial = b.initial) project.sources p.result.project.sources ->
        let stats = {p.result.stats with parsed=0;elaborated=0;checked=0} in
        {p with result={p.result with project;stats}}
    | _ -> rebuild s project prelude_bytes decode previous in
  Option.iter (fun check -> check ~inputs:(List.map fst prelude_bytes.files) project) validate_source;
  validate project snapshot.result.env;
  s.previous <- Some snapshot;
  snapshot.result
