(* Module identities are package-relative dotted names. DFS postorder
   fixes declaration and instance order independently of I/O completion. *)
type dependency = Local of int | Binary of string

type source = {
  path : string;
  module_name : string;
  modular : bool;
  header : Module_header.import list;
  import_names : string list;
  imports : int list;
  initial : bool;
  dependencies : dependency list;
  items : Parser.item iarray;
}
type parsed = {
  uses_extension : bool;
  tactics : (string * Tactic_syntax.form) list;
  prelude : Parser.prelude; text : string; modular : bool; implicit : bool; header : (int * Module_header.import) list; body : Parser.item iarray }
type t = {
  root : string;
  fragment : Parser.prelude;
  sources : source iarray;
  files : parsed Env.Names.t;
  parsed : int;
  dirs : string list;
  binaries : string list;
  explicit_init : bool;
  locals : unit Env.Names.t;
}

let package s = match String.index_opt s '.' with
  | None -> s | Some i -> String.sub s 0 i

let at path f =
  try f () with Failure msg -> failwith (path ^ ":" ^ msg)

let load ~jobs ?root ?previous ?(includes=[]) path =
  let path = Unix.realpath path in
  let root = match root with None -> Filename.dirname path | Some r -> Unix.realpath r in
  let dirs = Olean.search_dirs root includes in
  let prefix = if root = "/" then "/" else root ^ "/" in
  if not (String.starts_with ~prefix path) then failwith ("file outside source root: " ^ path);
  (* Defer canonicalization until after deduplication. Wide imports
     then share the same parallel I/O phase as source reads. *)
  let resolve file (line,id) =
    let target = Filename.concat root (String.map (function '.' -> '/' | c -> c) id ^ ".lean") in
    target,Some (file,line,id) in
  let binary target (file,line,id) =
    match Unix.realpath target with
    | actual when actual = target -> None
    | _ -> failwith ("noncanonical module path: " ^ target)
    | exception Unix.Unix_error (Unix.ENOENT,_,_) ->
        (match Olean.locate_module dirs id with
         | Some actual -> Some actual
         | None -> failwith (Printf.sprintf
             "%s:%d: missing import %s (%s or .olean in -I DIR or LEAN_PATH)" file line id target))
  in
  let tactic_scope file header =
    let imports_of id =
      let target,origin = resolve file (1,id) in
      match binary target (Option.get origin) with
      | Some actual -> snd (Olean.module_header actual)
      | None ->
          In_channel.with_open_bin target (fun ic ->
            let _,_,header,_,_ = Parser.header (Lexing.from_channel ic) in
            List.map snd header) in
    Tactic_syntax.resolve ~imports_of (List.map snd header) in
  let compiled = Hashtbl.create 32 and explicit_init = ref false in
  let pending = Hashtbl.create 32 and parsed = Hashtbl.create 32 in
  let fragment = ref Parser.Core in
  let cache = ref Env.Names.empty and changed = ref 0 in
  let rec discover pool files =
    let files = Iarray.of_list (List.filter (fun (p,_) ->
      if Hashtbl.mem pending p then false else (Hashtbl.add pending p (); true)) files) in
    let n = Iarray.length files in
    if n > 0 then begin
      let batch = Parallel.init ~pool ~jobs ~grain:1 n (fun i ->
        let path,origin = Iarray.get files i in
        match Option.bind origin (binary path) with
        | Some actual -> path,Either.Left actual
        | None ->
            let parse buf =
              let modular,implicit,header,stream = Parser.read buf in
              let uses_extension = Iarray.exists (fun (token:Lexer.token) ->
                Tactic_syntax.extension_keyword token.text) stream.tokens in
              let tactics = if uses_extension then tactic_scope path header else [] in
              let stream = {stream with tactics=Tactic_syntax.with_extensions tactics} in
              let body =
                if n = 1 then Parser.body ~pool ~jobs stream
                else Parser.body ~jobs:1 stream in
              {text="";modular;implicit;header;body;uses_extension;tactics;prelude=Parser.prelude body} in
            let file,reused = at path (fun () -> match previous with
              | None ->
                  let text = In_channel.with_open_bin path In_channel.input_all in
                  parse (Lexing.from_string text),false
              | Some files ->
                  let text = In_channel.with_open_bin path In_channel.input_all in
                  match Env.Names.find_opt path files with
                  | Some old when old.text = text &&
                      (not old.uses_extension || old.tactics = tactic_scope path old.header) ->
                      old,true
                  | _ ->
                      let parsed = parse (Lexing.from_string text) in
                      {parsed with text},false) in
            let deps = List.filter_map (fun (line,(spec:Module_header.import)) ->
              if spec.id="Init" then None else Some (resolve path (line,spec.id))) file.header in
            path,Either.Right (deps,file,reused)) in
      let next = Iarray.fold_left (fun acc (path,result) ->
        match result with
        | Either.Left actual -> Hashtbl.add compiled path actual; acc
        | Either.Right (deps,file,reused) ->
            fragment := max !fragment file.prelude;
            if not reused then incr changed;
            if Option.is_some previous then cache := Env.Names.add path file !cache;
            let explicit = List.exists (fun (_,i) -> i.Module_header.id = "Init") file.header in
            if explicit then explicit_init := true;
            let initial = file.implicit || explicit in
            let header = Module_header.imports ~initial:file.implicit file.header in
            Hashtbl.add parsed path (List.map fst deps,initial,file.modular,header,file.body);
            List.rev_append deps acc) [] batch in
      discover pool (List.rev next)
    end
  in
  Parallel.with_pool (fun pool -> discover pool [path,None]);
  let ids = Hashtbl.create 32 and order = Dynarray.create () in
  let seen = Hashtbl.create 32 and paths = ref [] in
  let rec visit chain path =
    match Hashtbl.find_opt ids path with
    | Some (-1) ->
        failwith ("cyclic import: " ^ String.concat " -> " (List.rev (path::chain)))
    | Some i -> i
    | None ->
        Hashtbl.add ids path (-1);
        let deps,initial,modular,header,items = Hashtbl.find parsed path in
        let import_names = List.map (fun i -> i.Module_header.id) header in
        let n = String.length prefix in
        let rel = String.sub path n (String.length path-n) in
        let module_name = String.map (function '/' -> '.' | c -> c) (Filename.remove_extension rel) in
        let dependencies = List.map (fun p ->
          match Hashtbl.find_opt compiled p with
          | None -> Local (visit (path::chain) p)
          | Some bin ->
              if not (Hashtbl.mem seen bin) then begin
                Hashtbl.add seen bin (); paths := bin :: !paths
              end;
              Binary bin) deps in
        let imports = List.filter_map (function Local i -> Some i | Binary _ -> None) dependencies in
        let i = Dynarray.length order in
        Dynarray.add_last order {path;module_name;modular;header;import_names;initial;dependencies;imports;items};
        Hashtbl.replace ids path i;
        i
  in
  ignore (visit [] path);
  let sources = Iarray.init (Dynarray.length order) (Dynarray.get order) in
  let locals = Iarray.fold_left (fun acc (src:source) ->
    Env.Names.add src.module_name () acc) Env.Names.empty sources in
  {root;dirs;locals;fragment= !fragment;binaries=List.rev !paths;explicit_init= !explicit_init;
   files= !cache;parsed= !changed;sources}
