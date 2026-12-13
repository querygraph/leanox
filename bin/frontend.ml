(* Staged bootstrap: the pinned reference frontend supplies elaborated
   terms. No external checker is called on the NDJSON path. *)
let temp suffix f =
  let path = Filename.temp_file "leanox" suffix in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () -> f path)

let with_source ~jobs path roots f =
  temp ".lean" (fun bridge ->
    Out_channel.with_open_bin bridge (fun out -> output_string out Frontend_source.source);
    temp ".ndjson" (fun export ->
      let argv = Array.of_list (["lean"; "-j"; string_of_int jobs; "--run";
                                  bridge;path;export] @ roots) in
      let pid = Unix.create_process "lean" argv Unix.stdin Unix.stdout Unix.stderr in
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED 0 -> f export
      | _ -> failwith "Lean frontend failed"))

let replay path =
  if path = "-" then failwith "oracle replay requires a file";
  In_channel.with_open_bin path (fun ic ->
    match Yojson.Basic.from_string (input_line ic) with
    | `Assoc ["meta",_] -> ()
    | _ -> failwith "oracle replay requires export metadata");
  let pid = Unix.create_process "leanchecker"
      [|"leanchecker";"--from-export";Unix.realpath path|] Unix.stdin Unix.stderr Unix.stderr in
  match snd (Unix.waitpid [] pid) with
  | Unix.WEXITED 0 -> ()
  | _ -> failwith "standard Lean replay failed"

open Leanox

(* Lean.findOLean resolves a whole package at once. When rebuilding a
   module within an installed package, make its exact binary dependencies
   visible under the staging root too. Only link individual input files,
   never a writable shared directory. Cleanup uses lstat. *)
let stage_dependencies ~mkdir (project:Project.t) inputs dir =
  let roots = Iarray.fold_left (fun acc (src:Project.source) ->
    Env.Names.add (Project.package src.module_name) () acc) Env.Names.empty project.sources in
  let prefixes = List.filter_map (fun path ->
    match Unix.realpath path with
    | p -> Some (if p="/" then p else p ^ "/")
    | exception Unix.Unix_error _ -> None) project.dirs in
  List.iter (fun file ->
    let rel = List.find_map (fun prefix ->
      if not (String.starts_with ~prefix file) then None else
      let n = String.length prefix in
      let rel = String.sub file n (String.length file-n) in
      let head = List.hd (String.split_on_char '/' rel) in
      if Env.Names.mem (Project.package head) roots then Some rel else None) prefixes in
    Option.iter (fun rel ->
      let path = Filename.concat dir rel in
      mkdir (Filename.dirname path);
      let link src dst = if not (Sys.file_exists dst) then Unix.symlink src dst in
      link file path;
      (* Lean's source compiler loads executable code from the IR
         companions, in addition to the kernel module parts. *)
      if Filename.check_suffix file ".olean" then
        List.iter (fun ext ->
          let src = Filename.chop_suffix file ".olean" ^ ext in
          if Sys.file_exists src then link src (Filename.chop_suffix path ".olean" ^ ext))
          [".ir";".ir.sig"]) rel) inputs

(* Compile local dependencies in import order. Never rely on old olean
   files from the caller's search path or write to the source tree. *)
let compare_source ~jobs ~inputs (project:Leanox.Project.t) =
  let dir = Filename.temp_dir "leanox-oracle-" "" in
  let rec remove path =
    if (Unix.lstat path).st_kind = Unix.S_DIR then begin
      Array.iter (fun f -> remove (Filename.concat path f)) (Sys.readdir path);
      Unix.rmdir path
    end else Sys.remove path in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    let env = Unix.environment () |> Array.to_list
      |> List.filter (fun s -> not (String.starts_with ~prefix:"LEAN_PATH=" s)) in
    let env = Array.of_list (("LEAN_PATH=" ^ String.concat ":" (dir :: project.dirs))::env) in
    let rec mkdir dir =
      if not (Sys.file_exists dir) then (mkdir (Filename.dirname dir); Unix.mkdir dir 0o700) in
    (* Compiling a local file below Init, Std or Lean shadows its
       whole package on LEAN_PATH, including installed siblings. *)
    if Iarray.length project.sources > 1 then
      stage_dependencies ~mkdir project inputs dir;
    Iarray.iteri (fun i (src:Leanox.Project.source) ->
      let flags = if i = Iarray.length project.sources - 1 then [] else
        let start = if project.root = "/" then 1 else String.length project.root + 1 in
        let rel = String.sub src.path start (String.length src.path - start) in
        let target = Filename.concat dir (Filename.chop_suffix rel ".lean" ^ ".olean") in
        if Sys.file_exists target then failwith ("source shadows staged input " ^ target);
        mkdir (Filename.dirname target);
        ["-o";target] in
      let argv = Array.of_list (["lean";"-j";string_of_int jobs;"-R";project.root] @ flags @ [src.path]) in
      let pid = Unix.create_process_env "lean" argv env Unix.stdin Unix.stderr Unix.stderr in
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED 0 -> ()
      | _ -> failwith ("standard Lean rejected " ^ src.path)) project.sources)
