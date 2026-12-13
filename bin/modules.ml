(* Write to a separate staging directory. Check all parts before publishing
   any result. Each rename replaces one file at a time. *)
open Leanox

let rec mkdir path =
  if not (Sys.file_exists path) then (mkdir (Filename.dirname path); Unix.mkdir path 0o755)
  else if not (Sys.is_directory path) then failwith ("expected a directory: " ^ path)

let relative (src:Project.source) =
  if not (Filename.check_suffix src.path ".lean") ||
     not (String.is_valid_utf_8 src.module_name) ||
     not (String.for_all (function
       | 'A'..'Z' | 'a'..'z' | '0'..'9' | '_' | '.' | '\'' | '?' | '!' | '\128'..'\255' -> true
       | _ -> false) src.module_name) ||
     List.exists (fun s -> s = "" || not (Parser.ident s)) (String.split_on_char '.' src.module_name)
  then failwith ("expected a Lean module path: " ^ src.path);
  if List.mem src.module_name src.import_names then failwith ("self import: " ^ src.module_name);
  let path = String.map (function '.' -> '/' | c -> c) src.module_name in
  if not (String.ends_with ~suffix:("/" ^ path ^ ".lean") src.path) then
    failwith ("ambiguous module path: " ^ src.path);
  path ^ ".olean"

let rec remove path =
  if (Unix.lstat path).st_kind = Unix.S_DIR then begin
    Array.iter (fun f -> remove (Filename.concat path f)) (Sys.readdir path);
    Unix.rmdir path
  end else Sys.remove path

(* Lean.findOLean resolves a whole package at once. When rebuilding a
   module within an installed package, make its exact binary dependencies
   visible under the staging root too. Only link individual input files,
   never a writable shared directory. Cleanup uses lstat. *)
let stage_dependencies (project:Project.t) inputs dir =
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
      if not (Sys.file_exists path) then Unix.symlink file path) rel) inputs

let replay ~jobs (project:Project.t) dir =
  let env = Unix.environment () |> Array.to_list
    |> List.filter (fun s -> not (String.starts_with ~prefix:"LEAN_PATH=" s)) in
  let env = Array.of_list (("LEAN_PATH=" ^ String.concat ":" project.dirs)::env) in
  let modules = Iarray.to_list (Iarray.map (fun (s:Project.source) -> s.module_name) project.sources) in
  Frontend.temp ".lean" (fun bridge ->
    Out_channel.with_open_bin bridge (fun oc -> output_string oc Replay_source.source);
    let argv = Array.of_list (["lean";"-j";string_of_int jobs;"--run";bridge;"--staged";dir] @ modules) in
    let pid = Unix.create_process_env "lean" argv env Unix.stdin Unix.stderr Unix.stderr in
    match snd (Unix.waitpid [] pid) with
    | Unix.WEXITED 0 -> ()
    | _ -> failwith "standard Lean rejected generated modules")

let publish ~interfaces ~jobs ~fuel ~env ~abi ~roots ~oracle ~output ~inputs (project:Project.t) units =
  let start = Unix.gettimeofday () in
  mkdir output;
  let output = Unix.realpath output in
  let paths = Iarray.map relative project.sources in
  let targets = Iarray.mapi (fun i path ->
    let target = Filename.concat output path in
    let parent = Filename.dirname target in
    mkdir parent;
    if Unix.realpath parent <> parent then failwith ("noncanonical output path: " ^ parent);
    if Sys.file_exists target && (Sys.is_directory target || List.mem (Unix.realpath target) inputs)
    then failwith ("refusing to overwrite input module or directory " ^ target);
    let modular = (Iarray.get project.sources i).modular in
    let companions = [target ^ ".server";target ^ ".private"] in
    let stem = Filename.chop_suffix target ".olean" in
    let exists p = try ignore (Unix.lstat p); true with Unix.Unix_error (Unix.ENOENT,_,_) -> false in
    let invalid p = (Unix.lstat p).st_kind <> Unix.S_REG || List.mem (Unix.realpath p) inputs in
    let companions = (stem ^ ".ir.sig") :: (stem ^ ".ir") :: companions in
    if List.exists exists companions &&
        (not modular || not (List.for_all exists (target::companions)) ||
         List.exists invalid (target::companions)) then
      failwith ("existing module has companion files, use a separate output directory: " ^ target);
    target) paths in
  let staging = Filename.temp_dir ~temp_dir:output ".leanox-" "" in
  Fun.protect ~finally:(fun () -> remove staging) (fun () ->
    let paths = Iarray.map (fun rel ->
      let p = Filename.concat staging rel in mkdir (Filename.dirname p); p) paths in
    Olean_write.write ~interfaces ~jobs ~fuel ~env ~abi ~roots units paths;
    let elapsed = Unix.gettimeofday () -. start in
    if oracle then begin
      stage_dependencies project inputs staging;
      replay ~jobs project staging
    end;
    let publish_start = Unix.gettimeofday () in
    Iarray.iteri (fun i p ->
      let target = Iarray.get targets i in
      if (Iarray.get project.sources i).modular then begin
        let stem path = Filename.chop_suffix path ".olean" in
        List.iter (fun suffix -> Unix.rename (stem p ^ suffix) (stem target ^ suffix)) [".ir";".ir.sig"];
        List.iter (fun suffix -> Unix.rename (p ^ suffix) (target ^ suffix)) [".private";".server"]
      end;
      Unix.rename p target) paths;
    let count = Iarray.length paths in
    let elapsed = elapsed +. (Unix.gettimeofday () -. publish_start) in
    Printf.eprintf "wrote %d module%s in %.4fs to %s\n%!" count (if count=1 then "" else "s") elapsed output)
