(* Build in a private directory on the target filesystem. Publish only
   after the compiler succeeds. No source data is interpreted by a shell. *)
open Leanox

let toolchain () =
  if Config.compiler<>"" then Config.compiler,Config.libraries else
  match Sys.getenv_opt "OPAM_SWITCH_PREFIX" with
  | Some prefix when not (Filename.is_relative prefix) ->
      let file name = Filename.concat prefix name in
      let compiler = file "bin/ocamlopt" in
      let roots = match Sys.getenv_opt "OCAMLPATH" with
        | None -> []
        | Some s -> String.split_on_char ':' s |> List.filter (fun s ->
            s<>"" && not (Filename.is_relative s)) in
      let archive name =
        let path root = Filename.concat root (name ^ "/" ^ name ^ ".cmxa") in
        let candidates = List.map path roots in
        Option.value ~default:(path (file "lib")) (List.find_opt Sys.file_exists candidates) in
      let libraries = List.map archive ["zarith";"yojson"] in
      if not (List.for_all Sys.file_exists (compiler::libraries)) then
        failwith "compile requires an active OxCaml switch with zarith and yojson";
      compiler,libraries
  | _ -> failwith "activate an OxCaml opam switch to compile, or use --emit-ml"

let build dir jobs unit_ =
  let compiler,libraries = toolchain () in
  let path name = Filename.concat dir name in
  let includes = List.concat_map (fun file -> ["-I";Filename.dirname file]) libraries in
  let compile args =
    let argv = Array.of_list ([compiler;"-O3";"-I";dir] @ includes @ args) in
    let pid = Unix.create_process compiler argv Unix.stdin Unix.stdout Unix.stderr in
    match snd (Unix.waitpid [] pid) with
    | Unix.WEXITED 0 -> ()
    | _ -> failwith "OxCaml compilation failed"
  in
  let source name text =
    let file = path (name ^ ".ml") in
    Out_channel.with_open_bin file (fun out -> output_string out text);
    file
  in
  let target = path "program" in
  let link objects program =
    compile (["-o";target] @ libraries @ objects @ [source "Program" program])
  in
  (* Small programs are cheaper to compile in a single invocation. *)
  let count = min jobs ((List.length unit_.Codegen.entries + 15) / 16) in
  if count < 2 then link [] (Codegen.flat unit_)
  else begin
    let base,parts,driver = Codegen.partition ~jobs:count unit_ in
    if Iarray.length parts < 2 then link [] (Codegen.flat unit_)
    else begin
      let object_file (name,text) =
        compile ["-c";source name text];
        path (name ^ ".cmx")
      in
      let common = object_file ("Leanox_base",base) in
      let objects = Parallel.init ~jobs ~grain:1 (Iarray.length parts)
        (fun i -> object_file (Iarray.get parts i)) in
      link (common::Iarray.to_list objects) driver
    end
  end;
  target

let write ~jobs ~source ~output unit_ =
  let dir = Filename.temp_dir ~temp_dir:(Filename.dirname output) ".leanox-" "" in
  Fun.protect ~finally:(fun () ->
    Array.iter (fun f -> Sys.remove (Filename.concat dir f)) (Sys.readdir dir);
    Unix.rmdir dir) (fun () ->
    let target = if source then begin
      let file = Filename.concat dir "Program.ml" in
      Out_channel.with_open_bin file (fun oc -> output_string oc (Codegen.flat unit_));
      file
    end else build (Unix.realpath dir) jobs unit_ in
    Option.iter (fun signature ->
      let file = Filename.concat dir "Program.mli" in
      Out_channel.with_open_bin file (fun oc -> output_string oc signature);
      Unix.rename file (output ^ "i")) unit_.interface;
    Unix.rename target output)
