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

(* Compile local dependencies in import order. Never rely on old olean
   files from the caller's search path or write to the source tree. *)
let compare_source ~jobs (project:Leanox.Project.t) =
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
    Iarray.iteri (fun i (src:Leanox.Project.source) ->
      let flags = if i = Iarray.length project.sources - 1 then [] else
        let start = if project.root = "/" then 1 else String.length project.root + 1 in
        let rel = String.sub src.path start (String.length src.path - start) in
        let target = Filename.concat dir (Filename.chop_suffix rel ".lean" ^ ".olean") in
        mkdir (Filename.dirname target);
        ["-o";target] in
      let argv = Array.of_list (["lean";"-j";string_of_int jobs;"-R";project.root] @ flags @ [src.path]) in
      let pid = Unix.create_process_env "lean" argv env Unix.stdin Unix.stderr Unix.stderr in
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED 0 -> ()
      | _ -> failwith ("standard Lean rejected " ^ src.path)) project.sources)
