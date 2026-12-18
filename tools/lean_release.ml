(* Only the repository's trusted exports define the supported binary ABI. *)
let metadata file =
  let open Yojson.Basic.Util in
  let lean = In_channel.with_open_bin file input_line |> Yojson.Basic.from_string
      |> member "meta" |> member "lean" in
  member "version" lean |> to_string, member "githash" lean |> to_string

let () =
  let version,commit = metadata Sys.argv.(2) in
  if metadata Sys.argv.(3) <> (version,commit) ||
     Sys.argv.(1) <> "leanprover/lean4:v" ^ version ||
     String.length commit <> 40 || String.length version > 33 then
    failwith "Lean pin and snapshots disagree, run python3 tools/refresh_prelude.py";
  Printf.printf "let version = %S\nlet commit = %S\n" version commit
