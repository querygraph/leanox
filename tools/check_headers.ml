(* Compare the exact import list, in order, with Lean's installed binary.
   This tests the module header grammar independently of declaration support. *)
open Leanox

let () =
  let jobs = int_of_string Sys.argv.(1) and prefix = Sys.argv.(2) in
  let src = Filename.concat prefix "src/lean" and lib = Filename.concat prefix "lib/lean" in
  let rec collect path acc =
    let file = Filename.concat src path in
    if Sys.is_directory file then
      Array.fold_left (fun acc p -> collect (Filename.concat path p) acc) acc (Sys.readdir file)
    else if Filename.check_suffix path ".lean" then Filename.chop_suffix path ".lean"::acc
    else acc in
  let inputs = ["Init";"Std";"Lean"] |> List.fold_left (fun acc p -> collect p (p::acc)) []
    |> List.sort String.compare |> Iarray.of_list in
  let coverage = Array.length Sys.argv > 3 && Sys.argv.(3)="--coverage" in
  let graph = Array.length Sys.argv > 3 && Sys.argv.(3)="--imports" in
  if coverage then begin
    let parse i =
      let path = Iarray.get inputs i in
      try
        let _,_,_,stream = In_channel.with_open_bin (Filename.concat src (path ^ ".lean"))
            (fun ic -> Parser.read (Lexing.from_channel ic)) in
        let items = Parser.body ~jobs:1 stream in
        let count = Iarray.fold_left (fun n -> function Parser.Declaration _ -> n+1 | _ -> n) 0 items in
        path,Ok count
      with Failure msg | Sys_error msg -> path,Error msg in
    let results = Parallel.init ~jobs ~grain:1 (Iarray.length inputs) parse in
    let parsed = ref 0 and active = ref 0 in
    Iarray.iter (function
      | path,Ok count ->
          incr parsed;
          if count>0 then incr active;
          Printf.printf "%s\t%d\n" path count
      | path,Error msg -> Printf.printf "%s\terror\t%s\n" path msg) results;
    Printf.eprintf "%d/%d files parsed, %d with declarations\n%!" !parsed (Iarray.length inputs) !active
  end else begin
    let start = Unix.gettimeofday () in
    let results = Parallel.init ~jobs ~grain:4 (Iarray.length inputs) (fun i ->
      let path = Iarray.get inputs i in
      try
        let modular,initial,imports,_,_ = In_channel.with_open_bin
            (Filename.concat src (path ^ ".lean")) (fun ic -> Parser.header (Lexing.from_channel ic)) in
        let header = (if initial then Module_header.implicit else []) @ List.map snd imports in
        let expected = Olean.module_header (Filename.concat lib (path ^ ".olean")) in
        if (modular,header)<>expected then failwith "different module header";
        Ok header
      with Failure msg | Sys_error msg -> Error (path,msg)) in
    let count = ref 0 and errors = ref 0 in
    Iarray.iteri (fun i -> function
      | Ok header ->
          count := !count + List.length header;
          if graph then begin
            let id = String.map (function '.' -> '/' | c -> c) in
            print_string (Iarray.get inputs i);
            List.iter (fun spec -> Printf.printf "\t%s" (id spec.Module_header.id)) header;
            print_newline ()
          end
      | Error (p,msg) -> Printf.eprintf "%s: %s\n" p msg; incr errors) results;
    if not graph then Printf.printf "%d headers, %d imports matched, %d failures, %.4fs\n%!"
      (Iarray.length inputs) !count !errors (Unix.gettimeofday () -. start);
    if !errors<>0 then exit 1
  end
