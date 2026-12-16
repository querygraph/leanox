(* Compare the exact import list, in order, with Lean's installed binary.
   This tests the module header grammar independently of declaration support. *)
open Leanox

let read path =
  let modular,initial,specs,_,_ = In_channel.with_open_bin path (fun ic ->
    Parser.header (Lexing.from_channel ic)) in
  modular,Module_header.imports ~initial specs

(* The bootstrap consumes Lean's --deps-json schema. Parse source only,
   before the corresponding binary modules exist. Keep one row per path,
   including failures, in input order regardless of worker scheduling. *)
let dependencies jobs =
  let paths = In_channel.input_lines stdin |> Iarray.of_list in
  (* Name.toString elides redundant escapes, including around keywords. *)
  let escape part =
    if Lexer.bare_identifier (Lexing.from_string part) then part else "«" ^ part ^ "»" in
  let edge (i : Module_header.import) =
    `Assoc ["importAll",`Bool i.all; "isExported",`Bool i.exported;
            "isMeta",`Bool i.meta; "module",`String (Parser.identifier ~escape i.id)] in
  let parse i =
    let path = Iarray.get paths i in
    try
      let modular,imports = read path in
      let result = `Assoc ["imports",`List (List.map edge imports); "isModule",`Bool modular] in
      `Assoc ["errors",`List []; "result",result]
    with Failure msg | Sys_error msg ->
      `Assoc ["errors",`List [`String (path ^ ": " ^ msg)]] in
  let rows = Parallel.init ~jobs ~grain:4 (Iarray.length paths) parse in
  Yojson.Safe.to_channel stdout (`Assoc ["imports",`List (Iarray.to_list rows)]);
  print_newline ()

let check jobs prefix =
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
  let facades = Array.length Sys.argv > 3 && Sys.argv.(3)="--facades" in
  if coverage || facades then begin
    let parse i =
      let path = Iarray.get inputs i in
      try
        let _,_,_,stream = In_channel.with_open_bin (Filename.concat src (path ^ ".lean"))
            (fun ic -> Parser.read (Lexing.from_channel ic)) in
        let items = Parser.body ~jobs:1 stream in
        let count = Iarray.fold_left (fun n -> function Parser.Declaration _ -> n+1 | _ -> n) 0 items in
        (* An open or a deriving command need not contain a declaration
           node, but can still require elaboration or generate constants. *)
        let facade = facades && Iarray.for_all (function
          | Parser.Enter _ | Section _ | End _ | Setting _ | LeanLimit _ -> true
          | _ -> false) items in
        path,Ok (count,facade)
      with Failure msg | Sys_error msg -> path,Error msg in
    let results = Parallel.init ~jobs ~grain:1 (Iarray.length inputs) parse in
    let parsed = ref 0 and active = ref 0 in
    Iarray.iter (function
      | path,Ok (count,facade) ->
          incr parsed;
          if count>0 then incr active;
          if facade then print_endline path
          else if coverage then Printf.printf "%s\t%d\n" path count
      | path,Error msg -> if coverage then Printf.printf "%s\terror\t%s\n" path msg) results;
    Printf.eprintf "%d/%d files parsed, %d with declarations\n%!" !parsed (Iarray.length inputs) !active
  end else begin
    let start = Unix.gettimeofday () in
    let results = Parallel.init ~jobs ~grain:4 (Iarray.length inputs) (fun i ->
      let path = Iarray.get inputs i in
      try
        let modular,header = read (Filename.concat src (path ^ ".lean")) in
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

let () =
  let jobs = int_of_string Sys.argv.(1) in
  match Sys.argv.(2) with
  | "--deps-json" -> dependencies jobs
  | prefix -> check jobs prefix
