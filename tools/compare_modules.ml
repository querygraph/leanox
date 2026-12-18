(* Usage: compare_modules JOBS REFERENCE CANDIDATE [--imports | --ir | --theorem-statements]
   One module per line. With --imports, append each direct import
   after a tab, preserving duplicate regular and meta imports.
   --ir compares decoded companion declarations without executing them. *)
open Leanox

let () =
  let mode = match Array.length Sys.argv with
    | 4 -> `Decls
    | 5 when Sys.argv.(4) = "--imports" -> `Imports
    | 5 when Sys.argv.(4) = "--ir" -> `IR
    | 5 when Sys.argv.(4) = "--theorem-statements" -> `Theorem_statements
    | _ -> failwith "expected JOBS REFERENCE CANDIDATE [--imports | --ir | --theorem-statements]" in
  let jobs = int_of_string Sys.argv.(1) in
  let lines = In_channel.input_lines stdin |> Iarray.of_list in
  if jobs < 1 || Iarray.length lines = 0 then
    failwith "expected a positive worker count and module names on stdin";
  let check = match mode with
    | `IR -> fun ?imports:_ -> Ir_compare.check
    | `Theorem_statements -> Olean_compare.check ~theorem_statements:true
    | `Decls | `Imports -> Olean_compare.check ~theorem_statements:false in
  let results = Parallel.init ~jobs ~grain:1 (Iarray.length lines) (fun i ->
    let line = Iarray.get lines i in
    let name, imports =
      if mode <> `Imports then line, None else
      match String.split_on_char '\t' line with
      | name :: deps -> name, Some deps
      | [] -> assert false in
    let file arg = Olean.resolve [Sys.argv.(arg)] name in
    try Ok (check ?imports (file 2) (file 3)) with
    | Failure msg | Sys_error msg | Invalid_argument msg -> Error (name,msg)
    | Stack_overflow -> Error (name,"object nesting too deep")) in
  let n = ref 0 and errors = ref 0 in
  Iarray.iter (function
    | Ok count -> n := !n + count
    | Error (name,msg) -> incr errors; Printf.eprintf "%s: %s\n" name msg) results;
  Printf.printf "%d modules compared, %d different, %d %sdeclarations in matching modules\n%!"
    (Iarray.length lines) !errors !n (if mode = `IR then "IR " else "");
  if !errors > 0 then exit 1
