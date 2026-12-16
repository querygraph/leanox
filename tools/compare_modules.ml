(* Usage: compare_modules JOBS REFERENCE CANDIDATE < module-names *)
open Leanox

let () =
  let jobs = int_of_string Sys.argv.(1) in
  let names = In_channel.input_lines stdin |> Iarray.of_list in
  if jobs < 1 || Iarray.length names = 0 then
    failwith "expected a positive worker count and module names on stdin";
  let results = Parallel.init ~jobs ~grain:1 (Iarray.length names) (fun i ->
    let name = Iarray.get names i in
    let file arg = Olean.resolve [Sys.argv.(arg)] name in
    try Ok (Olean_compare.check (file 2) (file 3)) with
    | Failure msg | Sys_error msg | Invalid_argument msg -> Error (name,msg)
    | Stack_overflow -> Error (name,"object nesting too deep")) in
  let n = ref 0 and errors = ref 0 in
  Iarray.iter (function
    | Ok count -> n := !n + count
    | Error (name,msg) -> incr errors; Printf.eprintf "%s: %s\n" name msg) results;
  Printf.printf "%d modules compared, %d different, %d declarations in matching modules\n%!"
    (Iarray.length names) !errors !n;
  if !errors > 0 then exit 1
