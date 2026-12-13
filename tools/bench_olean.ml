open Leanox

let () =
  let jobs = int_of_string Sys.argv.(1) in
  let start = Unix.gettimeofday () in
  let env = Olean.file ~jobs Sys.argv.(2) in
  let elapsed = Unix.gettimeofday () -. start in
  Printf.printf "%d %.6f\n" (Iarray.length env.Env.decls) elapsed
