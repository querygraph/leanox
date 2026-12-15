(* Times the compiled root function on a natural number argument. *)
let () =
  let n = int_of_string Sys.argv.(1) in
  let t = Unix.gettimeofday () in
  let r = Aot_gen.Aot_root.root (Aot_rt.of_int n) in
  let dt = Unix.gettimeofday () -. t in
  print_endline (Z.to_string (Aot_rt.z r));
  Printf.eprintf "aot %.0f ms\n" (dt *. 1000.)
