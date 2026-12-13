(* Capture the compiler and dependency paths selected by Dune. *)
let () =
  let file i =
    if Sys.argv.(1)="1" then "" else Unix.realpath Sys.argv.(i+2) in
  Printf.printf "let version = %S\n" Sys.argv.(2);
  Printf.printf "let compiler = %S\nlet libraries = [%S;%S]\n"
    (file 1) (file 2) (file 3)
