let prepare ~jobs program =
  Aot_root.register ~jobs program;
  let registered = Hashtbl.mem program.Leanox.Ir_eval.compiled in
  let check owner names =
    let linked = Hashtbl.mem program.modules owner in
    List.iter (fun name ->
      if registered name <> linked then failwith ("unexpected AOT selection for " ^ name)) names in
  check "Sample" ["externalCall"; "exampleCall"; "twice"; "chooseCall"; "captureCall"];
  check "Separate" ["independent"];
  if registered "bump" then failwith "compiled an unselected callee"

let () = Leanox.Ir_main.main ~prepare ()
