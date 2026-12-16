let prepare program =
  Aot_root.register program;
  let registered = Hashtbl.mem program.Leanox.Ir_eval.compiled in
  if not (List.for_all registered ["exampleCall"; "twice"; "chooseCall"; "captureCall"]) || registered "bump" then
    failwith "unexpected AOT selection"

let () = Leanox.Ir_main.main ~prepare ()
