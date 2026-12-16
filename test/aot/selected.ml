let () =
  Aot_root.register ();
  let registered = Hashtbl.mem Leanox.Ir_eval.compiled in
  if not (registered "exampleCall" && registered "twice") || registered "bump" then
    failwith "unexpected AOT selection";
  Leanox.Ir_main.main ()
