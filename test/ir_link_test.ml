(* Every machine must see one immutable declaration, even when
   several domains ask for its body before any has decoded it. *)
open Leanox

let () =
  let dir = Sys.argv.(1) in
  let path = Filename.concat dir "Init/Prelude.ir" in
  let program = Ir_eval.link ~dirs:[dir ^ "/"] ~jobs:8 [path] in
  let m = Hashtbl.find program.modules "Init.Prelude" in
  assert (Iarray.length m.decls > 0);
  assert (List.assoc "Lean.IR.declMapExt" (Ir.entries path) = Iarray.length m.decls);
  let main = Filename.concat dir "Init/Prelude.olean" in
  let public = Ir.entries main in
  let server = Ir.entries (main ^ ".server") in
  let private_ = Ir.entries (main ^ ".private") in
  assert (public <> server && server <> private_ && public <> private_);
  let copies = Leanox_core.Parallel.init ~jobs:8 ~grain:1 8 (fun _ ->
    Iarray.map (fun e ->
      let id = Ir.id e in
      assert (Ir_eval.compiled_in program id = Some m.module_name);
      Option.get (Ir_eval.compiled_decl program id)) m.decls) in
  Iarray.iteri (fun i entry ->
    let d = Ir.decode entry in
    assert (d.id = Ir.id entry);
    Iarray.iter (fun ds -> assert (Iarray.get ds i == d)) copies) m.decls;
  assert (Ir_eval.compiled_in program "No.such.function" = None)
