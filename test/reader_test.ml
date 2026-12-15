(* Force dependencies across blocks and a short final batch. Each
   application refers to its immediate predecessor and the first sort. *)
open Leanox_core

let chain n =
  let b = Buffer.create (40*n) in
  Buffer.add_string b "{\"ie\":0,\"sort\":0}\n";
  for i = 1 to n do
    Printf.bprintf b "{\"app\":{\"arg\":0,\"fn\":%d},\"ie\":%d}\n" (i-1) i
  done;
  Buffer.contents b

let check jobs n text =
  let env = Reader.of_string ~jobs text in
  let d = Iarray.get env.decls 0 in
  let rec walk i t =
    match t.Term.node with
    | App (f,{node=Sort Level.Zero;_}) when i > 0 -> walk (i-1) f
    | Sort Level.Zero when i = 0 -> ()
    | _ -> failwith "incorrect export dependency"
  in
  if d.name <> "A" || d.line <> n+3 then failwith "incorrect export order";
  walk n d.ty

let () =
  let n = 65537 in
  let prefix = chain n in
  let text = prefix ^ {|{"in":9,"str":{"pre":0,"str":"A"}}
|} ^ Printf.sprintf {|{"axiom":{"name":9,"type":%d,"levelParams":[]}}|} n in
  (* A later syntax error must not hide a bad reference in an earlier
     batch. A failed consumer must still wait for its workers. *)
  let bad = {|{"app":{"arg":0,"fn":0},"ie":1}
|} ^ chain 20000 ^ "bad json" in
  List.iter (fun jobs ->
    (match Reader.of_string ~jobs bad with
     | exception Failure msg when msg = "line 1: undefined expression id 0" -> ()
     | _ -> failwith "incorrect first export error");
    check jobs n text) [1;8]
