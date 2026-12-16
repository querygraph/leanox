(* The resolver rejects invalid slots before the interpreter calls C.
   Exercise the allocator boundary directly, including failure partway
   through a frame, where raising an exception can itself collect. *)
open Leanox
open Ir_value

open Ir_eval.Frame

let reject message call =
  match call () with
  | exception Invalid_argument s when s = message -> Gc.minor ()
  | _ -> failwith ("expected " ^ message)

let () =
  assert (Array.length (gather 0 [||] [||]) = 0);
  let caller = [|of_ref (of_int 17)|] in
  let prefix = [:of_ref (of_int 23):] in
  let args = [|Ir.Var 0; Ir.Irrelevant; Ir.Var 0|] in
  reject "IR frame layout" (fun () -> gather 2 caller args);
  reject "IR frame layout" (fun () -> gather_bound 3 caller args prefix);
  List.iter (fun size ->
    let frame = gather_bound size caller args prefix in
    Gc.minor ();
    assert (frame.(0) == Iarray.get prefix 0);
    assert (frame.(1) == caller.(0) && frame.(2) == unit && frame.(3) == caller.(0));
    for i = 4 to size-1 do assert (frame.(i) == unit) done;
    let bad = [|Ir.Var 0; Ir.Var 1; Ir.Var 0|] in
    reject "IR frame source" (fun () -> gather_bound size caller bad prefix);
    reject "IR frame source" (fun () -> gather size caller [|Ir.Var (-1)|])
  ) [4; 19; 255; 256; 257; 1024]
