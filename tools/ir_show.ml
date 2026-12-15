(* Print the IR of the named functions, or every name in a companion.
   With --entries, list the extension entries of any module part. *)
open Leanox
let () =
  match Array.to_list Sys.argv with
  | [_;"--entries";path] ->
      List.iter (fun (name,n) -> Printf.printf "%s %d\n" name n) (Ir.entries path)
  | _::path::names ->
      let (m:Ir.t),_ = Ir.load path in
      Iarray.iter (fun (d:Ir.entry) ->
        if names=[] then print_endline d.id
        else if List.mem d.id names then print_string (Ir.show (d.decode ()))) m.decls
  | _ -> failwith "usage: ir_show FILE.ir [FUNCTION ...] | ir_show --entries FILE"
