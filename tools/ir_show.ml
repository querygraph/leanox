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
        let id = Ir.id d in
        if names=[] then print_endline id
        else if List.mem id names then print_string (Ir.show (Ir.decode d))) m.decls
  | _ -> failwith "usage: ir_show FILE.ir|FILE.olean [FUNCTION ...] | ir_show --entries FILE"
