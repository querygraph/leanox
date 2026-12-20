(* Print the IR of the named functions, or every name in a companion.
   With --entries, list the extension entries of any module part. *)
open Leanox
let () =
  match Array.to_list Sys.argv with
  | [_;"--layouts";path] ->
      List.iter (fun (_,(l:Ctor_layout.t)) ->
        Printf.printf "%s cidx %d objs %d usize %d ssize %d: %s\n" l.name l.cidx l.size l.usize l.ssize
          (String.concat " " (Array.to_list (Array.map Ctor_layout.show_field l.fields))))
        (Ctor_layout.read path)
  | [_;"--fields";path] ->
      List.iter (fun (ctor,(names,(l:Ctor_layout.t))) ->
        Printf.printf "%s:%s\n" ctor (String.concat "" (List.mapi (fun i n ->
          Printf.sprintf " %s=%s" n (Ctor_layout.show_field l.fields.(i))) names)))
        (Ctor_layout.named path)
  | [_;"--entries";path] ->
      List.iter (fun (name,n) -> Printf.printf "%s %d\n" name n) (Ir.entries path)
  | _::path::names ->
      let (m:Ir.t),_ = Ir.load path in
      Iarray.iter (fun (d:Ir.entry) ->
        let id = Ir.id d in
        if names=[] then print_endline id
        else if List.mem id names then print_string (Ir.show (Ir.decode d))) m.decls
  | _ -> failwith "usage: ir_show FILE.ir|FILE.olean [FUNCTION ...] | ir_show --entries FILE | ir_show --layouts FILE.olean"
