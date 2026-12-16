(* The generated runner makes direct calls between selected bodies.
   Check the entire selection before installing any of them. For calls
   back into the interpreter only the calling convention is baked in,
   including erased arguments, closure arity and extern resolution. *)
type scope = Body | Interface

(* Compare exact bytes, independent of sharing. Both sides use the
   same OxCaml build. No serialized data is ever read as an ML value. *)
let encode (program:Ir_eval.program) scope name =
  match Ir_eval.compiled_decl program name with
  | None -> None
  | Some d ->
      let target = Option.bind d.symbol (Hashtbl.find_opt program.exported) in
      let code = match scope with Body -> d.code | Interface -> None in
      Some (Marshal.to_string
        (d.params,d.result,d.symbol,target,Option.is_some d.code,code) [Marshal.No_sharing])

let capture program bodies =
  let required = Hashtbl.create 256 in
  List.iter (fun d ->
    List.iter (fun name -> Hashtbl.replace required name Interface) (Ir.callees d)) bodies;
  List.iter (fun (d:Ir.decl) -> Hashtbl.replace required d.id Body) bodies;
  Hashtbl.to_seq required |> List.of_seq |> List.sort compare
  |> List.map (fun (name,scope) -> name,scope,encode program scope name)

let check program requirements =
  Array.iter (fun (name,scope,expected) ->
    if encode program scope name <> expected then
      failwith ("compiled IR mismatch for " ^ name)) requirements
