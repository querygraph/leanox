(* Standalone programs expose their entries through a JSON driver. *)
open Lower
open Printf

let rec schema = function
  | Natural -> "Natural" | Boolean -> "Boolean" | StringArg -> "StringArg"
  | CharArg -> "CharArg" | NameArg -> "NameArg"
  | Arrow _ | TypeBinder | Parameter _ | Applied _ | FamilyRef _ | OptionArg _ | Named _ ->
      failwith "structured inputs require a module"
  | Enum ns -> sprintf "(Enum [%s])" (String.concat ";" (List.map (sprintf "%S") ns))
  | ArrayArg t -> sprintf "(ArrayArg %s)" (schema t)
  | ListArg t -> sprintf "(ListArg %s)" (schema t)
  | Pair (x,y) -> sprintf "(Pair (%s,%s))" (schema x) (schema y)

let emit global functions entries =
  (* Panic diagnostics are observable. Mark callers along reverse edges
     once, so an unrelated entry cannot disable parallel traversals. *)
  let callers = Hashtbl.create 16 and pending = Queue.create () in
  Iarray.iter (fun f ->
    (match f.body with
     | Primitive (("panic"|"panic_at"|"array_get_bang"),_) -> Queue.add f.decl.name pending
     | _ -> ());
    Dependencies.iter (fun callee -> Hashtbl.add callers callee f.decl.name) f.deps) functions;
  let diagnostics = Hashtbl.create 16 in
  while not (Queue.is_empty pending) do
    let id = Queue.take pending in
    if not (Hashtbl.mem diagnostics id) then begin
      Hashtbl.add diagnostics id ();
      List.iter (fun caller -> Queue.add caller pending) (Hashtbl.find_all callers id)
    end
  done;
  let exports = List.map (fun (name,types,()) ->
    sprintf "%S,([%s],%b,%s)" name (String.concat ";" (List.map schema types))
      (not (Hashtbl.mem diagnostics name)) (global name []))
    entries in
  "let () = main [\n" ^ String.concat ";\n" exports ^ "\n]\n"
