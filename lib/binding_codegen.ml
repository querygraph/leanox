(* Public OCaml bindings for monomorphic Lean definitions. The signature
   seals the runtime and lets the OCaml compiler check every adapter. *)
open Lower
open Printf

(* Some entries need no closures, arrays or erased parameters. Scope
   unused warnings for those cases to the sealed runtime and code. *)
let header = {|include (struct
[@@@warning "-27-32-37-69"]|}

let rec boundary = function
  | Natural -> "Z.t", "natural"
  | Boolean -> "bool", "boolean"
  | StringArg -> "string", "text"
  | CharArg -> "Uchar.t", "character"
  | Pair (x,y) ->
      let a,f = boundary x and b,g = boundary y in
      sprintf "(%s * %s)" a b, sprintf "(pair %s %s)" f g
  | ListArg t -> collection "list" t
  | ArrayArg t -> collection "array" t
  | NameArg | Enum _ -> failwith "wrap names and enumerations in a supported OCaml entry type"
and collection kind t =
  let ty,f = boundary t in
  sprintf "%s %s" ty kind, sprintf "(%s %s)" kind f

(* Emit only ASCII identifier characters. The prefix also keeps OCaml
   keywords, generated globals and runtime helpers out of the way. *)
let identifier name =
  let leaf = match String.rindex_opt name '.' with
    | None -> name
    | Some i -> String.sub name (i+1) (String.length name-i-1) in
  if leaf = "" || not (String.for_all (function
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false) leaf)
  then failwith ("expected an ASCII identifier for OCaml entry " ^ name);
  "lean_" ^ leaf

let emit global entries =
  let names = Hashtbl.create 16 in
  let binding (name,inputs,result) =
    let id = identifier name in
    if Hashtbl.mem names id then failwith ("duplicate OCaml entry " ^ id);
    Hashtbl.add names id ();
    let types,conversions = List.split (List.map boundary inputs) in
    let output,decode = boundary result in
    let args = List.mapi (fun i _ -> sprintf "x%d" i) inputs in
    let actual = List.map2 (sprintf "(%s.into %s)") conversions args in
    sprintf "let %s %s = %s.out %s" id (String.concat " " args) decode (global name actual),
    sprintf "val %s : %s" id (String.concat " -> " (types @ [output]))
  in
  let definitions,signature = List.split (List.map binding entries) in
  String.concat "\n" (definitions @ ["end : sig"] @ signature @ ["end)\n"])
