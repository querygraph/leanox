(* Public OCaml bindings for monomorphic Lean definitions. The signature
   seals the runtime and lets the OCaml compiler check every adapter. *)
open Entry_schema
open Printf

(* Some entries need no closures, arrays or erased parameters. Scope
   unused warnings for those cases to the sealed runtime and code. *)
let header = {|include (struct
[@@@warning "-27-32-37-69"]|}

let rec boundary types = function
  | Natural -> "Z.t", "natural"
  | Boolean -> "bool", "boolean"
  | StringArg -> "string", "text"
  | CharArg -> "Uchar.t", "character"
  | Pair (x,y) ->
      let a,f = boundary types x and b,g = boundary types y in
      sprintf "(%s * %s)" a b, sprintf "(pair %s %s)" f g
  | OptionArg t -> collection types "option" t
  | ListArg t -> collection types "list" t
  | ArrayArg t -> collection types "array" t
  | FamilyRef name -> Boundary_types.identifiers name
  | Named {name;recursive;members} ->
      let describe member = function
        | Variant ctors ->
            let prefix = match members with
              | [_] -> "" | _ -> Boundary_types.leaf member ^ "_" in
            Boundary_types.variant ~prefix
              (List.map (fun (ctor,ts) -> ctor,List.map (boundary types) ts) ctors)
        | Record (ctor,fields) ->
            Boundary_types.record ctor
              (List.map (fun (label,t) -> label,boundary types t) fields) in
      Boundary_types.register types ~recursive name members describe
  | NameArg | Enum _ -> failwith "wrap names in a supported OCaml entry type"
and collection types kind t =
  let ty,f = boundary types t in
  sprintf "%s %s" ty kind, sprintf "(%s %s)" kind f

let emit ~bounded global entries =
  let types = Boundary_types.create () in
  let names = Hashtbl.create 16 in
  let binding (name,inputs,result) =
    let id = "lean_" ^ Boundary_types.leaf name in
    if Hashtbl.mem names id then failwith ("duplicate OCaml entry " ^ id);
    Hashtbl.add names id ();
    let convert = if List.mem name bounded then function
      | Natural -> "int","machine_nat"
      | _ -> failwith ("expected Nat arguments and result for " ^ name)
    else boundary types in
    let parameters,conversions = List.split (List.map convert inputs) in
    let output,decode = convert result in
    let args = List.mapi (fun i _ -> sprintf "x%d" i) inputs in
    let actual = List.map2 (sprintf "(%s.into %s)") conversions args in
    sprintf "let %s %s = %s.out %s" id (String.concat " " args) decode (global name actual),
    sprintf "val %s : %s" id (String.concat " -> " (parameters @ [output]))
  in
  let definitions,signature = List.split (List.map binding entries) in
  let declarations,codecs = Boundary_types.contents types in
  let interface = String.concat "\n" (declarations @ signature) ^ "\n" in
  String.concat "\n" (declarations @ codecs @ definitions @ ["end : sig";interface ^ "end)\n"]), interface
