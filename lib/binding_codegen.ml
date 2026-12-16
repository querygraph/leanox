(* Public OCaml bindings for monomorphic Lean definitions. The signature
   seals the runtime and lets the OCaml compiler check every adapter. *)
open Entry_schema
open Printf

(* Some entries need no closures, arrays or erased parameters. Scope
   unused warnings for those cases to the sealed runtime and code. *)
let header = {|include (struct
[@@@warning "-27-32-37-69"]|}

let rec boundary types close input =
  let convert = boundary types close in
  let apply head args = close (Boundary_types.apply head args) in
  match input with
  | Natural -> "Z.t", "natural"
  | Boolean -> "bool", "boolean"
  | StringArg -> "string", "text"
  | CharArg -> "Uchar.t", "character"
  | Pair (x,y) ->
      let a,f = convert x and b,g = convert y in
      close (sprintf "(%s * %s)" a b, sprintf "(pair %s %s)" f g)
  | OptionArg t -> apply ("option","option") [convert t]
  | ListArg t -> apply ("list","list") [convert t]
  | ArrayArg t -> apply ("array","array") [convert t]
  | Parameter i -> Boundary_types.parameter i
  | Applied (head,args) -> apply (convert head) (List.map convert args)
  | FamilyRef (name,arity) -> Boundary_types.family_ref name arity
  | Named {name;arity;recursive;members} ->
      (* Fields may refer to parameters local to their codec factory. *)
      let field = boundary types Fun.id in
      let describe member = function
        | Variant ctors ->
            let prefix = match members with
              | [_] -> "" | _ -> Boundary_types.leaf member ^ "_" in
            Boundary_types.variant ~prefix
              (List.map (fun (ctor,ts) -> ctor,List.map field ts) ctors)
        | Record (ctor,fields) ->
            Boundary_types.record ctor
              (List.map (fun (label,t) -> label,field t) fields) in
      Boundary_types.register types ~arity ~recursive name members describe
  | NameArg | Enum _ -> failwith "wrap names in a supported OCaml entry type"

let emit ~bounded global entries =
  let types = Boundary_types.create () in
  let names = Hashtbl.create 16 in
  (* Closed applications at public entries can share one immutable
     conversion record across all calls and domains. *)
  let closed = Hashtbl.create 8 and instances = ref [] in
  let close (ty,expr) =
    match Hashtbl.find_opt closed expr with
    | Some id -> ty,id
    | None ->
        let id = sprintf "instance%d" (Hashtbl.length closed) in
        Hashtbl.add closed expr id;
        instances := sprintf "let %s = %s" id expr :: !instances;
        ty,id in
  let binding (name,inputs,result) =
    let id = "lean_" ^ Boundary_types.leaf name in
    if Hashtbl.mem names id then failwith ("duplicate OCaml entry " ^ id);
    Hashtbl.add names id ();
    let convert = if List.mem name bounded then function
      | Natural -> "int","machine_nat"
      | _ -> failwith ("expected Nat arguments and result for " ^ name)
    else boundary types close in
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
  let body = declarations @ codecs @ List.rev_append !instances definitions in
  String.concat "\n" (body @ ["end : sig";interface ^ "end)\n"]), interface
