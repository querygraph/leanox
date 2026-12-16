(* Public OCaml bindings for checked Lean definitions. The signature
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
  let binary op codec x y =
    let a,f = convert x and b,g = convert y in
    close (sprintf "(%s %s %s)" a op b, sprintf "(%s %s %s)" codec f g) in
  match input with
  | Natural -> "Z.t", "natural"
  | Boolean -> "bool", "boolean"
  | StringArg -> "string", "text"
  | CharArg -> "Uchar.t", "character"
  | Pair (x,y) -> binary "*" "pair" x y
  | Arrow (x,y) -> binary "->" "arrow" x y
  | OptionArg t -> apply ("option","option") [convert t]
  | ListArg t -> apply ("list","list") [convert t]
  | ArrayArg t -> apply ("array","array") [convert t]
  | TypeBinder -> failwith "unexpected type binder in a field"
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

(* A closed conversion is shared by all calls. A polymorphic conversion
   must stay in the scope of the fresh type tags for this call. *)
type scope = { names : (string,string) Hashtbl.t; mutable definitions : string list }

let scope () = {names=Hashtbl.create 8;definitions=[]}

let instance scope (ty,expr) =
  match Hashtbl.find_opt scope.names expr with
  | Some id -> ty,id
  | None ->
      let id = sprintf "instance%d" (Hashtbl.length scope.names) in
      Hashtbl.add scope.names expr id;
      scope.definitions <- sprintf "let %s = %s" id expr :: scope.definitions;
      ty,id

let emit ~bounded global entries =
  let types = Boundary_types.create () and shared = scope () in
  let names = Hashtbl.create 16 in
  let binding (name,inputs,result) =
    let id = "lean_" ^ Boundary_types.leaf name in
    if Hashtbl.mem names id then failwith ("duplicate OCaml entry " ^ id);
    Hashtbl.add names id ();
    let count = List.fold_left (fun n -> function TypeBinder -> n+1 | _ -> n) 0 inputs in
    let codecs = if count=0 then shared else scope () in
    let convert = if List.mem name bounded then function
      | Natural -> "int","machine_nat"
      | _ -> failwith ("expected Nat arguments and result for " ^ name)
    else boundary types (instance codecs) in
    (* Only value arguments appear in the interface. Keep erased slots
       in their original positions for the compiled Lean function. *)
    let formal = ref [] in
    let actual = List.mapi (fun i -> function
      | TypeBinder -> "E"
      | input ->
          let arg = sprintf "x%d" i and ty,f = convert input in
          formal := (arg,ty)::!formal;
          sprintf "(%s.into %s)" f arg) inputs in
    let output,decode = convert result in
    let locals = if count=0 then "" else
      let tags = List.init count (fun i ->
        sprintf "let %s = abstract_codec ()" (snd (Boundary_types.parameter i))) in
      String.concat " in\n  " (tags @ List.rev_append codecs.definitions [""]) in
    (* A polymorphic constant needs a function to generalize its type. *)
    let args,parameters = match !formal with
      | [] when count>0 -> ["()"],["unit"]
      | xs -> List.split (List.rev xs) in
    sprintf "let %s %s = %s%s.out %s" id (String.concat " " args) locals decode (global name actual),
    sprintf "val %s : %s" id (String.concat " -> " (parameters @ [output]))
  in
  let definitions,signature = List.split (List.map binding entries) in
  let declarations,codecs = Boundary_types.contents types in
  let interface = String.concat "\n" (declarations @ signature @ [""]) in
  let body = definitions @ ["end : sig";interface ^ "end)\n"] in
  String.concat "\n" (declarations @ codecs @ List.rev_append shared.definitions body), interface
