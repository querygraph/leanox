(* Evidence from the exact environment, audit and public schemas used to
   compile a library. No reconstruction from pretty-printed declarations. *)
open Leanox
open Emit

let tag kind args = `List (str kind :: args)
let binder : Env.binder -> Yojson.Basic.t = function
  | Explicit -> num 0 | Implicit -> num 1 | Strict -> num 2 | Instance -> num 3

(* Children precede their parents. Intern by structure so the order is
   independent of the sharing and allocation IDs chosen by elaboration. *)
let statement (d:Env.decl) =
  let rec level : Level.t -> Yojson.Basic.t = function
    | Zero -> num 0
    | Param p -> tag "param" [num (Option.get (List.find_index ((=) p) d.params))]
    | Succ u -> tag "succ" [level u]
    | Max (a,b) -> tag "max" [level a;level b]
    | Imax (a,b) -> tag "imax" [level a;level b] in
  let nodes = Dynarray.create () and ids = Hashtbl.create 32 in
  let visited = Hashtbl.create 32 in
  let rec visit binders (t:Term.t) =
    match Hashtbl.find_opt visited (t.id,binders) with
    | Some i -> i
    | None ->
        let child = visit [] in
        let node = match t.node with
          | Bound i -> tag "var" [num i]
          | Local _ -> failwith "free local in verified statement"
          | Sort u -> tag "sort" [level u]
          | Const (n,us) -> tag "const" [str n;array level us]
          | Nat n -> tag "nat" [str (Z.to_string n)]
          | Str s -> tag "str" [str s]
          | App (f,x) -> tag "app" (List.map child [f;x])
          | Pi (a,b) ->
              let info,rest = Env.next_binder binders in
              let dom = child a in
              tag "pi" [binder info;dom;visit rest b]
          | Lam (a,b) -> tag "lam" (num 0 :: List.map child [a;b])
          | Let (a,b,c,nondep) -> tag "let" (bool nondep :: List.map child [a;b;c])
          | Proj (n,i,x) -> tag "proj" [str n;num i;child x]
          | Bytes s -> tag "bytes" [str (Reader.hex_of_bytes s)] in
        let id = match Hashtbl.find_opt ids node with
          | Some i -> i
          | None ->
              let i = num (Dynarray.length nodes) in
              Dynarray.add_last nodes node; Hashtbl.add ids node i; i in
        Hashtbl.add visited (t.id,binders) id; id in
  let root = visit d.binders d.ty in
  obj ["universes",num (List.length d.params);
       "nodes",`List (Dynarray.to_list nodes); "root",root]

let encode env files (spec:Module_contract.t) (audit:Module_contract.evidence) entries =
  let bounds = List.map (fun (b:Module_contract.bound) -> b.entry,num b.argument) audit.bounds in
  let names = List.map (fun (n,_,_) -> n) entries @ spec.proofs @ spec.bounds @ audit.assumptions in
  let decl n = n,statement (Lower.lookup_decl env n) in
  obj ["files",array str (List.sort_uniq String.compare files);
       "schema",Module_schema.encode (List.map fst bounds) entries;
       "assumptions",array str audit.assumptions;
       "statements",obj (List.map decl (List.sort_uniq String.compare names));
       "boundPositions",obj (List.sort compare bounds)]
  |> Yojson.Basic.to_string
