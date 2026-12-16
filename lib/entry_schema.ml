(* The public types at the boundary of a checked Lean program. *)
open Env
open Term
open Type_checker

let lookup_decl env name =
  match Names.find_opt name env.names with
  | Some d -> d
  | None -> fail "unknown compiled declaration %s" name

type input =
  | Natural | Boolean | StringArg | CharArg | NameArg
  | ListArg of input | ArrayArg of input | OptionArg of input
  | Pair of input * input
  | Enum of string list
  | FamilyRef of string
  | Named of {name : string; recursive : bool; members : (string * shape) list}
and shape =
  | Variant of (string * input list) list
  | Record of string * (string * input) list

(* Programs can print arbitrary constructors. A typed OCaml function
   also needs a first-order result type. *)
type _ target = Program : unit target | Library : input target

let describe known (type a) (target : a target) ~fuel env name =
  let d = lookup_decl env name in
  if d.params <> [] then fail "entry %s needs a monomorphic wrapper" name;
  let c = checker ~fuel env {d with line=max_int} in
  let library = match target with Library -> true | Program -> false in
  let rec schema family role ty =
    let input = schema family role in
    let h,args = spine (whnf c ty) in
    match h.node,args with
    | Const ("Nat",[]),[] -> Natural
    | Const ("Bool",[]),[] -> Boolean
    | Const ("String",[]),[] -> StringArg
    | Const ("Char",[]),[] -> CharArg
    | Const ("Lean.Name",[]),[] -> NameArg
    | Const ("Option",_),[x] when library -> OptionArg (input x)
    | Const ("List",_),[x] -> ListArg (input x)
    | Const ("Array",_),[x] -> ArrayArg (input x)
    | Const ("Prod",_),[x;y] -> Pair (input x,input y)
    (* Each member refers to its siblings by name. Expanding their
       fields here would unfold a recursive family indefinitely. *)
    | Const (id,_),[] when List.mem id family -> FamilyRef id
    | Const (id,[]),[] when library ->
        (match Hashtbl.find_opt known id with
         | Some input -> input
         | None ->
             let input = named role ty id [] in
             Hashtbl.add known id input;
             input)
    | Const (id,_),_ -> named role ty id args
    | _ -> fail "unsupported %s of %s: %s" role name (show ty)
  and named role ty id args =
    let unsupported () = fail "unsupported %s of %s: %s" role name (show ty) in
    if is_prop c ty then unsupported ();
    let nullary ctor = match (lookup c ctor).kind with
      | Constructor {fields=0;_} -> true | _ -> false in
    match (lookup c id).kind with
    | Inductive {params=0; indices=0; recursive; all; _}
      when library && args=[] && List.mem id all ->
        let member name =
          let decl = lookup c name in
          match decl.kind with
          | Inductive {params=0;indices=0;ctors;_} when ctors <> [] ->
              if name <> id && (decl.params <> [] || is_prop c (const c name)) then
                fail "unsupported member %s of %s" name id;
              name,shape all role name ctors
          | _ -> fail "unsupported member %s of %s" name id in
        let recursive = recursive || List.length all > 1 in
        let members = List.map member all in
        let schema name = Named {name;recursive;members} in
        (* Names in a mutual family share all universe parameters. *)
        if (lookup c id).params = [] then
          List.iter (fun name ->
            if name <> id then Hashtbl.replace known name (schema name)) all;
        schema id
    | Inductive {indices=0;ctors;_} when not library && ctors<>[] && List.for_all nullary ctors ->
        Enum ctors
    | _ -> unsupported ()
  and shape family role name ctors =
    let fields ctor =
      let xs,_ = Recursor.binders c ~reduce:true (lookup c ctor).ty in
      List.map (fun x -> schema family role (local_type x)) xs in
    match record_info env name,ctors with
    | Some {fields=labels;parents=[]},[ctor] when labels<>[] ->
        let types = fields ctor in
        if List.length types <> List.length labels then fail "inconsistent fields for %s" name;
        Record (ctor,List.combine labels types)
    | None,_ -> Variant (List.map (fun ctor -> ctor,fields ctor) ctors)
    | _ -> fail "unsupported structure %s" name
  in
  let xs,ty = Recursor.binders c ~reduce:true d.ty in
  if is_prop c ty || (match ty.node with Sort _ -> true | _ -> false)
  then fail "%s returns a proof or type" name;
  let args = List.map (fun x -> schema [] "argument" (local_type x)) xs in
  let result : a = match target with Program -> () | Library -> schema [] "result" ty in
  name,args,result

(* A closed type with no universe or term arguments has one schema in
   this environment. Keep the table local to this generation request. *)
let entries target ~fuel env names =
  List.map (describe (Hashtbl.create 8) target ~fuel env) names

let entry target ~fuel env name =
  describe (Hashtbl.create 8) target ~fuel env name
