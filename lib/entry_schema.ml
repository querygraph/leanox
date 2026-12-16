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
  | Pair of input * input | Arrow of input * input
  | Enum of string list
  | TypeBinder
  | Parameter of int
  | Applied of input * input list
  | FamilyRef of string * int
  | Named of {name : string; arity : int; recursive : bool; members : (string * shape) list}
and shape =
  | Variant of (string * input list) list
  | Record of string * (string * input) list

(* Programs can print arbitrary constructors. A typed OCaml function
   needs a conversion for its result too. *)
type _ target = Program : unit target | Library : input target

let describe known (type a) (target : a target) c (d:Env.decl) =
  let env = c.env and name = d.name in
  let library = match target with Library -> true | Program -> false in
  if not library && d.params <> [] then fail "entry %s needs a monomorphic wrapper" name;
  let rec schema family params role ty =
    head family params role (whnf c ty)
  and head family params role ty =
    let input = schema family params role in
    let h,args = spine ty in
    match h.node,args with
    (* Outer binders are already locals. A loose index here would
       make the result depend on the callback argument. *)
    | Pi (domain,body),[] when library && body.loose=0 ->
        Arrow (input domain,input body)
    | Local _,[] ->
        (match List.find_index (Term.same h) params with
         | Some i -> Parameter i
         | None -> fail "unsupported %s of %s: %s" role name (show ty))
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
    | Const (id,_),_ when List.mem id family ->
        if not (List.equal Term.same args params) then
          fail "unsupported %s of %s: nonuniform application %s" role name (show ty);
        FamilyRef (id,List.length params)
    | Const (id,levels),_ when library ->
        let head = match levels,Hashtbl.find_opt known id with
          | [],Some head -> head
          | _ -> named role ty id args in
        if args=[] then head else Applied (head,List.map input args)
    | Const (id,_),_ -> named role ty id args
    | _ -> fail "unsupported %s of %s: %s" role name (show ty)
  and named role ty id args =
    let unsupported () = fail "unsupported %s of %s: %s" role name (show ty) in
    if is_prop c ty then unsupported ();
    let nullary ctor = match (lookup c ctor).kind with
      | Constructor {fields=0;_} -> true | _ -> false in
    match (lookup c id).kind with
    | Inductive {params=arity; indices=0; recursive; all; _}
      when library && List.length args=arity && List.mem id all ->
        let member name =
          let decl = lookup c name in
          match decl.kind with
          | Inductive {params;indices=0;ctors;_} when params=arity && ctors <> [] ->
              if name <> id then begin
                let _,result = Recursor.binders c ~reduce:true decl.ty in
                match (whnf c result).node with
                | Sort u when Level.positive u -> ()
                | _ -> fail "unsupported member %s of %s" name id
              end;
              name,shape all arity role name ctors
          | _ -> fail "unsupported member %s of %s" name id in
        let recursive = recursive || List.length all > 1 in
        let members = List.map member all in
        let schema name = Named {name;arity;recursive;members} in
        (* Names in a mutual family share all universe parameters. *)
        if (lookup c id).params = [] then
          List.iter (fun name -> Hashtbl.replace known name (schema name)) all;
        schema id
    | Inductive {indices=0;ctors;_} when not library && ctors<>[] && List.for_all nullary ctors ->
        Enum ctors
    | _ -> unsupported ()
  and shape family arity role name ctors =
    let fields ctor =
      let xs,_ = Recursor.binders c ~reduce:true (lookup c ctor).ty in
      let params = List.take arity xs in
      List.iter (fun x -> match (whnf c (local_type x)).node with
        | Sort u when Level.positive u -> ()
        | _ -> fail "expected type parameters for %s" name) params;
      List.map (fun x -> schema family params role (local_type x)) (List.drop arity xs) in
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
  (* Type binders have an erased slot in the compiled function, but
     appear only as type variables in the OCaml signature. *)
  let params,args = List.fold_left_map (fun params x ->
    let ty = whnf c (local_type x) in
    match ty.node with
    | Sort u when library && Level.positive u -> params @ [x],TypeBinder
    | _ -> params,head [] params "argument" ty) [] xs in
  let result : a = match target with Program -> () | Library -> schema [] params "result" ty in
  name,args,result

(* Public entries are closed and see the same checked environment.
   Share their type reductions and generic schemas for one request.
   Each entry still starts with its full reduction budget. *)
let entries target ~fuel env = function
  | [] -> []
  | first::rest ->
      let d = lookup_decl env first in
      let c = checker ~fuel env {d with line=max_int;params=[]} in
      let convert = describe (Hashtbl.create 8) target c in
      let head = convert d in
      head :: List.map (fun name ->
        c.fuel <- fuel;
        convert (lookup_decl env name)) rest

let entry target ~fuel env name =
  List.hd (entries target ~fuel env [name])
