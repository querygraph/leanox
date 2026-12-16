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
  | SelfArg of string
  | VariantArg of {name : string; recursive : bool; ctors : (string * input list) list}
  | RecordArg of string * string * (string * input) list

(* Programs can print arbitrary constructors. A typed OCaml function
   also needs a first-order result type. *)
type _ target = Program : unit target | Library : input target

let entry (type a) (target : a target) ~fuel env name =
  let d = lookup_decl env name in
  if d.params <> [] then fail "entry %s needs a monomorphic wrapper" name;
  let c = checker ~fuel env {d with line=max_int} in
  let library = match target with Library -> true | Program -> false in
  let rec schema ?owner role ty =
    let input = schema ?owner role in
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
    (* A self reference names the codec being defined. Descending into
       the constructor fields again would unfold an infinite schema. *)
    | Const (id,_),[] when owner = Some id -> SelfArg id
    | Const (id,_),_ when not (is_prop c ty) ->
        let nullary ctor = match (lookup c ctor).kind with
          | Constructor {fields=0;_} -> true | _ -> false in
        (match (lookup c id).kind with
         | Inductive {params=0; indices=0; ctors; recursive; all=[_]; _}
           when library && args=[] && ctors<>[] ->
             let fields ctor =
               let xs,_ = Recursor.binders c ~reduce:true (lookup c ctor).ty in
               List.map (fun x -> schema ~owner:id role (local_type x)) xs in
             (match record_info env id,ctors with
              | Some {fields=labels;parents=[]},[ctor] when labels<>[] && not recursive ->
                  let types = fields ctor in
                  if List.length types <> List.length labels then
                    fail "inconsistent fields for %s" id;
                  RecordArg (id,ctor,List.combine labels types)
              | None,_ -> VariantArg {name=id;recursive;ctors=List.map (fun ctor -> ctor,fields ctor) ctors}
              | _ -> fail "unsupported structure %s" id)
         | Inductive {indices=0;ctors;_} when not library && ctors<>[] && List.for_all nullary ctors ->
             Enum ctors
         | _ -> fail "unsupported %s of %s: %s" role name (show ty))
    | _ -> fail "unsupported %s of %s: %s" role name (show ty)
  in
  let xs,ty = Recursor.binders c ~reduce:true d.ty in
  if is_prop c ty || (match ty.node with Sort _ -> true | _ -> false)
  then fail "%s returns a proof or type" name;
  let args = List.map (fun x -> schema "argument" (local_type x)) xs in
  let result : a = match target with Program -> () | Library -> schema "result" ty in
  name,args,result
