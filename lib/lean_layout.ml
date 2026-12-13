(* Lean.Compiler.LCNF.{Irrelevant,MonoTypes,ToImpureType}. Compute the
   representations supported by this backend from checked declarations.
   Limit constructor fields to object slots. Numeric scalars and erased
   proof fields require different offsets and are not interchangeable. *)
open Env
open Term
exception Unsupported

type ctor = { name : string; index : int; size : int }
type layout = {
  ctor : ctor; mono : Term.t; slots : string list;
  binders : Env.binder list; labels : string list
}
type family = { params : int; trivial : bool; ctors : layout list; impure : string }
let simple name index size = {name;index;size}

let compute env local id =
  let lookup s = Names.find s env.names in
  (* Both ordinary types and type constructors are erased parameters.
     Restrict higher kinds to arrows between non-propositional sorts. *)
  let rec type_parameter t = match (Recursor.domain t).node with
    | Sort u -> u<>Level.Zero
    | Pi ({node=Sort u;_},b) when u<>Level.Zero -> type_parameter b
    | _ -> false in
  let nat_parameter t = match (Recursor.domain t).node with
    | Const ("Nat",[]) -> true | _ -> false in
  (* Inhabited is a trivial structure. Its dictionary has the
     representation of its argument, even as a family parameter. *)
  let inhabited t = match (Recursor.domain t).node with
    | App ({node=Const ("Inhabited",_);_},arg) -> Some arg
    | _ -> None in
  (* A local one-field class applied to type variables is represented
     by its field. All those variables map to lcAny, so the constructor
     field type needs no substitution before mono. Keep concrete type
     arguments and dependent class parameters outside this case. *)
  let dictionary t =
    match spine (Recursor.domain t) with
    | {node=Const (name,_);_},args when Names.mem name local && Names.mem name env.classes &&
        List.for_all (fun x -> match x.node with Bound _ -> true | _ -> false) args ->
        (match (lookup name).kind with
         | Inductive {ctors=[ctor];params;indices=0;recursive=false;nested=0;_}
             when args<>[] && List.length args=params ->
             let rec field n ty = match ty.node with
               | Pi (d,b) when n>0 && type_parameter d -> field (n-1) b
               | Pi (d,{node=App _;_}) when n=0 -> Some d
               | _ -> None in
             let rec data ty = match ty.node with
               | Pi (_,b) -> data b
               | Sort u -> u<>Level.Zero
               | _ -> false in
             if data (lookup name).ty then field params (lookup ctor).ty else None
         | _ -> None)
    | _ -> None in
  let spec name =
    (* The runtime Array is a primitive object. The single field in its
       logical constructor never licenses an unwrapped list layout. *)
    if name="Array" || name="Lean.Name" then raise Unsupported;
    match (lookup name).kind with
    | Inductive k when Names.mem name local && k.nested=0 &&
        k.ctors<>[] && List.length k.ctors <= 244 ->
        let rec parameters n ty = match ty.node with
          | Sort u when n=0 && u <> Level.Zero -> ()
          | Pi (d,b) when n>0 && (type_parameter d || nat_parameter d || Option.is_some (inhabited d) ||
                                    Option.is_some (dictionary d)) -> parameters (n-1) b
          | Pi ({node=Const ("Nat",[]);_},b) when n=0 -> parameters 0 b
          | _ -> raise Unsupported in
        parameters k.params (lookup name).ty;
        let fields ctor = match (lookup ctor).kind with
          | Constructor c -> c.fields | _ -> raise Unsupported in
        let trivial = not k.recursive && List.length k.ctors=1 && fields (List.hd k.ctors)=1 in
        let impure = if List.for_all (fun c -> fields c=0) k.ctors then "UInt8"
          else if List.exists (fun c -> fields c=0) k.ctors then "tobj" else "obj" in
        k.params,trivial,k.ctors,impure
    | _ -> raise Unsupported in
  let family name =
    let params,trivial,ctors,impure = spec name in
    let constructor index cname =
      let a = arena ~shared:false in
      let mk node = make a node in
      let const s = mk (Const (s,[])) in
      let any = const "lcAny" in
      let rec mono depth t = match t.node with
        | Bound i when i >= depth && i < depth + params -> any
        | Pi (dom,b) ->
            let arg = if type_parameter dom then const "lcErased" else mono depth dom in
            mk (Pi (arg,mono (depth+1) b))
        | App _ when (match (fst (spine t)).node with
            | Bound i -> i >= depth && i < depth + params
            | _ -> false) -> any
        | Const _ | App _ ->
            let f,args = spine t in
            let key = match f.node with Const (s,_) -> s | _ -> raise Unsupported in
            let parameters = match key with
             | "Nat" | "Lean.Name" | "String" | "List" | "Array" | "Prod" | "Bool" | "Option" | "Except" -> List.length args
             | _ ->
                 let n,single,_,_ = spec key in
                 if single then raise Unsupported else n in
            (* Indices in value positions are irrelevant to the mono type.
               A constructor's explicit Nat fields still occupy slots. *)
            let rec specialize n ty args = match args,ty.node with
              | [],_ -> []
              | _ when n=0 -> List.map (fun _ -> any) args
              | x::xs,Pi (dom,b) ->
                  (if type_parameter dom then mono depth x else any) :: specialize (n-1) b xs
              | _ -> raise Unsupported in
            apps a (const key) (specialize parameters (lookup key).ty args)
        | _ -> raise Unsupported in
      let rec any_result t = match t.node with
        | Pi (_,b) -> any_result b | Const ("lcAny",_) -> true | _ -> false in
      let slot t = match (fst (spine t)).node with
        | Const (("lcAny"|"Nat"|"Lean.Name"|"List"|"Option"),_) -> "tobj"
        | Const (("String"|"Array"|"Prod"|"Except"),_) -> "obj"
        | Pi _ -> if any_result t then "tobj" else "obj"
        | Const (s,_) ->
            let _,_,_,repr = spec s in
            if repr="UInt8" then raise Unsupported else repr
        | _ -> raise Unsupported in
      (* Nat parameters are actual arguments to the constructor, but
         erased to lcAny in type applications. They occupy no fields. *)
      let rec parameters n ty = match ty.node with
        | Pi (d,b) when n>0 ->
            let t = if type_parameter d then const "lcErased"
              else if nat_parameter d then const "Nat"
              else match inhabited d, dictionary d with
                | Some arg,_ -> mono 0 arg
                | _,Some field when field.loose<=params ->
                    let t = mono 0 field in
                    ignore (slot t); t
                | _ -> raise Unsupported in
            let rest,ty = parameters (n-1) b in t::rest,ty
        | _ when n=0 -> [],ty
        | _ -> raise Unsupported in
      let prefix,ty = parameters params (lookup cname).ty in
      let rec fields depth ty acc = match ty.node with
        | Pi (d,b) -> fields (depth+1) b (mono depth d :: acc)
        | _ -> List.rev acc,ty in
      let args,result = fields 0 ty [] in
      let size = List.length args in
      if size > 255 then raise Unsupported;
      let target = if trivial then List.hd args else mono size result in
      let domains = prefix @ args in
      let mono = List.fold_right (fun d b -> mk (Pi (d,b))) domains target in
      let d = lookup cname in
      {ctor=simple cname index size;mono;slots=List.map slot args;
       labels=d.labels;binders=d.binders} in
    {params;trivial;ctors=List.mapi constructor ctors;impure} in
  try Some (family id) with Unsupported | Not_found -> None

let collect ~jobs env local =
  let ids = Iarray.of_list (List.map fst (Names.bindings local)) in
  let items = Parallel.init ~jobs ~grain:4 (Iarray.length ids) (fun i ->
    let name = Iarray.get ids i in
    name,compute env local name) in
  Iarray.fold_left (fun map (name,item) -> match item with
    | None -> map | Some info -> Names.add name info map) Names.empty items
