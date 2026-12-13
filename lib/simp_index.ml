(* Lean.Meta.SimpTheorems indexes a theorem by its left side. Keep a
   persistent first level of that index. The matcher always checks the
   actual declaration type, including the universes and every argument. *)
open Term
open Env

let rec equation ty = match ty.node with
  | Pi (_,body) -> equation body
  | _ -> match spine ty with
    | {node=Const ("Eq",_);_},[_;lhs;rhs]
    | {node=Const ("Iff",_);_},[lhs;rhs] -> Some (lhs,rhs)
    | _ -> None

let pattern d =
  match equation d.ty with
  | Some (lhs,_) ->
      (match spine lhs with
       | {node=Const (head,_);_},args -> Some (head,args)
       | _ -> None)
  | None -> None

(* Like Lean's isPerm, compare the structure after opening the outer
   telescope with metavariables. Keep variables bound inside a lambda
   rigid. A permutative rule must decrease the term order when used. *)
let perm lhs rhs =
  let seen = Hashtbl.create 16 in
  let rec go depth x y =
    x==y || Hashtbl.mem seen (depth,x.id,y.id) ||
    (Hashtbl.add seen (depth,x.id,y.id) ();
     match x.node,y.node with
     | Bound i,Bound j -> i=j || (i>=depth && j>=depth)
     | App (f,a),App (g,b) -> go depth f g && go depth a b
     | Pi (a,b),Pi (x,y) | Lam (a,b),Lam (x,y) -> go depth a x && go (depth+1) b y
     | Let (a,b,c),Let (x,y,z) -> go depth a x && go depth b y && go (depth+1) c z
     | Proj (_,i,a),Proj (_,j,b) -> i=j && go depth a b
     | _ -> Node_key.equal x.node y.node) in
  go 0 lhs rhs

let source ~theorem priority d =
  if theorem then
    (* Source export currently writes the theorem itself, whereas Lean
       stores a separate equality lemma for a simp equivalence. *)
    let rec equality ty = match ty.node with
      | Pi (_,body) -> equality body
      | _ -> match (fst (spine ty)).node with Const ("Eq",_) -> true | _ -> false in
    if not (equality d.ty) then failwith ("expected a simp equality: " ^ d.name) else
    match equation d.ty,pattern d with
    | Some (x,y),Some _ ->
        SimpTheorem {origin=d.name;priority;post=true;inv=false;perm=perm x y}
    | _ -> failwith ("expected a simp equality with a constant head: " ^ d.name)
  else match d.kind with
    | Definition _ -> SimpUnfold
    | _ -> failwith ("simp requires an exposed definition: " ^ d.name)

let priority = function SimpUnfold -> -1 | SimpTheorem k -> k.priority

let publish env d kind =
  let head = match kind with
    | SimpUnfold -> (match d.kind with Definition _ -> Some d.name | _ -> None)
    | SimpTheorem _ -> Option.map fst (pattern d) in
  match head with
  | None -> env
  | Some head ->
      let rec insert = function
        (* Lean scans equal-priority candidates in insertion order. *)
        | (n,k)::tail when priority k >= priority kind -> (n,k)::insert tail
        | rest -> (d.name,kind)::rest in
      let update old = Some (insert (Option.value ~default:[] old)) in
      {env with simp=Names.update head update env.simp}
