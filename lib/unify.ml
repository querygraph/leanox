(* A first-order matcher for rigid applications. Only the telescope
   variables in [vars] may be assigned. Never capture an open bvar. *)
open Term
open Type_checker

exception Mismatch

let find assignments x =
  List.find_map (fun (y,v) -> if x == y then Some v else None) assignments

(* Definitional equality only operates on terms of compatible types.
   A search candidate may be an unrelated partial application. *)
let compatible c x y =
  try defeq c (infer c true x) (infer c true y) && defeq c x y with
  | Failure _ when c.fuel > 0 -> false

let occurs x e =
  let seen = Hashtbl.create 8 in
  let rec go e = x == e || (e.top >= x.top && memo seen e.id (fun () ->
    match e.node with
    | App (f,a) | Lam (f,a) | Pi (f,a) -> go f || go a
    | Let (d,v,b,_) -> go d || go v || go b
    | Proj (_,_,t) -> go t
    | _ -> false))
  in go e

let rec solve c vars assignments pattern actual =
  if actual.loose <> 0 then raise Mismatch;
  if List.exists ((==) pattern) vars then
    match find assignments pattern with
    | None -> (pattern,actual)::assignments
    | Some x -> if compatible c x actual then assignments else raise Mismatch
  else if same pattern actual then assignments
  else if not (List.exists (fun x -> occurs x pattern) vars) then
    if compatible c pattern actual then assignments else raise Mismatch
  else match pattern.node,actual.node with
    | App ({node=Const ("Nat.succ",_);_},x),App ({node=Const ("Nat.succ",_);_},y) ->
        solve c vars assignments x y
    | App ({node=Const ("Nat.succ",_);_},x),_ ->
        (* Offset constraints such as Nat.succ ?n against k + 1.
           Inspect one constructor after kernel reduction. *)
        let v = whnf c actual in
        (match (match v.node with Nat n -> nat_view c n | _ -> v).node with
         | App ({node=Const ("Nat.succ",_);_},y) -> solve c vars assignments x y
         | _ -> raise Mismatch)
    | App (f,x),App (g,y) ->
        let assignments = solve c vars assignments x y in
        solve c vars assignments f g
    | _ -> raise Mismatch

let get assignments x = match find assignments x with
  | Some t -> t | None -> raise Mismatch
