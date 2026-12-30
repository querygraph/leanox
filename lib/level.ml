(* Lean src/kernel/level.cpp, slean-kernel/src/level.rs.
   A normalized maximum is a sorted list of bases with successor offsets. *)
type t = Zero | Param of string | Succ of t | Max of t * t | Imax of t * t

(* The same expression, not only the same level (see [equal]). *)
let rec same a b = a == b || match a,b with
  | Zero,Zero -> true
  | Param p,Param q -> String.equal p q
  | Succ a,Succ b -> same a b
  | Max (a,x),Max (b,y) | Imax (a,x),Imax (b,y) -> same a b && same x y
  | _ -> false

let rec positive = function
  | Succ _ -> true
  | Max (a,b) -> positive a || positive b
  | Imax (_,b) -> positive b
  | _ -> false

let rec base n = function Succ a -> base (n+1) a | b -> b,n

(* Exactly the simplifications of Lean's mk_max and mk_imax: a recursor
   must be the term Lean generates, its universe levels included. *)
let maximum a b =
  if a = Zero || a = b then b else if b = Zero then a else
  match a,b with
  | _,Max (x,y) when x = a || y = a -> b
  | Max (x,y),_ when x = b || y = b -> a
  | _ ->
      let x,i = base 0 a and y,j = base 0 b in
      if x = y then (if i > j then a else b) else Max (a,b)

let imax a b =
  if b = Zero || a = Zero || a = Succ Zero || a = b then b
  else if positive b then maximum a b else Imax (a,b)

let rec subst env = function
  | Zero -> Zero
  | Param p -> List.assoc p env
  | Succ a -> Succ (subst env a)
  | Max (a,b) -> maximum (subst env a) (subst env b)
  | Imax (a,b) -> imax (subst env a) (subst env b)

let rec validate params = function
  | Param p when not (List.mem p params) ->
      failwith ("invalid reference to undefined universe level parameter '" ^ p ^ "'")
  | Zero | Param _ -> ()
  | Succ a -> validate params a
  | Max (a,b) | Imax (a,b) -> validate params a; validate params b

module Bases = Map.Make(struct type nonrec t = t let compare = compare end)

let rec normalize u =
  let rec collect k acc = function
    | Succ a -> collect (k+1) acc a
    | Max (a,b) -> collect k (collect k acc a) b
    | Imax (a,b) ->
        (match imax (normalize a) (normalize b) with
         | Imax _ as base -> insert k acc base
         | v -> collect k acc v)
    | base -> insert k acc base
  and insert k acc base =
    Bases.update base (function None -> Some k | Some j -> Some (max k j)) acc
  in
  let rec offset n a = if n = 0 then a else offset (n-1) (Succ a) in
  let m = collect 0 Bases.empty u in
  let m = match Bases.find_opt Zero m with
    | Some k when Bases.exists (fun b n -> b <> Zero && n >= k) m ->
        Bases.remove Zero m
    | _ -> m
  in
  Bases.fold (fun b n acc -> maximum acc (offset n b)) m Zero

(* Normalization distributes a successor across maxima. Recover the
   parameter of Type even when the sort is max (u+1) (v+1). *)
let predecessor level =
  let rec go = function
    | Succ u -> Some u
    | Max (u,v) -> (match go u,go v with
        | Some a,Some b -> Some (maximum a b)
        | _ -> None)
    | _ -> None in
  go (normalize level)

let equal u v = u = v || normalize u = normalize v
let rec show = function
  | Zero -> "0" | Param s -> s
  | Succ l -> "(" ^ show l ^ "+1)"
  | Max (a,b) -> "max " ^ show a ^ " " ^ show b
  | Imax (a,b) -> "imax " ^ show a ^ " " ^ show b

(* Lean src/kernel/level.cpp: is_geq, used for the universe bound on fields. *)
let rec zero = function
  | Zero -> true
  | Succ _ | Param _ -> false
  | Max (a,b) -> zero a && zero b
  | Imax (_,b) -> zero b

let rec geq a b =
  let a = normalize a and b = normalize b in
  let rec offset k = function Succ u -> offset (k+1) u | u -> u,k in
  a = b || b = Zero ||
  match a,b with
  | _,Max (u,v) -> geq a u && geq a v
  | Max (u,v),_ when geq u b || geq v b -> true
  | _,Imax (u,v) -> geq a u && geq a v
  | Imax (_,v),_ -> geq v b
  | _ ->
      let u,i = offset 0 a and v,j = offset 0 b in
      if u = v || v = Zero then i >= j else i = j && i > 0 && geq u v
