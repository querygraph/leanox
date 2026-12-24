(* A complete comparison of universe levels, as Lean's kernel has it
   from 4.38 (src/Lean/Level.lean, Level.Canonical, by Mario Carneiro),
   after Yoan Géran, "A Canonical Form for Universe Levels in
   Impredicative Type Theory".

   A level is the maximum of sublevels, each guarded by a set of
   parameters: it counts when they are all positive and is zero
   otherwise. Under one guard there are a constant and some parameters
   with offsets. Without the sublevels that others dominate, the form is
   unique. *)
module Vars = Map.Make (String)
module Guard = Set.Make (String)
module Guards = Map.Make (Guard)

type node = { const : int; vars : int Vars.t }
type t = node Guards.t

let nothing = { const = 0; vars = Vars.empty }
let is_nothing n = n.const = 0 && Vars.is_empty n.vars
let at guard form = Option.value (Guards.find_opt guard form) ~default:nothing

(* Under a guard that is not empty the sublevel [v] itself is at least
   1, so that constant says nothing new. *)
let add_const k guard form =
  if k = 0 || (k = 1 && not (Guard.is_empty guard)) then form else
  let n = at guard form in
  Guards.add guard { n with const = max k n.const } form

let add_var v k guard form =
  let n = at guard form in
  let offset = function None -> Some k | Some j -> Some (max j k) in
  Guards.add guard { n with vars = Vars.update v offset n.vars } form

(* The sublevels of [u + k] under a guard. *)
let rec collect u guard k form =
  let param v form =
    if Guard.mem v guard then if k = 0 then form else add_var v k guard form
    else add_const k guard form |> add_var v k (Guard.add v guard) in
  match (u : Level.t) with
  | Zero | Imax (_,Zero) -> add_const k guard form
  | Succ u -> collect u guard (k+1) form
  | Max (u,v) -> collect u guard k form |> collect v guard k
  | Imax (u,Succ v) -> collect u guard k form |> collect v guard (k+1)
  | Imax (u,Max (v,w)) -> collect (Imax (u,v)) guard k form |> collect (Imax (u,w)) guard k
  | Imax (u,Imax (v,w)) -> collect (Imax (u,w)) guard k form |> collect (Imax (v,w)) guard k
  | Imax (u,Param v) -> param v form |> collect u (Guard.add v guard) k
  | Param v -> param v form

(* What is left of [n] beside [other], whose guard is part of [n]'s.
   Under the [same] guard its variables may still stand for the
   constant, but not for themselves. *)
let without ~same n other =
  let highest = Vars.fold (fun _ k m -> max k m) other.vars (-1) in
  let covered = (not same && n.const <= other.const) || n.const <= highest + 1 in
  { const = if covered then 0 else n.const;
    vars = if same then n.vars else
      Vars.filter (fun v k -> match Vars.find_opt v other.vars with
        | Some j -> k > j | None -> true) n.vars }

let normalize u =
  let minimize form guard n =
    Guards.fold (fun g other n ->
      if Guard.subset g guard then without ~same:(Guard.equal g guard) n other else n) form n in
  let form = collect u Guard.empty 0 Guards.empty in
  Guards.fold (fun guard n form ->
    let n = minimize form guard n in
    if is_nothing n then Guards.remove guard form else Guards.add guard n form) form form

let equal_forms = Guards.equal (fun a b -> a.const = b.const && Vars.equal Int.equal a.vars b.vars)

(* Every sublevel of [a] is dominated by one of [b]. *)
let below a b =
  Guards.for_all (fun guard n ->
    is_nothing (Guards.fold (fun g other n ->
      if Guard.subset g guard then without ~same:false n other else n) b n)) a

(* The first tests are those of earlier kernels, and nearly always decide. *)
let equal u v = Level.equal u v || equal_forms (normalize u) (normalize v)
let geq u v = Level.geq u v || below (normalize v) (normalize u)
