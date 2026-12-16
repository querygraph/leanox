(* Lean expression applications at the runtime boundary. The last
   argument substitutes for de Bruijn index zero. *)
open Ir_value
open Ir_expr

let rec app_fn e = if tag e = app then app_fn (field e 0) else e
let rec num_args e = if tag e = app then 1 + num_args (field e 0) else 0

(* The arguments of an application, last first, each visited. *)
let rev_args visit e =
  let rec go e acc = if tag e = app then go (field e 0) (visit (field e 1) :: acc) else List.rev acc in
  Array.of_list (go e [])

(* Head beta reduction of [f] applied to [rev] (last argument first),
   through metadata and optionally through lets. *)
let apply_beta (ctx:context) ~zeta f rev =
  let n = Array.length rev in
  let rec go e i =
    let fallback e =
      let k = n - i in
      let body = instantiate ctx ~rev:false e (Array.sub rev k i) in
      let r = ref body in
      for j = k - 1 downto 0 do r := ctx.call "Lean.mkAppEx" [!r;rev.(j)] done;
      !r in
    match tag e with
    | k when k = lam ->
        if i + 1 < n then go (field e 2) (i + 1)
        else instantiate ctx ~rev:false (field e 2) rev
    | k when k = let_ && zeta && i < n ->
        go (instantiate ctx ~rev:false (field e 3) [|field e 2|]) i
    | k when k = mdata -> go (field e 1) i
    | _ -> fallback e in
  if n = 0 then f else go f 0

(* Lean.Expr.headBeta. Only contract the head application. In
   particular, this never normalizes arbitrary unchecked syntax. *)
let head_beta ctx e =
  if tag e <> app then e else
  let rec target f = match tag f with
    | k when k = mdata -> target (field f 1)
    | k -> k = lam in
  let f = app_fn e in
  if target f then apply_beta ctx ~zeta:false f (rev_args Fun.id e) else e
