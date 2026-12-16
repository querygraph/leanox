(* Lean.Meta.mkSimpleEqThm opens the value's lambdas, not all the
   arrows of the type. A definition may return a function unchanged. *)
open Term
open Type_checker

let generate ~fuel ~line a env name (d:Env.decl) =
  let body = match d.kind with Definition (_,v) -> v | _ -> assert false in
  let header = {d with name;line;body_binders=[];synth_order=[]} in
  let c = {(checker ~fuel env header) with a} in
  let rec open_body xs t = match t.node with
    | Lam (dom,b) ->
        let x = fresh a (Recursor.domain dom) in
        open_body (x::xs) (inst a b x)
    | _ -> List.rev xs,t in
  let xs,rhs = open_body [] body in
  let us = List.map (fun u -> Level.Param u) d.params in
  let lhs = Recursor.app c d.name us xs in
  let ty = infer c true lhs in
  let u = sort c (infer c true ty) in
  (* Substitution of inferred type families can leave beta redexes
     below lambda binders in the right-hand side. *)
  let rhs = Equation.reduce_type c rhs in
  let eq = Recursor.app c "Eq" [u] [ty;lhs;rhs] in
  let refl = Recursor.app c "Eq.refl" [u] [ty;lhs] in
  let n = List.length xs in
  {header with ty=close a ~lambda:false xs eq;
    kind=Theorem (close a ~lambda:true xs refl);
    binders=List.take n d.binders;labels=List.take n d.labels;domains=List.take n d.domains}

(* Workers request equations by name. Resolve visibility after cache
   lookup, since a module can change which definitions it exposes. *)
let realize ~fuel ~line ~scope a (env:Env.t) (iface:Env.t) ids =
  List.filter_map (fun id ->
    let d = Env.Names.find id env.names in
    let name = id ^ ".eq_1" in
    let name = match Env.Names.find_opt id iface.names with
      | Some {kind=Definition _;_} -> name
      | _ when String.starts_with ~prefix:"_private." name -> name
      | _ -> Scope.private_name scope name in
    if Env.Names.mem name env.names then None else
    Some (generate ~fuel ~line a env name d)) ids

(* Lean keeps equation proofs in the public region. A private equation
   can mention a private definition even in its statement. Only these
   generated private names are checked exclusively in the full view. *)
let export ~verify generated ds =
  if generated=[] then (ignore (verify ds); ds) else
  let equation (d:Env.decl) =
    List.find_opt (fun (g:Env.decl) -> g.name=d.name) generated in
  let visible (d:Env.decl) =
    not (String.starts_with ~prefix:"_private." d.name) || equation d=None in
  ignore (verify (List.filter visible ds));
  List.map (fun d -> Option.value ~default:d (equation d)) ds

(* Parallel commands can ask for the same equation in one wave.
   Only the first result in publication order owns the declaration. *)
let unpublished (env:Env.t) generated (d:Env.decl) =
  not (Env.Names.mem d.name env.names && List.exists (fun (g:Env.decl) -> g.name=d.name) generated)
