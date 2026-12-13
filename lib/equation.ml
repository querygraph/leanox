open Term
open Type_checker

(* Reduce one recursor on a visible constructor. The inliner stops
   after one step, even on large natural literals. *)
let constructor_step c s us args =
  let recursor = lookup c s in
  match recursor.kind with
  | Recursor r when List.length args > r.prefix + r.indices ->
      let pos = r.prefix + r.indices in
      let t = List.nth args pos in
      let ctor,fields = spine (match t.node with Nat n -> nat_view c n | _ -> t) in
      (match List.find_opt (fun (k:Env.rule) ->
           match ctor.node with Const (s,_) -> s=k.ctor | _ -> false) r.rules with
       | None -> None
       | Some rule ->
           let rhs = apply_levels c recursor us rule.rhs in
           let data = List.drop (List.length fields - rule.fields) fields in
           Some (beta c.a rhs (List.take r.prefix args @ data @ List.drop (pos+1) args)))
  | _ -> None

(* Reduce only beta and constructor equations, keeping the heads of
   library functions such as ite available for subsequent rewrites. *)
let prepare c (d:Env.decl) =
  let body = match d.kind with Definition (_,v) -> v | _ -> fail "expected a definition" in
  let reduced = Hashtbl.create 32 in
  let rec iota t = memo reduced t.id (fun () ->
    tick c;
    if t.loose<>0 then t else
    let f,args = spine t in
    let args = List.map iota args in
    let stuck () = apps c.a f args in
    match f.node with
    | Lam _ when args<>[] -> iota (beta c.a f args)
    | Const (s,us) ->
        (match constructor_step c s us args with
         | None -> stuck ()
         | Some v -> iota v)
    | _ -> stuck ()) in
  fun t f args ->
    match f.node with
      | Const (s,us) when s=d.name && t.loose=0 ->
          let v = beta c.a (apply_levels c d us body) args in
          let result = iota v in
          (match (fst (spine result)).node with
           | Const (n,_) when (match (lookup c n).kind with Recursor _ -> true | _ -> false)
               && same result v -> None
           | _ -> Some result)
      | _ -> None

let head c d t =
  let f,args = spine t in
  prepare c d t f args

let reduce c ~replace (d:Env.decl) ~all goal =
  let expand = prepare c d in
  let found = ref None and cache = Hashtbl.create 32 in
  let rec go t = memo cache t.id (fun () ->
    tick c;
    let f,args = spine t in
    let expanded = expand t f args in
    match expanded with
    | Some v -> if !found=None then found := Some (t,v); v
    | None ->
        let f = match f.node with
          | Pi (a,b) -> mk c (Pi (go a,go b))
          | Lam (a,b) -> mk c (Lam (go a,go b))
          | Let (a,v,b) -> mk c (Let (go a,go v,go b))
          | Proj (s,i,x) -> mk c (Proj (s,i,go x))
          | _ -> f in
        apps c.a f (List.map go args)) in
  let result = go goal in
  match !found with
  | _ when all -> result
  | None -> fail "rw found no applicable equation for %s" d.name
  | Some (t,v) -> replace t v goal
