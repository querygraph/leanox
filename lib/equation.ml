open Term
open Type_checker

(* Instantiating a higher-order argument in an inferred result type can
   leave beta redexes under lambdas. The ordinary kernel instantiation
   path uses closed arguments. Here an argument can mention the outer
   binders, so shift its free indices under each intervening binder. *)
let instantiate_open a body arg =
  if arg.loose=0 then inst a body arg else
  let shifted = Hashtbl.create 4 in
  let shift depth =
    if depth=0 then arg else memo shifted depth (fun () ->
      rewrite a arg ~skip:(fun n t -> t.loose<=n)
        ~leaf:(fun n t -> match t.node with
          | Bound i when i>=n -> make a (Bound (i+depth))
          | _ -> t)) in
  rewrite a body ~skip:(fun n t -> t.loose<=n)
    ~leaf:(fun n t -> match t.node with
      | Bound i when i=n -> shift n
      | Bound i when i>n -> make a (Bound (i-1))
      | _ -> t)

let reduce_type c ty =
  let cache = Hashtbl.create 32 in
  let rec go t = memo cache t.id (fun () ->
    tick c;
    let pair ctor x y =
      let u = go x and v = go y in
      if x==u && y==v then t else mk c (ctor u v) in
    match t.node with
    | App (f,arg) ->
        let f' = go f and arg' = go arg in
        (match f'.node with
         | Lam (_,body) -> go (instantiate_open c.a body arg')
         | _ -> if f==f' && arg==arg' then t else mk c (App (f',arg')))
    | Lam (a,b) -> pair (fun x y -> Lam (x,y)) a b
    | Pi (a,b) -> pair (fun x y -> Pi (x,y)) a b
    | Let (dom,v,b,nondep) ->
        let dom' = go dom and v' = go v and b' = go b in
        if dom==dom' && v==v' && b==b' then t else mk c (Let (dom',v',b',nondep))
    | Proj (owner,i,v) ->
        let w = go v in if w==v then t else mk c (Proj (owner,i,w))
    | _ -> t) in
  go ty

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

(* Reduce only beta, zeta and constructor equations, keeping the heads of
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
    | Let (_,v,b,_) -> iota (apps c.a (inst c.a b v) args)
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
  if not (List.memq d c.equation_defs) then c.equation_defs <- d::c.equation_defs;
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
          | Let (a,v,b,nondep) -> mk c (Let (go a,go v,go b,nondep))
          | Proj (s,i,x) -> mk c (Proj (s,i,go x))
          | _ -> f in
        apps c.a f (List.map go args)) in
  let result = go goal in
  match !found with
  | _ when all -> result
  | None -> fail "rw found no applicable equation for %s" d.name
  | Some (t,v) -> replace t v goal

(* Reduce a projection on a visible constructor one step. In particular
   keep the head of the returned field available for the next simp rule.
   Full whnf can unfold an array operation past its lemmas. *)
let projection ?(reduce=false) c f args =
  let select owner i target rest =
    let target = if reduce then whnf c target else target in
    match spine target with
    | {node=Const (name,_);_},fields ->
        (match (lookup c name).kind with
         | Constructor k when k.parent=owner && i<k.fields &&
                              List.length fields=k.params+k.fields ->
             Some (apps c.a (List.nth fields (k.params+i)) rest)
         | _ -> None)
    | _ -> None in
  let rec body v args = match v.node,args with
    | Lam (_,{node=Proj (owner,i,{node=Bound 0;_});_}),target::rest ->
        select owner i target rest
    | Lam (_,b),_::rest -> body b rest
    | _ -> None in
  match f.node with
  | Proj (owner,i,target) -> select owner i target args
  | Const (s,_) when args<>[] ->
      (match (lookup c s).kind with Definition (_,v) -> body v args | _ -> None)
  | _ -> None

(* Lean compiles matches to match_N helpers and casesOn wrappers.
   Only commit to unfolding the wrappers if their recursor can
   actually select a branch. Leave a neutral match intact for simp. *)
let matcher_step c d us args =
  let wrapper name =
    String.ends_with ~suffix:".casesOn" name ||
    match String.rindex_opt name '.' with
    | Some i when String.length name>i+7 && name.[i+1]='m' ->
        let last = String.sub name (i+1) (String.length name-i-1) in
        String.starts_with ~prefix:"match_" last &&
        String.for_all (function '0'..'9' | '_' -> true | _ -> false)
          (String.sub last 6 (String.length last-6))
    | _ -> false in
  let rec step (d:Env.decl) us args =
    match d.kind with
    | Recursor _ -> constructor_step c d.name us args
    | Definition (_,v) when wrapper d.name ->
        tick c;
        let f,args = spine (beta c.a (apply_levels c d us v) args) in
        (match f.node with
         | Const (name,levels) -> step (lookup c name) levels args
         | _ -> None)
    | _ -> None in
  step d us args

(* Definitional reductions for simp. Preserve the head of a branch
   result so library rules can still distinguish it. *)
let reduce_step c f args =
  match f.node,args with
  | Lam _,_::_ -> Some (beta c.a f args)
  | Let (_,v,b,_),_ -> Some (apps c.a (inst c.a b v) args)
  | Const (id,us),_::_ ->
      (match matcher_step c (lookup c id) us args with
       | Some _ as step -> step
       | None -> projection c f args)
  | _ -> projection c f args
