(* Lean.Elab.Deriving.DecEq and slean's elab/deriving/dec_eq.rs.
   Build proof terms directly. Each row recurses on the first value,
   then inspects the second without generating a second induction. *)
open Env
open Term
open Type_checker

let dec_eq ~fuel ~line ~name a env owner =
  let d = match Env.find env owner with
    | Some d -> d | None -> fail "unknown deriving target %s" owner in
  let header = {d with name;line;kind=Axiom} in
  let c = {(checker ~fuel env header) with a} in
  let one = Level.Succ Level.Zero in
  let apply = apps a and lam = close a ~lambda:true and pi = close a ~lambda:false in
  let app = Recursor.app c in
  let fresh = fresh a in
  let not_ p = app "Not" [] [p] and dec p = app "Decidable" [] [p] in
  let eq u t x y = app "Eq" [u] [t;x;y] in
  let decision u t = app "DecidableEq" [u] [t] in
  let us = List.map (fun p -> Level.Param p) d.params in
  let unsupported () = fail "unsupported deriving DecidableEq for %s" owner in
  let ps,u,ctors = match d.kind with
    | Inductive {params;ctors;indices=0;nested=0;all=[_];_} ->
        let ps,result = Inductive.bind c params d.ty in
        let u = sort c result in
        if Level.zero u then unsupported ();
        ps,u,ctors
    | _ -> unsupported () in
  let dicts = List.map (fun p -> match (local_type p).node with
    | Sort l -> fresh (decision l p)
    | _ -> unsupported ()) ps in
  let ctx = List.map (fun x -> "$instance",x) dicts in
  let ty = app owner us ps in
  let nullary id = match (lookup c id).kind with
    | Constructor {fields=0;_} -> true | _ -> false in
  if ps=[] && ctors<>[] && List.for_all nullary ctors &&
     List.for_all (fun id -> Names.mem id env.names)
       [owner ^ ".ctorIdx";"Nat.ble";"cond";"dite";"instDecidableEqNat";
        "Eq.symm";"Eq.trans";"congrArg"] then
    Enum_eq.generate c header owner us u ty ctors
  else
  let equal = eq u ty in
  let intro ctor fields = app ctor us (ps @ fields) in
  let fields ctor =
    let cd = lookup c ctor in
    let n = match cd.kind with Constructor k -> k.fields | _ -> unsupported () in
    let xs,_ = Inductive.bind c n (Recursor.specialize_params c cd us ps) in
    List.iter (fun x ->
      if List.exists (fun v -> Matcher.occurs v (local_type x)) xs then unsupported ()) xs;
    xs in
  let cases l motive x branches =
    app (owner ^ ".casesOn") (l::us) (ps @ [motive;x] @ branches) in
  let x = fresh ty and y = fresh ty in
  let compare x y = dec (equal x y) in
  let motive = lam [x] (pi [y] (compare x y)) in
  let row left =
    let xs = fields left in
    let lhs = intro left xs in
    let ihs = List.filter_map (fun x ->
      if defeq c (local_type x) ty then Some (x,fresh (pi [y] (compare x y)))
      else None) xs in
    let rights = List.map (fun ctor -> ctor,fields ctor) ctors in
    (* A nondependent motive can inspect the tag or project a single
       field. Values for the other constructors are never inspected by
       the projection proof. *)
    let getter l target on_match fallback =
      let branches = List.map (fun (ctor,ys) ->
        lam ys (if ctor=left then on_match ys else fallback)) rights in
      lam [y] (cases l (lam [y] target) y branches) in
    let tag = lazy (getter one (mk c (Sort Zero)) (fun _ -> const c "True") (const c "False")) in
    let branch (right,ys) =
      let rhs = intro right ys in
      let goal = equal lhs rhs in
      let no reject =
        let h = fresh goal in
        app "Decidable.isFalse" [] [goal;lam [h] (reject h)] in
      let different h =
        let z = fresh ty in
        let e = fresh (equal lhs z) in
        let distinguish = lam [z;e] (apply (Lazy.force tag) [z]) in
        app "Eq.rec" [Zero;u] [ty;lhs;distinguish;const c "True.intro";rhs;h] in
      (* Compare fields in order. A positive step changes one field by
         congruence. A negative step projects the proposed equality. *)
      let rec same_ctor prefix before proof xs ys =
        match xs,ys with
        | [],[] -> app "Decidable.isTrue" [] [goal;proof]
        | x::xs,y::ys ->
            let field = local_type x in
            if is_prop c field then same_ctor (y::prefix) before proof xs ys else
            let l = sort c (infer c true field) in
            let p = eq l field x y in
            let test = match List.find_opt (fun (v,_) -> v==x) ihs with
              | Some (_,ih) -> apply ih [y]
              | None -> Application.instance c ctx (dec p) in
            let h = fresh p and hn = fresh (not_ p) in
            let build v = intro left (List.rev_append prefix (v::xs)) in
            let after = build y in
            let congr = app "congrArg" [l;u] [field;ty;x;y;lam [x] (build x);h] in
            let proof = app "Eq.trans" [u] [ty;lhs;before;after;proof;congr] in
            let yes = same_ctor (y::prefix) after proof xs ys in
            let reject h =
              let proj = getter l field (fun vs -> List.nth vs (List.length prefix)) x in
              apply hn [app "congrArg" [u;l] [ty;field;lhs;rhs;proj;h]] in
            app "dite" [one] [dec goal;p;test;lam [h] yes;lam [hn] (no reject)]
        | _ -> assert false in
      let body = if left<>right then no different else
        same_ctor [] lhs (app "Eq.refl" [u] [ty;lhs]) xs ys in
      lam ys body in
    let target = lam [y] (compare lhs y) in
    let body = cases one target y (List.map branch rights) in
    lam (xs @ List.map snd ihs @ [y]) body in
  let result_sort = sort c (infer c true (pi [y] (compare x y))) in
  let body = app (owner ^ ".rec") (result_sort::us) (ps @ [motive] @ List.map row ctors @ [x]) in
  let args = ps @ dicts in
  let ty = pi args (decision u ty) and value = lam (args @ [x]) body in
  let binders = Env.hidden (List.length ps) @ List.map (fun _ -> Instance) dicts in
  [{header with ty;kind=Definition (1,value);binders}]

(* Lean.Elab.Deriving.Inhabited and slean's deriving/inhabited.rs.
   Try every constructor before assuming any parameter is inhabited.
   A successful second pass binds only the dictionaries it used. *)
let inhabited ~fuel ~line ~name a env owner =
  let d = match Env.find env owner with
    | Some d -> d | None -> fail "unknown deriving target %s" owner in
  let header = {d with name;line;kind=Axiom} in
  let c = {(checker ~fuel env header) with a} in
  let us = List.map (fun u -> Level.Param u) d.params in
  let app = Recursor.app c in
  let ps,u,ctors = match d.kind with
    | Inductive {params;indices=0;ctors;_} ->
        let ps,t = Inductive.bind c params d.ty in
        ps,sort c t,ctors
    | _ -> fail "deriving Inhabited needs an unindexed type: %s" owner in
  let target = app owner us ps in
  let dictionary l ty = app "Inhabited" [l] [ty] in
  let try_all assume =
    let dicts = List.filter_map (fun x ->
      match (whnf c (local_type x)).node with
      | Sort l when assume -> Some (x,fresh a (dictionary l x))
      | _ -> None) ps in
    let ctx = List.map (fun (_,x) -> "$instance",x) dicts in
    let default ty =
      let v = sort c (infer c true ty) in
      let inst = Application.instance c ctx (dictionary v ty) in
      app "Inhabited.default" [v] [ty;inst] in
    let make ctor =
      match Env.fields env owner with
      | Some names ->
          Structure_fields.fill c owner us ps names ~given:(fun _ _ _ -> None)
            ~missing:(fun _ ty -> default ty)
      | None ->
          let cd = lookup c ctor in
          let rec fields args ty = match ty.node with
            | Pi (dom,b) ->
                let arg = default dom in
                fields (arg::args) (inst a b arg)
            | _ -> app ctor us (ps @ List.rev args) in
          fields [] (Recursor.specialize_params c cd us ps) in
    List.find_map (fun ctor ->
      try
        let value = make ctor in
        expect c value target;
        Some (value,List.filter (fun (_,x) -> Matcher.occurs x value) dicts)
      with Failure _ when c.fuel>0 -> None) ctors in
  let value,dicts = match try_all false with
    | Some found -> found
    | None -> match try_all true with
      | Some found -> found
      | None -> fail "failed to generate Inhabited instance for %s" owner in
  let args = ps @ List.map snd dicts in
  let pi = close a ~lambda:false and lam = close a ~lambda:true in
  let aux = {header with name=name ^ ".default";ty=pi args target;
             kind=Definition (1,lam args value);
             binders=Env.hidden (List.length ps) @ List.map (fun _ -> Instance) dicts} in
  let inputs = List.concat_map (fun p ->
    match List.find_opt (fun (x,_) -> p==x) dicts with
    | Some (_,arg) -> [p,Implicit;arg,Instance]
    | None -> [p,Implicit]) ps in
  let ordered,binders = List.split inputs in
  let result = app "Inhabited.mk" [u] [target;app aux.name us args] in
  let rec interleave names = function
    | [] -> []
    | Instance::ks -> "_" :: interleave names ks
    | _::ks -> (match names with [] -> [] | n::ns -> n :: interleave ns ks) in
  let labels = interleave d.labels binders in
  let inst = {header with line=line+1;binders;labels;ty=pi ordered (dictionary u target);
              kind=Definition (1,lam ordered result)} in
  [aux;inst]
