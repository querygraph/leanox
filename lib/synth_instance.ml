(* Lean.Meta.SynthInstance and Lean.Meta.Instances.computeSynthOrder.
   Each candidate has its own locals. Only checked, fully instantiated
   dictionaries cross the boundary between two search nodes. *)
open Env
open Term
open Type_checker
open Constraints
open Unify

type query = {
  cls : string;
  us : Level.t option list;
  args : Term.t option list;
  exact : Term.t option;
}

let split t =
  match spine t with
  | {node=Const (name,us);_},args -> name,us,args
  | _ -> raise Mismatch

let rec result_type ty = match ty.node with
  | Pi (_,body) -> result_type body
  | _ -> ty

let known t =
  match t.node with
  | Pi _ ->
      (* Keep bound variables inside their telescope until search opens it. *)
      let cls,_,_ = split (result_type t) in
      {cls;us=[];args=[];exact=Some t}
  | _ ->
      let cls,us,args = split t in
      {cls;us=List.map Option.some us;args=List.map Option.some args;exact=Some t}

let same_query a b = match a.exact,b.exact with
  | Some x,Some y -> Term.same x y
  | Some _,None | None,Some _ -> false
  | None,None ->
      a.cls=b.cls && List.equal (Option.equal Level.equal) a.us b.us &&
      List.equal (Option.equal Term.same) a.args b.args

(* Only unfold an abbreviation when its head obscures a pattern. Full
   whnf would turn ReaderT itself into a lambda and lose the parameters
   needed to identify the next monad. *)
let unfold c t =
  match spine t with
  | {node=Const (name,us);_},args ->
      let d = lookup c name in
      (match d.kind with
       | Definition (rank,body) when rank=max_int ->
           tick c;
           let t = beta c.a (apply_levels c d us body) args in
           (* A type alias written with a parameter may expose
              fun α => T ε α. Recover T ε for first-order matching. *)
           let rec eta t = match t.node with
             | Lam (dom,b) ->
                 let x = fresh c.a dom in
                 (match (eta (inst c.a b x)).node with
                  | App (fn,y) when x==y && not (Matcher.occurs x fn) -> fn
                  | _ -> t)
             | _ -> t in
           Some (eta t)
       | _ -> None)
  | _ -> None

(* Instance resolution sees through reducible definitions only. The
   environment does not record the reducible attribute of imported
   definitions yet, so this recognizes the unambiguous case: a constant
   that is itself a type, written with def and not abbrev, such as
   Lean.SubExpr.Pos for Nat. It is a different head from its body. *)
let rec reducible_head c t =
  match unfold c t with Some t -> reducible_head c t | None -> t

let type_synonym c t = match t.node with
  | Const (name,_) ->
      (match Env.Names.find_opt name c.env.names with
       | Some {kind=Definition (rank,_);ty={node=Sort _;_};_} when rank<>max_int -> Some name
       | _ -> None)
  | _ -> None

let same_synonym c a b =
  match type_synonym c (reducible_head c a),type_synonym c (reducible_head c b) with
  | None,None -> true
  | Some x,Some y -> x=y
  | Some _,None | None,Some _ -> false

let instance_eq c a b = same_synonym c a b && defeq c a b

let agrees c q ty =
  match q.exact with
  | Some goal ->
      (match spine ty,spine goal with
       | ({node=Const (x,_);_},xs),({node=Const (y,_);_},ys)
         when x=y && List.length xs=List.length ys ->
           List.for_all2 (same_synonym c) xs ys
       | _ -> true)
      && defeq c ty goal
  | None ->
      let match_known eq expected actual = Option.fold ~none:true ~some:(eq actual) expected in
      match spine ty with
      | {node=Const (cls,us);_},args ->
          cls=q.cls && List.length q.us=List.length us && List.length q.args=List.length args &&
          List.for_all2 (match_known Level.equal) q.us us && List.for_all2 (match_known (instance_eq c)) q.args args
      | _ -> false

let rec constrain s p t =
  let f,ps = spine p and g,ts = spine t in
  match f.node,g.node with
  | Pi (dom,{node=App (({node=Local _;_} as pred),{node=Bound 0;_});_}),
    Pi (actual,body) when ps=[] && ts=[] && List.exists ((==) pred) s.vars ->
      (* A quantified instance conclusion can determine its predicate
         even when the target body is not a simple application. *)
      constrain s dom actual;
      collect s pred (mk s.c (Lam (actual,body)))
  | Const (n,_),Const (m,_) when n<>m ->
      (match unfold s.c t with
       | Some t -> constrain s p t
       | None ->
           match unfold s.c p with
           | Some p -> constrain s p t
           | None -> collect s p t)
  | Const _,Const _ when List.length ps=List.length ts ->
      collect s f g;
      List.iter2 (constrain s) ps ts
  | _ -> collect s p t

(* Substitute universe variables before inserting the actual arguments:
   the caller's universe parameters may have the same names. *)
let resolve s t =
  let t = if not t.poly || s.d.params=[] then t else
    let sub = Level.subst s.levels in
    rewrite s.c.a t ~skip:(fun _ e -> not e.poly)
      ~leaf:(fun _ e -> match e.node with
        | Sort u -> mk s.c (Sort (sub u))
        | Const (n,us) -> mk s.c (Const (n,List.map sub us))
        | _ -> e) in
  let t = Matcher.replace s.c s.values t in
  if t.top>0 && List.exists (fun x -> Matcher.occurs x t) s.vars then raise Not_found;
  t

(* A missing output is a wildcard only for choosing the child dictionary.
   Its actual type is matched back against the parent's full domain. *)
let subgoal ?(allow_inputs=false) s dom =
  match resolve s dom with
  | t -> known t
  | exception Not_found ->
      (* A quantified dictionary needs a closed telescope. A later
         dictionary can still determine its dependencies. *)
      let cls,us,args = match dom.node with
        | Pi _ -> raise Not_found
        | _ -> split dom in
      let us = List.map (fun u -> try Some (Level.subst s.levels u) with Not_found -> None) us in
      let decl = lookup s.c cls in
      (* Class.checkOutParam also marks instance binders depending on
         earlier outputs. For [Input ι elem idx] the choice of ι fixes
         idx and the associated [DecidableEq idx] in the same step. *)
      let outputs = lazy (fst (Class_info.outputs decl)) in
      let rec inputs i ty = function
        | [] -> []
        | a::rest ->
            match ty.node with
            | Pi (domain,b) ->
                let v = match resolve s a with
                  | x -> Some x
                  | exception Not_found ->
                      match head_name domain with
                      | Some ("outParam"|"semiOutParam") -> None
                      | _ when allow_inputs || List.mem i (Lazy.force outputs) -> None
                      | _ -> raise Not_found in
                v::inputs (i+1) b rest
            | _ -> raise Mismatch in
      {cls;us;args=inputs 0 decl.ty args;exact=None}

let candidate c solve q d accept =
  if d.line >= c.decl.line then raise Mismatch;
  let s = start c d [] in
  let rec open_type args ks t = match t.node with
    | Pi (dom,b) ->
        let k,ks = next_binder ks in
        let x = variable s dom in
        open_type ((x,k)::args) ks (inst c.a b x)
    | _ -> List.rev args,t in
  let args,result = open_type [] d.binders d.ty in
  let rec view result =
    let cls,us,params = split result in
    if cls=q.cls then us,params else
      match unfold c result with None -> raise Mismatch | Some t -> view t in
  let us,params = view result in
  if List.length us<>List.length q.us || List.length params<>List.length q.args
  then raise Mismatch;
  List.iter2 (fun p -> Option.iter (collect_level s p)) us q.us;
  List.iter2 (fun p -> Option.iter (constrain s p)) params q.args;
  (* Reject a mismatch before recursively trying its prerequisites. *)
  (match resolve s result with
   | ty -> if not (agrees c q ty) then raise Mismatch
   | exception Not_found -> ());
  (* A partial child can have several outputs. Pass the rest of the
     obligations as a continuation, with a private substitution per
     answer. A failed later obligation can then try the next answer. *)
  let rec schedule s = function
    | [] ->
        let us = levels s in
        let xs = List.map (fun (x,_) -> get s.values x) args in
        let v = apps c.a (mk c (Const (d.name,us))) xs in
        if not (agrees c q (infer c true v)) then raise Mismatch;
        accept v
    | todo ->
        let rec ready deferred = function
          | [] -> raise Mismatch
          | x::xs ->
              let dom = local_type x in
              match subgoal s dom with
              | exception Not_found -> ready (x::deferred) xs
              | child ->
                  solve child (fun v ->
                    let next = {s with values=(x,v)::s.values} in
                    if child.exact=None then begin
                      let actual = infer c true v in
                      constrain next dom actual;
                      let expected = try resolve next dom with Not_found -> raise Mismatch in
                      if not (defeq c actual expected) then raise Mismatch
                    end;
                    schedule next (List.rev_append deferred xs)) in
        ready [] todo in
  let pending = List.filter_map (function
    | x,Instance when Unify.find s.values x=None -> Some x
    | _ -> None) args in
  let pending = if d.synth_order=[] || List.length pending<2 then pending else
    let slots = Array.of_list args in
    let ordered = List.filter_map (fun i ->
      if i<0 || i>=Array.length slots then raise Mismatch;
      let x,k = slots.(i) in
      if k=Instance && Unify.find s.values x=None then Some x else None) d.synth_order in
    if List.length ordered<>List.length pending then raise Mismatch;
    ordered in
  (* Only solving a pending dictionary can supply a missing argument,
     and only through a variable in that dictionary's domain. *)
  List.iter (fun (x,k) ->
    if k<>Instance && Unify.find s.values x=None &&
       not (List.exists (fun y -> Matcher.occurs x (local_type y)) pending)
    then raise Mismatch) args;
  schedule s pending

(* A local family has fixed universe levels. Only its freshly opened
   arguments may be assigned. Check the specialized dictionary before
   passing it to the caller, including for queries with unknown outputs. *)
let decision_family = function
  | "DecidableEq" | "DecidablePred" | "DecidableRel" | "DecidableLT" | "DecidableLE" -> true
  | _ -> false

let local_family c q x ty =
  if head_name (result_type ty)<>Some q.cls then raise Mismatch;
  let vars,result = Recursor.binders c ~reduce:false ty in
  let _,_,params = split result in
  if List.length params<>List.length q.args then raise Mismatch;
  let bindings = List.fold_left2 (fun acc pat -> function
    | None -> acc
    | Some arg -> Unify.solve c vars acc pat arg) [] params q.args in
  let v = apps c.a x (List.map (get bindings) vars) in
  if not (agrees c q (infer c true v)) then raise Mismatch;
  v

(* Share ground answers within one application and local context.
   An open query has no unique answer. A failure can be specific to the
   active search path, so never cache failures or unfinished candidates. *)
let create ~candidates c ctx =
  let answers = ref [] in
  let rec search seen q accept =
    tick c;
    if List.length seen >= 32 || List.exists (same_query q) seen then raise Mismatch;
    if q.exact=None then lookup_instance seen q accept else
    let v = match List.find_opt (fun (key,_) -> same_query key q) !answers with
      | Some (_,v) -> v
      | None ->
          let v = lookup_instance seen q Fun.id in
          answers := (q,v)::!answers;
          v in
    accept v
  and lookup_instance seen q accept =
    let rec locals = function
      | [] ->
          (match q.exact with
           | Some ({node=Pi _;_} as ty) ->
               let xs,body = Recursor.binders c ~reduce:false ty in
               search (q::seen) (known body) (fun v ->
                 let fn = close c.a ~lambda:true xs v in
                 expect c fn ty; accept fn)
           | Some t -> try_next (candidates c.env q.cls t)
           | None -> try_next (Option.value ~default:[] (Env.candidates c.env q.cls)))
      | ("$instance",x)::rest ->
          let ty = infer c true x in
          if agrees c q ty then (try accept x with Mismatch -> locals rest)
          else (Option.iter (constrain_section c ty) q.exact;
            let ty = if q.cls = "Decidable" &&
                Option.fold ~none:false ~some:decision_family (head_name ty)
              then whnf c ty else ty in
            match ty.node,q.exact with
            | Pi _,Some {node=Pi _;_} -> locals rest
            | Pi _,_ ->
                (try accept (local_family c q x ty) with
                 | Mismatch -> locals rest
                 | Failure _ when c.fuel>0 -> locals rest)
            | _ -> locals rest)
      | _::rest -> locals rest
    and try_next = function
      | [] -> accept (fallback seen q)
      | (_,d)::ds ->
          tick c;
          (try candidate c (search (q::seen)) q d accept with
           | Mismatch -> try_next ds
           | Failure _ when c.fuel>0 -> try_next ds) in
    locals ctx
  and fallback seen q =
    (* DecidableEq is a class-valued abbreviation. Look for a dictionary
       at the carrier type, then specialize both sides. *)
    match q.cls,q.args,q.exact with
    | "NeZero",_,Some goal when Option.is_some (Env.find c.env "Nat.instNeZeroSucc") ->
        (* The successor instance has a non-invertible addition in its
           result. Recover the predecessor only for concrete naturals. *)
        (match spine goal with
         | _,[{node=Const ("Nat",[]);_};_;value] ->
             (match (whnf c value).node with
              | Nat n when Z.sign n > 0 ->
                  let v = Recursor.app c "Nat.instNeZeroSucc" [] [nat c (Z.pred n)] in
                  if not (agrees c q (infer c true v)) then raise Mismatch;
                  v
              | _ -> raise Mismatch)
         | _ -> raise Mismatch)
    | name,_,Some ty when decision_family name && name<>"DecidableEq" ->
        (match whnf c ty with
         | {node=Pi _;_} as family ->
             let xs,body = Recursor.binders c ~reduce:false family in
             let v = search (q::seen) (known body) Fun.id in
             let fn = close c.a ~lambda:true xs v in
             expect c fn ty; fn
         | _ -> raise Mismatch)
    | "Decidable",[Some p],Some goal ->
        (match spine p with
         | ({node=Lam _;_} as fn),(_::_ as args) ->
             let prop = beta c.a fn args in
             search (q::seen) (known (Recursor.app c "Decidable" [] [prop])) Fun.id
         | {node=Const ("Ne",us);_},[ty;x;y] ->
             let eq = apps c.a (mk c (Const ("Eq",us))) [ty;x;y] in
             let ne = mk c (App (const c "Not",eq)) in
             search (q::seen) (known (mk c (App (const c "Decidable",ne)))) Fun.id
         | {node=Const ("Eq",us);_},[ty;x;y] ->
             let cls = mk c (App (mk c (Const ("DecidableEq",us)),ty)) in
             let fn = search (q::seen) (known cls) Fun.id in
             let result = apps c.a fn [x;y] in
             expect c result goal; result
         | _ -> raise Mismatch)
    | _ -> raise Mismatch
  in
  fun q -> search [] q Fun.id

let require search goal =
  try search (known goal) with Mismatch -> fail "no instance for %s" (show goal)

(* Infer outputs before the enclosing application's hidden arguments
   are fixed. Re-check every cached dictionary at its final domain. *)
let infer_outputs search s cached slots =
  let trial = {s with values=cached @ s.values} in
  let rec loop changed pending = function
    | [] when changed && pending<>[] -> loop false [] (List.rev pending)
    | [] -> ()
    | (x,dom as slot)::rest ->
        match subgoal trial dom with
        | exception Not_found -> loop changed (slot::pending) rest
        | q ->
            let v = search q in
            constrain trial dom (infer s.c true v);
            trial.values <- (x,v)::trial.values;
            loop true pending rest in
  loop false [] slots;
  s.levels <- trial.levels;
  s.values <- trial.values
