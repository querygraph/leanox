(* Lean Meta/Tactic/Rewrite.lean. Rewrite an equality goal by producing
   an explicit transport. There are no new kernel rules for tactics. *)
open Term
open Type_checker

let equality c ty =
  let h,args = spine (whnf c ty) in
  match h.node,args with
  | Const ("Eq",[u]),[a;x;y] -> u,a,x,y
  | _ -> fail "rw expects an equality proof, found %s" (show ty)

type argument = Given of Term.t | Delayed of (Term.t -> Term.t)
type rule = Proof of Term.t | Lemma of Env.decl * (int * argument) list

(* A partial application such as eq_comm (a := 0) leaves the other
   implicit arguments for the rewrite site. Preserve binder positions,
   even when the given arguments skip over implicit parameters. *)
let partial_rule ?check d synth args =
  (* For [rw [f (g h)]] a parameter of g may be fixed only by the
     occurrence matched by f. Check it against f's specialized binder. *)
  let supply_arg t = match synth t with
    | x -> Given x
    | exception (Failure _ as ex) ->
        match check with None -> raise ex | Some check -> Delayed (fun ty -> check ty t) in
  let named,args = Parser.arguments args in
  let rec supply i kinds labels named args ty =
    if named=[] && args=[] then [] else
    match ty.node with
    | Pi (_,body) ->
        let kind,kinds = Env.next_binder kinds in
        let given,labels,named = Parser.next_argument labels named in
        let rest args = supply (i+1) kinds labels named args body in
        (match given,kind,args with
         | Some t,_,_ -> (i,supply_arg t)::rest args
         | None,Explicit,t::ts -> (i,supply_arg t)::rest ts
         | _ -> rest args)
    | _ -> fail "invalid rewrite arguments of %s" d.Env.name in
  Lemma (d,supply 0 d.binders d.labels named args d.ty)

(* A conditional simp theorem may bind a value only through a premise
   such as f a = some b. Infer b when one side reduces to a constructor,
   then require an actual proof of every remaining premise. The final
   application is type-checked, even when all side conditions reduce. *)
let rec discharge ?(facts=[]) ~premises c ctx (s:Constraints.constraints) =
  (* A named implication can prove a condition of another simp rule.
     Match its conclusion, then solve its premises from local evidence.
     Use it only after checking the complete application. *)
  let fact goal (d:Env.decl) =
    try
      let vars,result = Recursor.binders c ~reduce:false d.ty in
      if Constraints.head_name result<>Constraints.head_name goal then None else
      let trial = Constraints.start c d [] in
      trial.vars <- vars;
      Constraints.collect trial result goal;
      discharge ~premises:true c ctx trial;
      let proof = Recursor.app c d.name (Constraints.levels trial)
          (List.map (Unify.get trial.values) vars) in
      expect c proof goal;
      Some proof
    with Unify.Mismatch | Failure _ when c.fuel>0 -> None in
  let resolve t = try Some (Synth_instance.resolve s t) with Not_found -> None in
  let infer_value p v =
    let p = Matcher.replace c s.values (apply_levels c s.d (Application.levels s) p) in
    s.values <- Unify.solve c s.vars s.values p (whnf c v) in
  let solve x =
    let ty = local_type x in
    (match spine ty with
     | {node=Const ("Eq",_);_},[_;a;b] ->
         (match resolve a,resolve b with
          | Some v,None -> infer_value b v
          | None,Some v -> infer_value a v
          | _ -> ())
     | _ -> ());
    match resolve ty with
    | None -> ()
    | Some goal ->
        let proof = match spine goal with
          | {node=Const ("Eq",[u]);_},[a;l;r] when defeq c l r ->
              Some (Recursor.app c "Eq.refl" [u] [a;l])
          | _ when is_prop c goal ->
              (match List.find_map (fun (_,v) ->
                 if defeq c (infer c false v) goal then Some v else None) ctx with
               | None -> List.find_map (fact goal) facts
               | proof -> proof)
          | _ -> None in
        Option.iter (fun p -> s.values <- (x,p)::s.values) proof in
  (* An order lemma may require class parameters absent from its lhs.
     Solve them in telescope order so later classes see the same
     dictionaries that were matched in the candidate. *)
  let search = lazy (Synth_instance.create ~candidates:Application.candidates c ctx) in
  (* Class projections make earlier dictionaries implicit when the
     receiver determines them. A rewrite can lack that receiver too. *)
  let rec required_by_instance x kinds = function
    | [] -> false
    | y::ys ->
        let kind,rest = Env.next_binder kinds in
        (kind=Env.Instance && Unify.occurs x (local_type y)) ||
        required_by_instance x rest ys in
  let rec fill kinds = function
    | [] -> ()
    | x::xs ->
        let kind,rest = Env.next_binder kinds in
        if Unify.find s.values x=None then begin
          if kind=Env.Instance ||
             (kind=Env.Implicit && Application.class_type c.env (local_type x) &&
              required_by_instance x rest xs) then
            match resolve (local_type x) with
            | Some goal ->
                let dict = Synth_instance.require (Lazy.force search) goal in
                s.values <- (x,dict)::s.values
            | None -> ()
          else if premises then solve x
        end;
        fill rest xs in
  fill s.d.binders s.vars

(* Solve higher-order patterns under binders, such as p x in
   exists_eq_right. A solution may mention the local context outside
   the pattern and only the distinct bound arguments supplied to p.
   Recheck the entire instantiated theorem before accepting a rewrite. *)
let collect_predicates c (s:Constraints.constraints) pattern actual =
  let outer = c.a.locals in
  let rec telescope = function
    | [] -> true
    | x::xs ->
        not (List.exists (fun y -> x==y || Unify.occurs y (local_type x)) xs)
        && telescope xs in
  let rec visit bound pat value =
    tick c;
    match pat.node,value.node with
    | Lam (_,p),Lam (dom,v) | Pi (_,p),Pi (dom,v) ->
        let x = fresh c.a dom in
        visit (x::bound) (inst c.a p x) (inst c.a v x)
    | App (f,x),_ ->
        let head,args = spine pat in
        if bound<>[] && List.exists ((==) head) s.vars then begin
          if Unify.find s.values head=None &&
             List.for_all (fun t -> List.exists ((==) t) bound) args &&
             telescope args
          then begin
            let fn = close c.a ~lambda:true args value in
            if fn.top<=outer then Application.collect s head fn
          end
        end else (match value.node with
          | App (g,y) -> visit bound f g; visit bound x y
          | _ -> ())
    | _ -> () in
  visit [] pattern actual

(* A bare polymorphic theorem such as List.all_append may determine
   every implicit argument only after a rewrite occurrence is chosen. *)
let specialize_rule ?obligations ?(root_only=false) ?instances ?conditions ?accept c ~backward proof goal =
  let ty = match proof with Proof p -> infer c true p | Lemma (d,_) -> d.ty in
  let vars,body = Recursor.binders c ~reduce:true ty in
  let iff,x,y = match spine body with
    | {node=Const ("Iff",_);_},[x;y] -> true,x,y
    | _ -> let _,_,x,y = equality c body in false,x,y in
  let pattern = if backward then y else x in
  (* Avoid normalizing unrelated applications while looking for a
     simp match. Arithmetic methods can have extra dictionary arguments.
     Conversion below still has to justify every accepted match. *)
  let matches_head = match conditions,spine pattern with
    (* An induction hypothesis may still mention a recursive definition
       after simp [f] has exposed the recursor in the goal. A closed
       local equation needs no pattern inference. Check conversion. *)
    | Some _,_ when vars=[] && (match proof with Proof _ -> true | _ -> false) ->
        (fun _ -> true)
    | Some _,({node=Const (head,_);_},pats) ->
        let arity = List.length pats in
        (* Treat Nat literals as discrimination keys. In particular a
           zero in a rule need not evaluate a symbolic sum just to see
           if it might reduce to zero. Count from the right to allow
           extra type and dictionary parameters on arithmetic methods. *)
        let literal t = match spine t with
          | {node=Nat n;_},[] -> Some n
          | {node=Const ("Nat.zero",_);_},[] -> Some Z.zero
          | {node=Const ("OfNat.ofNat",_);_},
            [_;{node=Nat n;_};_] -> Some n
          | _ -> None in
        let keys = List.filter_map Fun.id (List.mapi (fun i p ->
          Option.map (fun n -> arity-1-i,n) (literal p)) pats) in
        (fun candidate ->
          match spine candidate with
          | {node=Const (name,_);_},args ->
              let len = List.length args in
              let possible = if head=name then len=arity else
              (match head,name with
               | ("HAdd.hAdd" | "Add.add" | "Nat.add"),("HAdd.hAdd" | "Add.add" | "Nat.add")
               | ("HMul.hMul" | "Mul.mul" | "Nat.mul"),("HMul.hMul" | "Mul.mul" | "Nat.mul")
               | ("HDiv.hDiv" | "Div.div" | "Nat.div"),("HDiv.hDiv" | "Div.div" | "Nat.div")
               | ("HPow.hPow" | "Pow.pow" | "Nat.pow"),("HPow.hPow" | "Pow.pow" | "Nat.pow")
               | ("Max.max" | "Nat.max"),("Max.max" | "Nat.max") -> len>=2
               | _ -> false) in
              possible && List.for_all (fun (i,n) ->
                i<len && Option.fold ~none:false ~some:(Z.equal n)
                  (literal (List.nth args (len-1-i)))) keys
          | _ -> false)
    | _ -> (fun _ -> true) in
  let complete s = match conditions,instances with
    | Some (ctx,facts),_ -> discharge ~facts ~premises:true c ctx s
    | None,Some ctx -> discharge ~premises:false c ctx s
    | _ -> () in
  let seen = Hashtbl.create 32 in
  let rec search candidate =
    if Hashtbl.mem seen candidate.id then None else begin
      Hashtbl.add seen candidate.id ();
      tick c;
      try
        if candidate.loose <> 0 || not (matches_head candidate) then raise Unify.Mismatch;
        (* Keep side conditions private to the candidate until its
           specialized equation has passed the conversion checks. *)
        let pending = ref [] in
        let complete s =
          complete s;
          if Option.is_some obligations then
            List.iter (fun x ->
              if Unify.find s.values x=None then begin
                let dom = try Synth_instance.resolve s (local_type x)
                  with Not_found -> raise Unify.Mismatch in
                if not (is_prop c dom) then raise Unify.Mismatch;
                let h = fresh c.a dom in
                pending := h :: !pending;
                s.values <- (x,h)::s.values
              end) vars in
        let p = match proof with
          | Proof proof ->
              let assignments = Unify.solve c vars [] pattern candidate in
              apps c.a proof (List.map (Unify.get assignments) vars)
          | Lemma (d,[]) when d.params=[] &&
              (match pattern.node with Pi _ | Lam _ -> false | _ -> true) ->
              (* Monomorphic rules can match a definitionally equal head,
                 such as Nat.add against a specialized HAdd.hAdd. *)
              let s = Application.start c d [] in
              s.vars <- vars;
              (match Unify.solve c vars [] pattern candidate with
               | values ->
                   s.values <- values;
                   (* A type variable may occur only in the domain of a
                      matched operand, as in the left side of f x = g x. *)
                   if List.length values < List.length vars then
                     List.iter (fun (x,v) ->
                       let dom = local_type x in
                       if dom.top>0 then Application.collect s dom (infer c true v)) values
               | exception Unify.Mismatch when Option.is_some obligations ->
                   (* Indexing carries a dependent validity predicate.
                      Collect under its lambdas, then check the entire
                      specialization against the candidate below. *)
                   if Constraints.head_name pattern<>Constraints.head_name candidate ||
                      List.compare_lengths (snd (spine pattern)) (snd (spine candidate))<>0
                   then raise Unify.Mismatch;
                   Application.collect s pattern candidate);
              complete s;
              apps c.a (const c d.name) (List.map (Unify.get s.values) vars)
          | Lemma (d,supplied) ->
              let h,args = spine pattern and f,xs = spine candidate in
              if List.length args <> List.length xs then raise Unify.Mismatch;
              (match h.node,f.node with
               | Const (a,_),Const (b,_) when a<>b -> raise Unify.Mismatch
               | _ -> ());
              let s = Application.start c d [] in
              s.vars <- vars;
              Application.collect s pattern candidate;
              if List.exists (fun x -> Unify.find s.values x=None) vars then
                Synth_instance.constrain s pattern candidate;
              if List.exists (fun x -> Unify.find s.values x=None) vars then
                collect_predicates c s pattern candidate;
              List.iter (fun (i,v) ->
                let x = match List.nth_opt vars i with Some x -> x | None -> raise Unify.Mismatch in
                let v = match v with
                  | Given v -> v
                  | Delayed check ->
                      match Synth_instance.resolve s (local_type x) with
                      | ty -> check ty
                      | exception Not_found -> raise Unify.Mismatch in
                Application.collect s (local_type x) (infer c true v);
                s.values <- (x,v)::s.values) supplied;
              complete s;
              let args = List.map (Unify.get s.values) vars in
              let us = Application.levels s in
              apps c.a (mk c (Const (d.name,us))) args in
        (* Only a checked propext can turn an equivalence into an
           equality for transport. The axiom-free prelude omits it. *)
        let p = if not iff then p else
          match spine (whnf c (infer c true p)) with
          | {node=Const ("Iff",_);_},[a;b] -> Recursor.app c "propext" [] [a;b;p]
          | _ -> raise Unify.Mismatch in
        let u,a,x,y = equality c (infer c true p) in
        if not (defeq c a (infer c true candidate)) then raise Unify.Mismatch;
        if not (defeq c (if backward then y else x) candidate) then raise Unify.Mismatch;
        Option.iter (fun test ->
          let lhs,rhs = if backward then y,x else x,y in
          if not (test candidate lhs rhs) then raise Unify.Mismatch) accept;
        Option.iter (fun dst -> dst := !pending @ !dst) obligations;
        Some (candidate,p,u,a,x,y)
      with Unify.Mismatch | Failure _ when c.fuel >= 0 ->
        if root_only then None else
        let next x y = match search x with None -> search y | ok -> ok in
        match candidate.node with
        | App (f,x) | Pi (f,x) | Lam (f,x) -> next f x
        | Let (d,v,b,_) -> (match search d with None -> next v b | ok -> ok)
        | Proj (_,_,x) -> search x
        | _ -> None
    end
  in
  match search goal with
  | None -> fail "rw could not find %s in the goal" (show pattern)
  | Some result -> result

let replace c target value body =
  let cache = Hashtbl.create 32 in
  let rec go t = memo cache t.id (fun () ->
    if t.loose = 0 && same t target then value else
    match t.node with
    | App (f,x) -> mk c (App (go f,go x))
    | Pi (d,b) -> mk c (Pi (go d,go b))
    | Lam (d,b) -> mk c (Lam (go d,go b))
    | Let (d,v,b,nondep) -> mk c (Let (go d,go v,go b,nondep))
    | Proj (s,i,x) -> mk c (Proj (s,i,go x))
    | _ -> t)
  in go body

let transport c ~backward (target,p,u,a,x,y) goal continue =
  if not (is_prop c goal) then fail "rw needs a proposition goal";
  let z = fresh c.a a in
  let h = fresh c.a (apps c.a (mk c (Const ("Eq",[u]))) [a;x;z]) in
  let left = replace c target z goal in
  let next = replace c target (if backward then x else y) goal in
  let result = continue next in
  let transport motive base =
    let motive = close c.a ~lambda:true [z;h] motive in
    apps c.a (mk c (Const ("Eq.rec",[Level.Zero;u]))) [a;x;motive;base;y;p]
  in
  if backward then transport left result
  else
    (* Given P y and x = y, transport the identity on P x to P y → P x. *)
    let identity = mk c (Lam (goal,mk c (Bound 0))) in
    mk c (App (transport (mk c (Pi (left,goal))) identity,result))

let rewrite ?obligations ?instances c ~backward proof goal continue =
  transport c ~backward (specialize_rule ?obligations ?instances c ~backward proof goal) goal continue

(* Unfold one layer. Recurse into the original arguments, never the
   inserted body. Beta substitution here requires a closed spine. *)
let unfold c name goal =
  let d = lookup c name in
  let body = match d.kind with
    | Env.Definition (_,v) -> v
    | _ -> fail "cannot unfold %s" name in
  let found = ref false and cache = Hashtbl.create 32 in
  let rec go t = memo cache t.id (fun () ->
    tick c;
    let head,args = spine t in
    let args = List.map go args in
    match head.node with
    | Const (id,us) when id=name ->
        found := true;
        let v = apply_levels c d us body in
        if t.loose=0 then beta c.a v args else apps c.a v args
    | node ->
        let head = match node with
          | Pi (a,b) -> mk c (Pi (go a,go b))
          | Lam (a,b) -> mk c (Lam (go a,go b))
          | Let (a,v,b,nondep) -> mk c (Let (go a,go v,go b,nondep))
          | Proj (s,i,x) -> mk c (Proj (s,i,go x))
          | _ -> head in
        apps c.a head args) in
  let result = go goal in
  if not !found then fail "unfold found no occurrence of %s" name;
  result

let conditional ?matching c goal =
  let seen = Ids.create 32 in
  let rec find t =
    if Ids.mem seen t.id then None else begin
      Ids.add seen t.id ();
      tick c;
      match spine t with
      | {node=Const (("ite" | "dite") as op,us);_},[ty;p;inst;x;y] when t.loose=0 &&
          Option.fold ~none:true ~some:(same p) matching ->
          let rule positive h =
            let lemma = op ^ (if positive then "_eq_left" else "_eq_right") in
            apps c.a (mk c (Const (lemma,us))) [p;inst;h;ty;x;y] in
          Some (p,inst,rule)
      | _ ->
          match t.node with
          | App (a,b) | Lam (a,b) | Pi (a,b) -> List.find_map find [a;b]
          | Let (a,b,d,_) -> List.find_map find [a;b;d]
          | Proj (_,_,x) -> find x
          | _ -> None
    end in
  find goal

let split c ~branch condition goal =
  let p,inst,rule = match condition with
    | Some (p,inst) -> p,inst,None
    | None -> (match conditional c goal with
        | Some (p,inst,rule) -> p,inst,Some rule
        | None -> fail "split needs a closed conditional in the goal") in
  let side positive dom =
    let h = fresh c.a dom in
    let check = branch positive h in
    let proof = match rule with
      | None -> check goal
      | Some r ->
          let rec reduce rule goal =
            rewrite c ~backward:false (Proof (rule positive h)) goal (fun next ->
              match conditional ~matching:p c next with
              | Some (_,_,rule) -> reduce rule next
              | None -> check next) in
          reduce r goal in
    close c.a ~lambda:true [h] proof in
  let u = sort c (infer c true goal) in
  let yes = side true p in
  let no = side false (mk c (App (const c "Not",p))) in
  apps c.a (mk c (Const ("Decidable.byCases",[u]))) [p;goal;inst;yes;no]

(* Lean.Meta.mkNoConfusion, slean-tactic/src/meta/tactic/injection.rs.
   Reduce literals and let bindings before looking for constructors. *)
let constructor c v =
  let t = whnf c v in
  let head,args = spine (match t.node with Nat n -> nat_view c n | _ -> t) in
  match head.node with
  | Const (s,_) ->
      (match (lookup c s).kind with
       | Constructor k when List.length args = k.params + k.fields ->
           s,List.drop k.params args
       | _ -> raise Unify.Mismatch)
  | _ -> raise Unify.Mismatch

let homogeneous c h =
  let head,args = spine (whnf c (infer c false h)) in
  match head.node,args with
  | Const ("HEq",[u]),[a;x;b;y] when defeq c a b ->
      Recursor.app c "eq_of_heq" [u] [a;x;y;h]
  | _ -> h

let tag_contradiction c d us args u ty x y p =
  let tag = Recursor.app c d.Env.name us args in
  Recursor.app c "noConfusion_of_Nat" [u] [ty;tag;x;y;p]

let injection c ~intro p goal =
  let p = homogeneous c p in
  let u,ty,x,y = match spine (whnf c (infer c true p)) with
    | {node=Const ("Eq",[u]);_},[ty;x;y] -> u,ty,x,y
    | _ -> fail "injection expects an equality" in
  let (left,xs),(right,ys) =
    try constructor c x,constructor c y
    with Unify.Mismatch -> fail "injection expects constructor applications" in
  let d,us,args = Inductive.ind_head c ty in
  let v = sort c (infer c true goal) in
  if left<>right then begin
    let tag = lookup c (d.name ^ ".ctorIdx") in
    let absurd = tag_contradiction c tag us args u ty x y p in
    Recursor.app c "False.elim" [v] [goal;absurd]
  end else if xs=[] then intro [] else
  let n = match d.kind with Inductive k -> k.params | _ -> fail "expected inductive" in
  let lemma = lookup c (left ^ ".noConfusion") in
  let arity,fields = No_confusion.ctor_arity lemma.ty in
  let prefix = List.take n args @ [goal] @ xs @ ys in
  let fn = Recursor.app c lemma.name (v::us) prefix in
  let domain fn = fst (pi c (infer c false fn)) in
  (* Homogeneous constructor equality implies definitionally equal
     indices. Supply reflexivity only for the non-fixed indices. *)
  let rec indices fn i =
    if i<0 then fail "malformed constructor lemma %s" lemma.name
    else if i=0 then fn else
    let refl = match spine (whnf c (domain fn)) with
      | {node=Const ("Eq",[w]);_},[a;x;_] -> Recursor.app c "Eq.refl" [w] [a;x]
      | {node=Const ("HEq",[w]);_},[a;x;_;_] -> Recursor.app c "HEq.refl" [w] [a;x]
      | _ -> fail "expected index equality" in
    indices (mk c (App (fn,refl))) (i-1) in
  let fn = indices fn (arity - List.length prefix - 1) in
  let h = match (fst (spine (domain fn))).node with
    | Const ("HEq",_) -> Recursor.app c "heq_of_eq" [u] [ty;x;y;p]
    | _ -> p in
  let fn = mk c (App (fn,h)) in
  let vars,_ = Inductive.bind c fields (domain fn) in
  let body = intro (List.map (homogeneous c) vars) in
  mk c (App (fn,close c.a ~lambda:true vars body))

(* Older or minimal preludes may only have the primitive recursor. *)
let discriminate c p =
  let u,ty,x,y = equality c (infer c true p) in
  let left,_ = constructor c x and right,_ = constructor c y in
  if left=right then raise Unify.Mismatch;
  let d,us,args = Inductive.ind_head c ty in
  match Env.find c.env (d.name ^ ".ctorIdx"),Env.find c.env "noConfusion_of_Nat" with
  | Some tag,Some _ -> tag_contradiction c tag us args u ty x y p
  | None,Some _ when Option.is_some (Env.find c.env (d.name ^ ".noConfusion")) ->
      (* genCtorIdx can disable the tag on a fully elaborated family.
         Lean.Meta.mkNoConfusion requires it for distinct constructors. *)
      raise Unify.Mismatch
  | _ ->
  (match d.kind with
   | Inductive {indices=0;ctors;all=[_];_} when left<>right &&
       List.mem left ctors && List.mem right ctors -> ()
   | _ -> raise Unify.Mismatch);
  let recursor = lookup c (d.name ^ ".rec") in
  let z = fresh c.a ty in
  let lam = close c.a ~lambda:true in
  let f = Recursor.app c recursor.name (Succ Zero::us) (args @ [lam [z] (mk c (Sort Zero))]) in
  let minor f (r:Env.rule) =
    let dom,_ = pi c (infer c false f) in
    let xs,_ = Recursor.binders c ~reduce:false dom in
    mk c (App (f,lam xs (const c (if r.ctor=left then "True" else "False")))) in
  let tag = match recursor.kind with
    | Recursor r -> List.fold_left minor f r.rules
    | _ -> raise Unify.Mismatch in
  let h = fresh c.a (Recursor.app c "Eq" [u] [ty;x;z]) in
  let motive = lam [z;h] (mk c (App (tag,z))) in
  Recursor.app c "Eq.rec" [Zero;u] [ty;x;motive;const c "True.intro";y;p]

let contradiction c ctx goal =
  let bottom = const c "False" in
  let try_hyp (_,p) =
    try
      let ty = whnf c (infer c true p) in
      let proof = match ty.node with
        | Pi (dom,b) when b.loose=0 && defeq c b bottom ->
            (match List.find_opt (fun (_,v) -> defeq c (infer c false v) dom) ctx with
             | Some (_,v) -> mk c (App (p,v))
             | None -> raise Unify.Mismatch)
        | _ when defeq c ty bottom -> p
        | _ -> discriminate c p in
      expect c proof bottom; Some proof
    with Unify.Mismatch | Failure _ when c.fuel>0 -> None in
  match List.find_map try_hyp ctx with
  | Some p -> Recursor.app c "False.elim" [sort c (infer c true goal)] [goal;p]
  | None -> fail "contradiction found no incompatible hypotheses"

let equation c = Equation.reduce c ~replace:(replace c)

(* Compare syntax without arena ids. Parallel work distribution and
   incremental rebuilding must not affect permutation orientation. *)
let decreasing c x y =
  let seen = Pairs.create () in
  let tag t = match t.node with
    | Bound _ -> 0 | Local _ -> 1 | Sort _ -> 2 | Const _ -> 3
    | Nat _ -> 4 | Str _ -> 5 | App _ -> 6 | Lam _ -> 7
    | Pi _ -> 8 | Let _ -> 9 | Proj _ -> 10 | Bytes _ -> 11 in
  let rec order x y =
    if x==y then 0 else
    match Pairs.find seen #(x.id,y.id) with
    | This i -> i
    | Null ->
        tick c;
        let next i f = if i<>0 then i else f () in
        let i = match x.node,y.node with
          | Bound i,Bound j | Local (i,_),Local (j,_) -> Int.compare i j
          | Const (s,u),Const (t,v) -> next (String.compare s t) (fun () -> compare u v)
          | Nat a,Nat b -> Z.compare a b
          | Str a,Str b -> String.compare a b
          | Sort a,Sort b -> compare a b
          | App (a,b),App (u,v) | Pi (a,b),Pi (u,v) | Lam (a,b),Lam (u,v) ->
              next (order a u) (fun () -> order b v)
          | Let (a,b,d,_),Let (u,v,w,_) ->
              next (order a u) (fun () -> next (order b v) (fun () -> order d w))
          | Proj (s,i,a),Proj (t,j,b) -> next (compare (s,i) (t,j)) (fun () -> order a b)
          | _ -> Int.compare (tag x) (tag y) in
        Pairs.add seen #(x.id,y.id) i; i
  in order x y > 0

type simplification =
  | Unfold of Term.t * Term.t
  | Rewrite of (Term.t * Term.t * Level.t * Term.t * Term.t * Term.t)

let try_rule ?(facts=[]) c ctx ~context ~root_only ~backward ~perm rule goal =
  try
    let accept target lhs rhs =
      not (same target rhs) && (not perm || decreasing c lhs rhs) in
    let target,p,u,a,x,y = specialize_rule ~root_only ~conditions:(ctx,facts) ~accept c ~backward rule goal in
    let x,y = if backward then y,x else x,y in
    let p = if backward then Recursor.app c "Eq.symm" [u] [a;y;x;p] else p in
    (* Replacing an index can invalidate a later dependent argument.
       Check the proposed transport before committing to this rewrite.
       A definitional step needs no propositional transport. *)
    (try
       if target!=context then
         ignore (infer c true (replace c target (fresh c.a a) context));
       Some (Rewrite (target,p,u,a,x,y))
     with Failure _ when c.fuel>0 ->
       if defeq c target y then Some (Unfold (target,y)) else None)
  with Failure _ when c.fuel>0 -> None

(* Simplify an open body with one fresh local. For a rewrite below
   its root, congrArg first lifts the equality through the surrounding
   expression. Close the proof over the local before transport in the
   outer goal. Never use a nondependent congruence at a dependent type. *)
let pointwise c ~search goal t =
  match t.node with
  | (Lam (dom,body) | Pi (dom,body)) when t.loose=0 && body.loose<>0 ->
      let x = fresh c.a dom in
      let term = inst c.a body x in
      let lam b = close c.a ~lambda:true [x] b in
      let rebuild rhs = match t.node with
        | Pi _ -> close c.a ~lambda:false [x] rhs
        | _ -> lam rhs in
      (try match search term with
       | None -> None
       | Some (Unfold (target,rhs)) ->
           Some (Unfold (t,rebuild (replace c target rhs term)))
       | Some (Rewrite (target,p,u,a,l,r)) ->
           let ty = infer c true term in
           let v = sort c (infer c true ty) in
           let p = if target==term then p else
             let z = fresh c.a a in
             let f = close c.a ~lambda:true [z] (replace c target z term) in
             Recursor.app c "congrArg" [u;v] [a;ty;l;r;f;p] in
           let rhs = replace c target r term in
           let g = rebuild rhs in
           let level = sort c (infer c true dom) in
           let proof = match t.node with
             | Pi _ -> Recursor.app c "forall_congr" [level] [dom;lam term;lam rhs;lam p]
             | _ -> Recursor.app c "funext" [level;v] [dom;lam ty;t;g;lam p] in
           let w,a,left,right = equality c (infer c true proof) in
           if not (defeq c left t && defeq c right g) then None else begin
             ignore (infer c true (replace c t (fresh c.a a) goal));
             Some (Rewrite (t,proof,w,a,t,g))
           end
       with Failure _ when c.fuel>0 -> None)
  | _ -> None

(* Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat.reduceBinPred. Restrict
   evaluation to literals. Use the actual decision procedure and require
   its result to compute by reflexivity, including for custom instances. *)
let numeric_predicate c ctx goal t f args =
  let literal t = match spine t with
    | {node=Nat _;_},[] | {node=Const ("Nat.zero",_);_},[] -> true
    | {node=Const ("OfNat.ofNat",_);_},[_;{node=Nat _;_};_] -> true
    | _ -> false in
  match f.node,args with
  | (Const (("Eq"|"Ne"),_),[{node=Const ("Nat",_);_};x;y]
    | Const (("LT.lt"|"LE.le"|"GT.gt"|"GE.ge"),_),[{node=Const ("Nat",_);_};_;x;y])
    when t.loose=0 && literal x && literal y ->
      (try
         let inst = Application.instance c ctx (mk c (App (const c "Decidable",t))) in
         let decision = Recursor.app c "Decidable.decide" [] [t;inst] in
         let b = whnf c decision in
         let suffix = match b.node with
           | Const ("Bool.true",_) -> "true"
           | Const ("Bool.false",_) -> "false"
           | _ -> fail "stuck decision" in
         let refl = Recursor.app c "Eq.refl" [Level.Succ Zero] [const c "Bool";b] in
         let h = Recursor.app c ("of_decide_eq_" ^ suffix) [] [t;inst;refl] in
         let p = Recursor.app c ("eq_" ^ suffix) [] [t;h] in
         try_rule c ctx ~context:goal ~root_only:true ~backward:false ~perm:false (Proof p) t
       with Failure _ when c.fuel>0 -> None)
  | _ -> None

(* A condition also occurs in its decision procedure and in the types
   of dependent branches. Rewrite the whole conditional using Lean's
   congruence lemma, which transports the proofs passed to the branches. *)
let conditional_step c ctx search goal t f args =
  match f.node,args with
  | Const ((("ite"|"dite") as op),us),[ty;p;inst;x;y] when t.loose=0 ->
      (match search p with
       | Some (Rewrite (target,h,_,_,_,q)) when same target p ->
           (try
              let dec = Application.instance c ctx (Recursor.app c "Decidable" [] [q]) in
              let proof = Recursor.app c (op ^ "_cond_congr") us [ty;p;q;inst;dec;x;y;h] in
              try_rule c ctx ~context:goal ~root_only:true ~backward:false ~perm:false (Proof proof) t
            with Failure _ when c.fuel>0 -> None)
       | _ -> None)
  | _ -> None

(* Search only the buckets of heads actually present. Try post-rules
   after the children and before unfolding the definition. Do not open
   a binder and then use its local in a proof outside its scope. *)
let indexed c ctx ~facts ~only ~search erased goal =
  (* An outer reduction can discard a large motive or continuation.
     Open binders only once the closed terms have stopped changing. *)
  let binders = ref [] in
  let seen = Ids.create 32 in
  let rec visit t =
    if Ids.mem seen t.id then None else begin
      Ids.add seen t.id ();
      tick c;
      let f,args = spine t in
      let rules = if not only && t.loose=0 then Simp_index.candidates c f args else [] in
      let phase post =
        List.find_map (fun (extra,(_,id,kind)) ->
          match kind with
          | Env.SimpTheorem k when k.post=post && not (List.mem k.origin erased) ->
              let d = lookup c id in
              (* Abstract just the matched prefix in the transport.
                 The original trailing arguments stay in its motive. *)
              let rec prefix x count = match x.node with
                | App (fn,_) when count>0 -> prefix fn (count-1)
                | _ -> x in
              let target = prefix t extra in
              try_rule ~facts c ctx ~context:goal ~root_only:true ~backward:false ~perm:k.perm (Lemma (d,[])) target
          | SimpUnfold when post && not (List.mem id erased) ->
              (match Equation.head c (lookup c id) t with
               | Some v when not (same v t) -> Some (Unfold (t,v))
               | _ -> None)
          | _ -> None) rules in
      match phase false with
      | Some _ as step -> step
      | None ->
          let children = match f.node with
            | Lam (a,b) | Pi (a,b) -> a::b::args
            | Let (a,v,b,_) -> a::v::b::args
            | Proj (_,_,x) -> x::args
            | _ -> args in
          match List.find_map visit children with
          | Some _ as step -> step
          | None ->
              let reduction = if t.loose<>0 then None else
                match f.node,args with
                | Lam _,_::_ -> Some (beta c.a f args)
                | Let (_,v,b,_),_ -> Some (apps c.a (inst c.a b v) args)
                | _ when only -> None
                | _ -> Equation.reduce_step c f args in
              match reduction with
              | Some v -> Some (Unfold (t,v))
              | None ->
                  match phase true with
                  | Some _ as step -> step
                  | None ->
                      let special = match f.node with
                        | Const (("ite"|"dite"),_) -> conditional_step c ctx search goal t f args
                        | _ when only -> None
                        | _ -> numeric_predicate c ctx goal t f args in
                      match special with
                      | Some _ as step -> step
                      | None ->
                          (match t.node with
                           | (Lam (_,b) | Pi (_,b)) when t.loose=0 && b.loose<>0 ->
                               binders := t::!binders
                           | _ -> ());
                          None
    end in
  match visit goal with
  | Some _ as step -> step
  | None -> List.find_map (pointwise c ~search goal) (List.rev !binders)

(* For a hypothesis the proof flows forward, whereas a simplified
   target consumes the proof of the new goal on the way back. *)
let simplify c ctx ~only ~resolve ~synth ids hyp goal finish =
  let defs = ref [] and lemmas = ref [] and erased = ref [] in
  let add ?(perm=false) backward rule = lemmas := (backward,perm,rule)::!lemmas in
  let global backward d = match d.Env.kind with
    | Definition _ ->
        if backward then fail "cannot reverse definition %s" d.name;
        defs := d::!defs
    | _ ->
        if backward then erased := d.name :: !erased;
        let perm = match Simp_index.equation d.ty with
          | Some (a,b) -> Simp_index.perm a b
          | None -> false in
        add ~perm backward (Lemma (d,[])) in
  let direct = ref [] in
  let local backward h =
    if Option.fold ~none:false ~some:((==) h) hyp then fail "cannot simplify a hypothesis with itself";
    (* Like a registered simp theorem, a local universally quantified
       fact rewrites its conclusion to True. Keep the telescope on the
       proof so matching can recover indices and their bound proofs. *)
    let ty = infer c true h in
    if backward || Option.is_some (Simp_index.equation (whnf c ty)) then add backward (Proof h)
    else
      let xs,result = Recursor.binders c ~reduce:false ty in
      if is_prop c result then
        match Env.find c.env "eq_true" with
        | Some _ ->
            let eq = Recursor.app c "eq_true" [] [result;apps c.a h xs] in
            add false (Proof (close c.a ~lambda:true xs eq))
        | None ->
            (* The axiom-free prelude lacks propositional extensionality.
               A matching fact still proves the entire target directly. *)
            direct := (h,xs,result)::!direct in
  List.iter (function
    | Parser.Erase id -> erased := resolve id :: !erased
    | AllHyps ->
        List.iter (fun (_,h) ->
          if not (Option.fold ~none:false ~some:((==) h) hyp) && Option.is_some (Simp_index.equation (whnf c (infer c false h)))
          then local false h) ctx
    | Use (backward,Ref (id,[])) ->
        (match List.assoc_opt id ctx with
         | Some h -> local backward h
         | None -> global backward (lookup c (resolve id)))
    | Use (backward,t) ->
        match synth t with
        | h ->
            ignore (infer c true h);
            if backward then Option.iter (fun name -> erased := name :: !erased)
              (Application.head_name h);
            local backward h
        | exception (Failure _ as ex) when c.fuel>0 ->
            let rec head args = function
              | Parser.Apply (f,x) -> head (x::args) f
              | Ref (id,[]) when not (List.mem_assoc id ctx) && args<>[] ->
                  let d = lookup c (resolve id) in
                  if backward then erased := d.name :: !erased;
                  add backward (partial_rule d synth args)
              | _ -> raise ex in
            head [] t) ids;
  if not only then List.iter (fun id ->
    if not (List.mem id !erased) then Option.iter (global false) (Env.find c.env id))
    ["Nat.zero_max";"Nat.max_self";"Nat.add_zero";"Nat.zero_add";"ite_self";"true_implies";
     "List.mem_finRange"];
  let facts = List.filter_map (function
    | false,_,Lemma (d,[]) when Simp_index.equation d.ty=None -> Some d
    | _ -> None) (List.rev !lemmas) in
  (* Exported environments can omit generated simp lemmas. A closed
     theorem without universe parameters can use the local fact path. *)
  List.iter (fun (d:Env.decl) ->
    if d.params=[] && d.line<c.decl.line then local false (const c d.name)) facts;
  let rules = List.rev !lemmas in
  let rec search goal =
    let attempt (backward,perm,rule) =
      try_rule ~facts c ctx ~context:goal ~root_only:false ~backward ~perm rule goal in
    match List.find_map attempt rules with
    | None when not only || rules<>[] -> indexed c ctx ~facts ~only ~search !erased goal
    | other -> other in
  let rec simplify depth hyp goal =
    if depth>256 then fail "simp exceeded rewrite limit";
    (* Rewrites may expose fresh calls to a listed definition. *)
    let goal = List.fold_right (fun d t -> equation c d ~all:true t) !defs goal in
    match search goal with
    | None ->
        let prove (h,xs,result) =
          try
            let values = Unify.solve c xs [] result goal in
            let proof = apps c.a h (List.map (Unify.get values) xs) in
            expect c proof goal; Some proof
          with Unify.Mismatch | Failure _ when c.fuel>0 -> None in
        (match if hyp=None then List.find_map prove !direct else None with
         | Some proof -> proof
         | None -> finish hyp goal)
    | Some (Unfold (target,v)) ->
        simplify (depth+1) hyp (replace c target v goal)
    | Some (Rewrite ((target,p,u,a,x,y) as step)) ->
        match hyp with
        | None -> transport c ~backward:false step goal (simplify (depth+1) None)
        | Some h ->
            let z = fresh c.a a in
            let e = fresh c.a (Recursor.app c "Eq" [u] [a;x;z]) in
            let motive = close c.a ~lambda:true [z;e] (replace c target z goal) in
            let value = Recursor.app c "Eq.rec" [Zero;u] [a;x;motive;h;y;p] in
            simplify (depth+1) (Some value) (replace c target y goal)
  in simplify 0 hyp goal

(* Iterate over nondependent proofs. Each changed hypothesis gets a
   fresh local whose let value is the forward transport of the old one.
   Leave dependent proofs intact so that no type loses its referent. *)
let simplify_context c ~only ~resolve ~synth ids ctx goal finish =
  let rec pass fuel ctx =
    if fuel=0 then fail "simp_all exceeded pass limit";
    let rec visit changed before = function
      | [] ->
          if changed then pass (fuel-1) (List.rev before) else finish (List.rev before)
      | ((name,h) as item)::after ->
          let skip () = visit changed (item::before) after in
          let ty = infer c false h in
          let depends (_,v) = Matcher.occurs h (infer c false v) in
          if not (is_prop c ty) || Matcher.occurs h goal ||
             List.exists depends before || List.exists depends after then skip ()
          else
            let ctx = List.rev_append before (item::after) in
            simplify c ctx ~only ~resolve ~synth ids (Some h) ty (fun value result ->
              if same ty result then skip () else
              let local = fresh c.a result in
              let body = visit true ((name,local)::before) after in
              mk c (Let (result,Option.get value,abstract c.a local body,false)))
    in visit false [] ctx
  in pass 64 ctx

let finish_simp c ctx goal =
  let rec close_goal ctx goal =
    tick c;
    match List.find_opt (fun (_,v) -> defeq c (infer c false v) goal) ctx with
    | Some (_,v) -> v
    | None when defeq c goal (const c "True") -> const c "True.intro"
    | None ->
        match spine goal with
        | {node=Const ("Or",_);_},[p;q] ->
            (match close_goal ctx p with
             | h -> Recursor.app c "Or.inl" [] [p;q;h]
             | exception Failure _ when c.fuel>0 ->
                 Recursor.app c "Or.inr" [] [p;q;close_goal ctx q])
        | {node=Const ("And",_);_},[p;q] ->
            Recursor.app c "And.intro" [] [p;q;close_goal ctx p;close_goal ctx q]
        | {node=Const ("Iff",_);_},[p;q] when defeq c p q ->
            let id t = mk c (Lam (t,mk c (Bound 0))) in
            Recursor.app c "Iff.intro" [] [p;q;id p;id q]
        | _ ->
        let u,ty,x,y = equality c goal in
        if defeq c x y then Recursor.app c "Eq.refl" [u] [ty;x]
        else
          let rev = Recursor.app c "Eq" [u] [ty;y;x] in
          match List.find_opt (fun (_,v) -> defeq c (infer c false v) rev) ctx with
          | Some (_,v) -> Recursor.app c "Eq.symm" [u] [ty;y;x;v]
          | None -> fail "simp left an unsolved goal" in
  try close_goal ctx goal with Failure _ when c.fuel>0 ->
    try split c ~branch:(fun _ h -> close_goal (("",h)::ctx)) None goal
    with Failure _ when c.fuel>0 -> fail "simp left an unsolved goal: %s" (show ~depth:8 goal)

(* Lean.Meta.subst. Revert the locals depending on the eliminated
   variable or equality. The motive binds the equality itself, so the
   reintroduced hypotheses can mention its reflexive instance. *)
let substitute c ctx proof ty goal continue =
  let u,a,x,y = equality c ty in
  let local t = match t.node with Local _ -> true | _ -> false in
  let locals = List.filter_map (fun (_,t) -> if local t then Some t else None) ctx
    |> List.sort_uniq (fun x y -> Int.compare x.top y.top) in
  let choose v rhs reverse =
    if not (local v) then None else
    let targets = if local proof then [v;proof] else [v] in
    let deps = Matcher.generalize ~fixed:[] ~targets locals in
    if List.exists (fun z -> Matcher.occurs z rhs) (targets @ deps) then None
    else Some (v,rhs,reverse,deps) in
  let v,rhs,reverse,deps = match choose x y true with
    | Some result -> result
    | None -> match choose y x false with
      | Some result -> result
      | None -> fail "rcases rfl requires a variable independent of its replacement" in
  let symm x y p = Recursor.app c "Eq.symm" [u] [a;x;y;p] in
  let z = fresh c.a a in
  let e = fresh c.a (Recursor.app c "Eq" [u] [a;rhs;z]) in
  let old_proof = if reverse then symm rhs z e else e in
  let target = close c.a ~lambda:false deps goal in
  let motive = close c.a ~lambda:true [z;e]
      (Matcher.replace c [v,z;proof,old_proof] target) in
  let refl = Recursor.app c "Eq.refl" [u] [a;rhs] in
  let fields,goal = Inductive.bind c (List.length deps) (beta c.a motive [rhs;refl]) in
  let subst = (v,rhs)::(proof,refl)::List.combine deps fields in
  let ctx = List.filter_map (fun (name,t) ->
    if t==proof || t==v then None else Some (name,Matcher.replace c subst t)) ctx in
  let base = close c.a ~lambda:true fields (continue ctx goal) in
  let eq = if reverse then symm x y proof else proof in
  let level = sort c (infer c true target) in
  let recursor = Recursor.app c "Eq.rec" [level;u] [a;rhs;motive;base;v;eq] in
  apps c.a recursor deps

(* Lean.Elab.Tactic.RCases.processConstructor and slean's process_constructor.
   The final explicit field absorbs surplus tuple patterns. A final
   constructor likewise absorbs alternatives, as in p ∨ q ∨ r. *)
let field_patterns c ctors pat ctor fields =
  let open Parser in
  let pats = match pat with RAlts ps -> ps | _ -> [pat] in
  let rec choose names ps = match names,ps with
    | [],_ -> fail "unknown alternative %s" ctor
    | _,[] -> RName "_"
    | [_],_::_::_ -> RAlts ps
    | n::ns,p::ps -> if n=ctor then p else choose ns ps in
  let explicit,ps = match choose ctors pats with
    | RTuple (e,ps) -> e,ps
    | p -> false,[p] in
  let d = lookup c ctor in
  let params = match d.kind with Constructor k -> k.params | _ -> assert false in
  let rec fill kinds xs ps = match xs with
    | [] -> []
    | _::rest ->
        let k,kinds = Env.next_binder kinds in
        if not explicit && k<>Explicit then RName "_"::fill kinds rest ps else
        match ps with
        | [] -> RName "_"::fill kinds rest []
        | _::_::_ when rest=[] -> [RTuple (explicit,ps)]
        | p::ps -> p::fill kinds rest ps in
  fill (List.drop params d.binders) fields ps

let rcases ~scope ~fixed c ~ctx ~call ~annotation:annotate ~leaf value patterns goals goal =
  let open Parser in
  let pending = ref goals in
  let finish ctx call goal =
    let body = match !pending with
      | Each body -> body
      | Scripts (body::rest) -> pending := Scripts rest; body
      | Scripts [] -> fail "missing proof after destructuring" in
    leaf ctx call goal body in
  (* Keep unvisited fields in the local context. Splitting an earlier
     field or substituting an equality can change their types. *)
  let rec destruct ctx call goal bound x pat next =
    tick c;
    match pat with
    | RTyped (p,ty) ->
        expect c x (annotate ctx ty);
        destruct ctx call goal bound x p next
    | RName "rfl" ->
        substitute c ctx x (infer c true x) goal (fun ctx goal -> next ctx call goal bound)
    | RClear ->
        let locals = List.rev_map snd ctx in
        let removed = x::Matcher.generalize ~fixed:[] ~targets:[x] locals in
        if List.exists (fun y -> Matcher.occurs y goal) removed then
          fail "cannot clear a variable used in the goal";
        next (List.filter (fun (_,t) -> not (Matcher.member t removed)) ctx) call goal bound
    | RName "_" -> next (("$case",x)::ctx) call goal bound
    | RName name ->
        if List.mem name bound then fail "duplicate pattern variable %s" name;
        let ctx = if Application.class_type c.env (infer c true x)
          then ("$instance",x)::ctx else ctx in
        next ((name,x)::ctx) call goal (name::bound)
    | RTuple _ | RAlts _ ->
        let _,_,_,ctors,_ = Matcher.family c x in
        let ctx = List.filter (fun (_,v) -> v!=x) ctx in
        Matcher.cases ~scope ~fixed c ~ctx ~call ~expected:goal x
          (fun ctx call goal ctor fields ->
            let ps = field_patterns c ctors pat ctor fields in
            let ids = List.map (fun t -> "$field" ^ string_of_int t.id) fields in
            let ctx = List.fold_left2 (fun ctx id v -> (id,v)::ctx) ctx ids fields in
            let rec visit ids ps ctx call goal bound = match ids,ps with
              | [],[] -> next ctx call goal bound
              | id::ids,p::ps ->
                  let rest = visit ids ps in
                  (match List.assoc_opt id ctx with
                   | Some v -> destruct (List.remove_assoc id ctx) call goal bound v p rest
                   | None -> rest ctx call goal bound)
              | _ -> assert false in
            visit ids ps ctx call goal bound) in
  let rec intro ps ctx call goal bound = match ps with
    | [] -> finish ctx call goal
    | p::ps ->
        let dom,body = pi c goal in
        let x = fresh c.a (Recursor.domain dom) in
        let proof = destruct ctx call (inst c.a body x) bound x p (intro ps) in
        mk c (Lam (dom,abstract c.a x proof)) in
  let proof = match value,patterns with
    | None,_ -> intro patterns ctx call goal []
    | Some v,[p] -> destruct ctx call goal [] v p (intro [])
    | _ -> fail "expected one destructuring pattern" in
  (match !pending with Scripts (_::_) -> fail "extra proof after destructuring" | _ -> ());
  proof
