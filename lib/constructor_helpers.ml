(* Nonrecursive, nonindexed families share one parameter telescope.
   Each constructor contributes a recursor branch and its size theorem. *)
open Env
open Term
open Type_checker

type family = {
  c : checker; owner : decl; us : Level.t list;
  ps : Term.t list; ty : Term.t; u : Level.t;
}

let one = Level.Succ Zero
let instance_name name = name ^ "._sizeOf_inst"
let instance owner ds =
  let name = instance_name owner in
  List.find_opt (fun d -> d.name=name) ds

let helper r offset name binders args result kind =
  {name;params=r.owner.params;binders;labels=[];domains=[];body_binders=[];
   synth_order=[];line=r.c.decl.line+offset;kind;
   ty=close r.c.a ~lambda:false args result}

(* Projection congruence eliminates constructor equality. The reverse
   implication changes one field at a time, using proof irrelevance for
   proposition-valued fields. *)
let injectivity ({c;us;ps;ty;u;_} as r) ctor xs =
  let a = c.a and app = Recursor.app c in
  let lam = close a ~lambda:true in
  let ys = List.map (fun x -> fresh a (local_type x)) xs in
  let build fields = app ctor.name us (ps @ fields) in
  let lhs = build xs and rhs = build ys in
  let eq = app "Eq" [u] [ty;lhs;rhs] in
  let h = fresh a eq and z = fresh a ty in
  let rec fields i rev xs ys = match xs,ys with
    | [],[] -> None
    | x::xs,y::ys ->
        let rest = fields (i+1) (y::rev) xs ys in
        let t = local_type x in
        if is_prop c t then rest else
        let v = Level.normalize (sort c (infer c true t)) in
        let p = app "Eq" [v] [t;x;y] in
        let proj = lam [z] (mk c (Proj (r.owner.name,i,z))) in
        let proof = app "congrArg" [u;v] [ty;t;lhs;rhs;proj;h] in
        let replace x = build (List.rev_append rev (x::xs)) in
        let lift e = app "congrArg" [v;u] [t;ty;x;y;lam [x] (replace x);e] in
        let back = match rest with
          | None -> lift
          | Some (q,_,next) -> fun both ->
              let first = lift (app "And.left" [] [p;q;both]) in
              let later = next (app "And.right" [] [p;q;both]) in
              app "Eq.trans" [u] [ty;replace x;replace y;rhs;first;later] in
        (match rest with
         | None -> Some (p,proof,back)
         | Some (q,tail,_) ->
             Some (app "And" [] [p;q],app "And.intro" [] [p;q;proof;tail],back))
    | _ -> assert false in
  match fields 0 [] xs ys with
  | None -> []
  | Some (p,proof,back) ->
      let args = ps @ xs @ ys in
      let forward = lam [h] proof in
      let k = fresh a p in
      let iff = app "Iff.intro" [] [eq;p;forward;lam [k] (back k)] in
      let ext = app "propext" [] [eq;p;iff] in
      [helper r 0 (ctor.name ^ ".inj") (hidden (List.length args)) (args @ [h]) p
         (Theorem (lam args forward));
       helper r 0 (ctor.name ^ ".injEq") (hidden (List.length ps)) args
         (app "Eq" [one] [mk c (Sort Zero);eq;p]) (Theorem (lam args ext))]

(* Lean.Meta.SizeOf counts one constructor and the size of each data
   field. Type parameters get local dictionaries before field synthesis. *)
let sizes ({c;owner;us;ps;ty;u} as r) constructors =
  let a = c.a and app = Recursor.app c in
  let lam = close a ~lambda:true in
  let size u t = app "SizeOf" [u] [t] in
  let dicts = List.filter_map (fun p ->
    let indices,result = Recursor.binders c ~reduce:true (local_type p) in
    match result.node with
    | Sort v ->
        let goal = size v (apps a p indices) in
        Some (fresh a (close a ~lambda:false indices goal))
    | _ -> None) ps in
  let ctx = List.map (fun d -> "$instance",d) dicts in
  let args = ps @ dicts in
  let binders ks = List.fold_right Env.cons ks (List.map (fun _ -> Instance) dicts) in
  let implicit = binders (hidden (List.length ps)) in
  let nat = const c "Nat" in
  let n = mk c (Nat Z.one) in
  let start = app "OfNat.ofNat" [Zero] [nat;n;app "instOfNatNat" [] [n]] in
  let add = app "instHAdd" [Zero] [nat;const c "instAddNat"] in
  let rec ignored t = match (whnf c t).node with
    | Pi ({node=Const ("Unit",_);_},b) when b.loose=0 -> ignored b
    | Pi _ -> true
    | _ -> false in
  let field_size acc x =
    let t = local_type x in
    if ignored t then acc else
    let v = Level.normalize (sort c (infer c true t)) in
    let inst = Application.instance c ctx (size v t) in
    let field = app "SizeOf.sizeOf" [v] [t;inst;x] in
    app "HAdd.hAdd" [Zero;Zero;Zero] [nat;nat;nat;add;acc;field] in
  let cases = List.map (fun (ctor,xs) ->
    ctor,xs,List.fold_left field_size start xs) constructors in
  let minors = List.map (fun (_,xs,sum) -> lam xs sum) cases in
  let z = fresh a ty in
  let body = app (owner.name ^ ".rec") (one::us) (ps @ [lam [z] nat] @ minors @ [z]) in
  let fn = helper r 0 (owner.name ^ "._sizeOf_1") implicit (args @ [z]) nat
      (Definition (1,lam (args @ [z]) body)) in
  let method_ = lam [z] (app fn.name us (args @ [z])) in
  let value = lam args (app "SizeOf.mk" [u] [ty;method_]) in
  let params = List.map (function Instance -> Implicit | k -> k) owner.binders in
  let params = params @ List.init (List.length ps - List.length params) (fun _ -> Explicit) in
  let inst = helper r 1 (instance_name owner.name) (binders params) args
      (size u ty) (Definition (max_int,value)) in
  let inst = {inst with synth_order=Class_info.order c.env inst} in
  let spec i (ctor,xs,sum) =
    let lhs = app "SizeOf.sizeOf" [u] [ty;app inst.name us args;app ctor.name us (ps @ xs)] in
    helper r (2+i) (ctor.name ^ ".sizeOf_spec") implicit (args @ xs)
      (app "Eq" [one] [nat;lhs;sum])
      (Theorem (lam (args @ xs) (app "Eq.refl" [one] [nat;sum]))) in
  fn :: inst :: List.mapi spec cases

let generate ~fuel ~line ~record a env owner ctors =
  let c = {(checker ~fuel env {owner with line;kind=Axiom}) with a} in
  let us = List.map (fun p -> Level.Param p) owner.params in
  let ps,_ = Recursor.binders c ~reduce:false owner.ty in
  let ty = Recursor.app c owner.name us ps in
  let u = sort c (infer c true ty) in
  if Level.zero u then [] else
  let r = {c;owner;us;ps;ty;u} in
  let constructors = List.map (fun ctor ->
    let xs,_ = Recursor.binders c ~reduce:false (Recursor.specialize_params c ctor us ps) in
    ctor,xs) ctors in
  let inj = match constructors with
    | [ctor,xs] when record && Env.find env "propext"<>None ->
        let independent x = not (List.exists (fun y -> Matcher.occurs y (local_type x)) xs) in
        if List.for_all independent xs then injectivity r ctor xs else []
    | _ -> [] in
  if Env.find env "SizeOf"=None then inj else inj @ sizes r constructors
