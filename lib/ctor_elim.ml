(* Lean.Meta.Constructions.CtorElim, Lean.Meta.NatTable and
   slean-meta-match/src/constructions/ctor_elim.rs. Specializing a
   constructor should not require another full set of cases. *)
open Term
open Env
open Type_checker

let rec reassociate = function
  | Level.Max (Level.Max (a,b),c) -> reassociate (Level.Max (a,Level.Max (b,c)))
  | Max (a,b) -> Level.Max (a,reassociate b)
  | u -> u

let generate c add params (f:Recursor.family) cases =
  let a = c.a and ps = f.arguments and us = f.levels in
  let app = Recursor.app c and var = fresh a in
  let lam = close a ~lambda:true and pi = close a ~lambda:false in
  let owner = f.owner and v = Level.Param (List.hd params) in
  let levels = v::us and one = Level.Succ Level.Zero in
  let nat_ty = const c "Nat" and num i = nat c (Z.of_int i) in
  let eq x y = app "Eq" [one] [nat_ty;x;y] in
  let last = f.indices @ [f.major] in
  let motive = var (pi last (mk c (Sort v))) in
  let result = apps a motive last in
  let index = var nat_ty in
  let tag = app (owner.name ^ ".ctorIdx") us (ps @ last) in
  let type_name = owner.name ^ ".ctorElimType" in
  let elim = owner.name ^ ".ctorElim" in
  let n = List.length ps and m = List.length f.indices in
  let prefix = ps @ [motive] in
  let implicit = inferred_parameters n owner.binders @ [Implicit] in
  let labels = List.take n owner.labels @ ["motive"] in
  let major = List.drop n owner.labels @ ["t"] in
  let define name binders labels args result body =
    add {name;params;labels;binders;line=owner.line;domains=[];body_binders=[];synth_order=[];ty=pi args result;
         kind=Definition (max_int,lam args body)} in
  (* The alternative types live in different sorts. PULift packages
     each one into a common sort even when motive returns Prop. *)
  let rows = Array.of_list cases |> Array.mapi (fun i (k:Recursor.case) ->
    let intro = app k.ctor us (ps @ k.fields) in
    let ty = pi k.fields (apps a motive (k.result_indices @ [intro])) in
    k,num i,ty,sort c (infer c false ty)) in
  let max = Array.fold_left (fun acc (_,_,_,u) -> Level.maximum acc u) Level.Zero rows
    |> Level.normalize |> reassociate in
  let w = Level.maximum max one |> Level.normalize |> reassociate in
  let common = mk c (Sort w) in
  let rec table lo hi =
    if hi=lo+1 then
      let _,_,ty,u = rows.(lo) in app "PULift" [max;u] [ty]
    else
      let mid = (lo+hi)/2 in
      let test = app "Nat.ble" [] [index;num (mid-1)] in
      app "cond" [Level.Succ w] [common;test;table lo mid;table mid hi] in
  define type_name implicit (labels @ ["ctorIdx"]) (prefix @ [index]) common
    (table 0 (Array.length rows));
  let family = app type_name levels prefix in
  let h = var (eq index tag) and branch = var (mk c (App (family,index))) in
  let motive' = lam last (pi [h] result) in
  let alts = Array.map (fun ((k:Recursor.case),i,ty,u) ->
    let h = var (eq index i) in
    let cast = app "Eq.ndrec" [w;one] [nat_ty;index;family;branch;i;h] in
    let down = app "PULift.down" [max;u] [ty;cast] in
    lam (k.fields @ [h]) (apps a down k.fields)) rows in
  let body = app (owner.name ^ ".casesOn") levels
      (ps @ [motive'] @ last @ Array.to_list alts @ [h]) in
  define elim (implicit @ cons Explicit (hidden m))
    (labels @ ["ctorIdx"] @ major @ ["h";"k"])
    (prefix @ [index] @ last @ [h;branch]) result body;
  Array.iter (fun ((k:Recursor.case),i,ty,u) ->
    let h = var (eq tag i) and alt = var ty in
    let symm = app "Eq.symm" [one] [nat_ty;tag;i;h] in
    let up = app "PULift.up" [max;u] [ty;alt] in
    let body = app elim levels (prefix @ [i] @ last @ [symm;up]) in
    let short = List.hd (List.rev (String.split_on_char '.' k.ctor)) in
    define (k.ctor ^ ".elim") (implicit @ hidden m)
      (labels @ major @ ["h";short]) (prefix @ last @ [h;alt]) result body) rows
