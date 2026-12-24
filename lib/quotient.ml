(* Lean src/kernel/quot.cpp, slean-kernel/src/decl.rs.
   Build the primitive signatures in a fresh local context. A syntactic
   comparison is intentional: an arbitrary reducible alias is insufficient. *)
open Term
open Env
open Type_checker

let check c d =
  let bind dom f =
    let x = fresh c.a dom in
    mk c (Pi (dom,abstract c.a x (f x)))
  in
  let arrow a b = bind a (fun _ -> b) in
  let constant s u = mk c (Const (s,[u])) in
  let sort u = mk c (Sort u) in
  let prop = sort Zero in
  let app = apps c.a in
  let relation a = arrow a (arrow a prop) in
  let verify d expected =
    if not (same d.ty expected) then fail "unexpected primitive signature: %s" d.name
  in
  let eq = lookup c "Eq" in
  (match eq.kind,eq.params with
   | Inductive {ctors=[ctor];_},[p] ->
       verify eq (bind (sort (Param p)) relation);
       let refl = lookup c ctor in
       (match refl.params with
        | [p] ->
            let u = Level.Param p in
            verify refl (bind (sort u) (fun a -> bind a (fun x ->
              app (constant "Eq" u) [a;x;x])))
        | _ -> fail "unexpected universe arity of reflexivity")
   | _ -> fail "Quot requires equality");
  let require name = match (lookup c name).kind with
    | Quotient -> () | _ -> fail "expected quotient primitive %s" name
  in
  let u,vs = match d.params with
    | p::ps -> Level.Param p,ps
    | [] -> fail "missing quotient universe"
  in
  verify d (bind (sort u) (fun a -> bind (relation a) (fun r ->
    let q = app (constant "Quot" u) [a;r] in
    match d.name,vs with
    | "Quot",[] -> sort (Edition.quotient_level c.env.edition u)
    | "Quot.mk",[] -> require "Quot"; arrow a q
    | "Quot.ind",[] ->
        require "Quot"; require "Quot.mk";
        bind (arrow q prop) (fun pred ->
          let step = bind a (fun x -> app pred [app (constant "Quot.mk" u) [a;r;x]]) in
          arrow step (bind q (fun x -> app pred [x])))
    | "Quot.lift",[v] ->
        require "Quot"; require "Quot.mk";
        let v = Level.Param v in
        bind (sort v) (fun b -> bind (arrow a b) (fun f ->
          let respects = bind a (fun x -> bind a (fun y ->
            arrow (app r [x;y]) (app (constant "Eq" v) [b;app f [x];app f [y]]))) in
          arrow respects (arrow q b)))
    | _ -> fail "unexpected quotient name or universe arity")))
