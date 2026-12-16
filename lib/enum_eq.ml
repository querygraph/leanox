(* Lean.Elab.Deriving.DecEq.mkDecEqEnum. A checked left inverse of
   ctorIdx replaces the quadratic matrix of constructor pairs. *)
open Env
open Term
open Type_checker

let generate c header owner us u ty ctors =
  let a = c.a and app = Recursor.app c in
  let lam = close a ~lambda:true and pi = close a ~lambda:false in
  let one = Level.Succ Zero and zero = Level.Zero in
  let nat = const c "Nat" in
  let decl offset name args target kind =
    {header with name;line=header.line+offset;ty=pi args target;kind;
                 labels=[];binders=[];domains=[];body_binders=[];synth_order=[]} in
  let theorem offset name args target proof =
    decl offset name args target (Theorem (lam args proof)) in
  let eq x y = app "Eq" [u] [ty;x;y] in
  let tag = app (owner ^ ".ctorIdx") us [] in
  let index x = apps a tag [x] in
  let n = fresh a nat and x = fresh a ty and y = fresh a ty in
  let values = Array.of_list (List.map (fun id -> app id us []) ctors) in
  let table = Nat_table.build c u ty n values Fun.id in
  let of_nat = decl 0 (owner ^ ".ofNat") [n] ty (Definition (max_int,lam [n] table)) in
  let decode = app of_nat.name us [] in
  let roundtrip v = apps a decode [index v] in
  let goal = eq (roundtrip x) x in
  let branches = Array.to_list (Array.map (fun v -> app "Eq.refl" [u] [ty;v]) values) in
  let inverse = theorem 1 (owner ^ ".ofNat_ctorIdx") [x] goal
      (app (owner ^ ".casesOn") (zero::us) (lam [x] goal :: x :: branches)) in
  let same = eq x y and i = index x and j = index y in
  let tags = app "Eq" [one] [nat;i;j] in
  let h = fresh a tags and hn = fresh a (app "Not" [] [tags]) and e = fresh a same in
  (* x = decode (tag x) = decode (tag y) = y *)
  let dx = roundtrip x and dy = roundtrip y in
  let left = app "Eq.symm" [u] [ty;dx;x;app inverse.name us [x]] in
  let middle = app "congrArg" [one;u] [nat;ty;i;j;decode;h] in
  let xy = app "Eq.trans" [u] [ty;x;dx;dy;left;middle] in
  let yes = theorem 2 (header.name ^ "._proof_1") [x;y;h] same
      (app "Eq.trans" [u] [ty;x;dy;y;xy;app inverse.name us [y]]) in
  let no = theorem 3 (header.name ^ "._proof_2") [x;y;hn;e] (const c "False")
      (apps a hn [app "congrArg" [u;one] [ty;nat;x;y;tag;e]]) in
  let positive = app "Decidable.isTrue" [] [same;app yes.name us [x;y;h]] in
  let negative = app "Decidable.isFalse" [] [same;lam [e] (app no.name us [x;y;hn;e])] in
  let body = app "dite" [one] [app "Decidable" [] [same];tags;
    app "instDecidableEqNat" [] [i;j];lam [h] positive;lam [hn] negative] in
  let instance = decl 4 header.name [] (app "DecidableEq" [u] [ty])
      (Definition (1,lam [x;y] body)) in
  [of_nat;inverse;yes;no;instance]
