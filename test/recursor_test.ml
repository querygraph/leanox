(* Check rfl on two separately allocated recursor applications. The
   generated CommSolver proofs have less sharing than stock Lean's. *)
open Leanox
open Env
open Term

let () =
  let base = Export.prelude () in
  let a = { (arena ~shared:true) with next = base.last_id } in
  let mk = make a in
  let nat = mk (Const ("Nat", [])) in
  let lam t = mk (Lam (nat, t)) in
  let app name = apps a (mk (Const (name, [Succ Zero]))) in
  let iterate n step =
    app "Nat.rec" [lam nat; mk (Nat Z.zero); lam (lam (step (mk (Bound 0))));
                   mk (Nat (Z.of_int n))] in
  let succ t = mk (App (mk (Const ("Nat.succ", [])), t)) in
  let equality name n step =
    let lhs = iterate n succ and rhs = iterate n step in
    let ty = app "Eq" [nat; lhs; rhs] in
    let d = signature ~name ~line:max_int ~params:[] ty in
    { d with kind = Theorem (app "Eq.refl" [nat; lhs]) } in
  let tests = [
    equality "copies" 1_000_000 succ;
    equality "unused" 0 Fun.id;
    equality "different" 1 Fun.id
  ] in
  let env = of_list ~last_id:a.next (Iarray.to_list base.decls @ tests) in
  let store = Store.of_env env in
  let w = Nbe.create store in
  let check name = Nbe.check w ~fuel:1000 (Hashtbl.find store.ids name) in
  check "copies";
  check "unused";
  match check "different" with
  | exception Failure msg when msg = "type mismatch for different" -> ()
  | () -> failwith "different recursor results accepted"
