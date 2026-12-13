(* Lean src/kernel/environment.cpp. One checker and scratch arena per job. *)
open Env
open Term
open Type_checker

let check_decl ~required ~fuel env d =
  Primitive.check required d;
  let c = checker ~fuel env d in
  let u = sort c (infer c true d.ty) in
  match d.kind with
  | Theorem v ->
      if not (Level.equal u Zero) then fail "theorem must have type Prop";
      expect c v d.ty
  | Definition (_,v) | Opaque v -> expect c v d.ty
  | Inductive _ | Recursor _ | Constructor _ -> Inductive.check c d
  | Quotient -> Quotient.check c d
  | Axiom -> ()

let check ~fuel env d =
  check_decl ~required:(Primitive.required env) ~fuel env d

let verdict ~required ~fuel env d =
  try check_decl ~required ~fuel env d; None with
  | Failure msg | Invalid_argument msg -> Some (d,msg)
  | Stack_overflow -> Some (d,"kernel stack exhausted")
  | Not_found -> Some (d,"invalid substitution")

let run ~jobs ~fuel env =
  let required = Primitive.required env in
  Parallel.init ~jobs ~grain:1 (Iarray.length env.decls) (fun i ->
    verdict ~required ~fuel env (Iarray.get env.decls i))

(* Evaluate a closed application in the same, fully checked environment. *)
let evaluate ~fuel env name args =
  let d = match Names.find_opt name env.names with
    | None -> fail "unknown declaration %s" name | Some d -> d in
  let c = checker ~fuel env { d with line = max_int; params = [] } in
  let e = apps c.a (const c name) (List.map (fun s ->
    let n = Z.of_string s in
    if Z.sign n < 0 then fail "expected a Nat argument";
    nat c n) args)
  in
  ignore (infer c true e);
  whnf c e |> show ~depth:12
