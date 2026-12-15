(* Lean 4.36 environment.cpp. An ordinary declaration checks its body
   in the original environment. Unsafe definitions and mutual blocks
   first check all signatures, then their bodies in a private extension.
   Only a successful result publishes that extension. *)
open Ir_value
open Ir_kernel_env

(* Init.System.CancelToken sets its Boolean reference after resolving
   the promise. Read that same flag at the start of kernel checking.
   Name and header errors precede interruption. *)
type checking = Unchecked | Checked | Cancellable of value

let checked token =
  if is_num token then Checked
  else Cancellable (field_of (field_of token 0) 1)

let check_interrupt = function
  | Cancellable flag when to_bool (ref_get flag) -> Error.interrupted ()
  | _ -> ()

let insert (ctx:context) env ci =
  ctx.call "_private.Lean.Environment.0.Lean.Kernel.Environment.add" [env;ci]

let fresh (ctx:context) env n =
  if not (is_num (ctx.call "Lean.Kernel.Environment.find?" [env;n])) then
    Error.already_declared env n

let check_names ctx env infos =
  List.iter (fun ci ->
    let cv = D.constant_val () (D.header () ci) in
    fresh ctx env (D.ident cv)) infos

let open_term e =
  if Ir_expr.has_mvar e then Some Error.decl_has_mvars
  else if Ir_expr.has_fvar e then Some Error.decl_has_fvars
  else None

let closed env name e =
  match open_term e with
  | None -> ()
  | Some report -> report env name e

let empty (ctx:context) = ctx.call "Lean.LocalContext.mkEmpty" [unit]

(* Replay a rejection with syntax. A replay can only refine the error,
   never change the verdict of the original check. *)
let diagnose ctx env safety params term error =
  (try ignore (Ir_kernel_query.evaluate ~params ctx env safety (empty ctx) (Check term))
   with Failure _ -> ());
  raise error

let check_signature ctx env check safety before h cv #(name,params) =
  let n = D.ident cv and ty = D.type_expr cv in
  fresh ctx env n;
  D.check_params params;
  closed env n ty;
  check_interrupt check;
  let d = Env.signature ~name ~params ~line:1 (D.expr (here ()) ty) in
  let checker = Type_checker.checker ~fuel:max_int before d in
  (try Kernel.check_signature ~theorem:(h.D.tag = 2) checker with
   | Kernel.Invalid (Kernel.Not_type _) -> Error.type_expected env (empty ctx) ty
   | Kernel.Invalid Not_prop -> Error.thm_type_is_not_prop env n ty
   | Failure _ as error -> diagnose ctx env safety params ty error);
  checker

let check_body ctx env safety required decl h checker kind =
  let d = checker.Type_checker.decl in
  Primitive.check_kind required d kind;
  match kind with
  | Env.Axiom -> ()
  | Definition (_,v) | Theorem v | Opaque v ->
      (try Kernel.check_value checker v with
       | Failure _ as error -> diagnose ctx env safety d.params (D.value_expr h) error
       | Kernel.Invalid (Kernel.Mismatch _) ->
           (* Only the diagnostic needs the original binder names, annotations
              and binder kinds. Replay inference with the query's syntax table. *)
           let actual = Ir_kernel_query.evaluate ~params:d.params ctx env safety
               (empty ctx) (Check (D.value_expr h)) in
           Error.decl_type_mismatch env decl actual)
  | _ -> assert false

let invalid reason = fail "invalid mutual definition, %s" reason

let recursive ctx env check required decl infos safety =
  let before = env_of ctx env safety in
  let seen = Hashtbl.create 8 in
  let check_header acc ci =
    let h = D.header () ci in
    if h.safety <> safety then invalid "declarations must have the same safety annotation";
    let cv = D.constant_val () h in
    let #(name,params) = D.identity (here ()) cv in
    (match acc with
     | (_,prev)::_ when prev.Env.params <> params ->
         invalid "declarations must have the same universe level parameters"
     | _ -> ());
    if Hashtbl.mem seen name then
      fail "invalid mutual definition, duplicate declaration name '%s'" name;
    Hashtbl.add seen name ();
    let checker = check_signature ctx env check safety before h cv #(name,params) in
    (h,checker.decl)::acc in
  let headers = List.rev (List.fold_left check_header [] infos) in
  let extended = List.fold_left (insert ctx) env infos in
  (* A body can refer to a later member whose body is still open. Its
     checked signature is available, and the error belongs at that
     member's turn. Never decode an open expression as a closed term. *)
  let bind names (h,d) =
    let kind = match open_term (D.value_expr h) with
      | None -> D.kind (here ()) h d.Env.name
      | Some _ -> Env.Axiom in
    Env.Names.add d.name {d with line=0;kind} names in
  let names = List.fold_left bind Env.Names.empty headers in
  let after = {(env_of ctx extended safety) with names} in
  List.iter (fun (h,d) ->
    closed extended (D.ident (D.constant_val () h)) (D.value_expr h);
    let checker = Type_checker.checker ~fuel:max_int after d in
    check_body ctx extended safety required decl h checker (Env.Names.find d.name names).kind) headers;
  extended

let add ctx env ~check ~required decl infos =
  match infos with
  | [] -> fail "invalid empty mutual definition"
  | ci::_ ->
      let h = D.header () ci in
      match tag decl,h.safety,check with
      | 5,D.Safe,_ -> invalid "declaration is not tagged as unsafe/partial"
      | _,_,Unchecked ->
          check_names ctx env infos;
          List.fold_left (insert ctx) env infos
      | 5,_,_ | 1,D.Unsafe,_ -> recursive ctx env check (required ()) decl infos h.safety
      | _ ->
          (* A standalone partial definition and an opaque check as safe. *)
          let safety = if h.tag = 0 then h.safety else D.Safe in
          let cv = D.constant_val () h in
          let before = env_of ctx env safety in
          let checker = check_signature ctx env check safety before h cv (D.identity (here ()) cv) in
          if h.tag <> 0 then closed env (D.ident cv) (D.value_expr h);
          check_body ctx env safety (required ()) decl h checker (D.kind (here ()) h checker.decl.name);
          insert ctx env ci
