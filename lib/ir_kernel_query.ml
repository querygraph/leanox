(* Read-only Lean.Kernel queries. Keep presentation data local to one
   call. Only the inputs and results cross the IR boundary. Reduction,
   conversion and type checking all use the ordinary proof checker. *)
open Ir_value
open Ir_kernel_env
open Term

type 'a query = Check of 'a | Whnf of 'a | IsDefEq of 'a * 'a

let map f = function
  | Check a -> Check (f a)
  | Whnf a -> Whnf (f a)
  | IsDefEq (a,b) -> IsDefEq (f a,f b)

let source table t =
  match Ids.find_opt table t.id with
  | Some p -> p
  | None -> fail "missing query syntax for %s" (show t)

(* Rebuild Lean's cached hashes and flags with the standard constructors.
   A shared result subterm is built only once. *)
let encode (ctx:context) name binders fvars root =
  let call = ctx.call in
  let rec level = function
    | Level.Zero -> call "Lean.levelZero" []
    | Param n -> call "Lean.mkLevelParam" [name n]
    | Succ u -> call "Lean.mkLevelSucc" [level u]
    | Max (u,v) -> call "Lean.mkLevelMax" [level u;level v]
    | Imax (u,v) -> call "Lean.mkLevelIMax" [level u;level v] in
  let memo = Ids.create 32 in
  let rec expr e =
    match Ids.find_opt memo e.id with
    | Some v -> v
    | None ->
        let v = build e in
        Ids.add memo e.id v; v
  and build e =
    match e.node with
    | Bound i -> call "Lean.mkBVar" [of_int i]
    | Local _ -> call "Lean.mkFVar" [source fvars e]
    | Sort u -> call "Lean.mkSort" [level u]
    | Const (s,us) -> call "Lean.mkConst" [name s;to_list (List.map level us)]
    | App (f,x) -> call "Lean.mkAppEx" [expr f;expr x]
    | Pi (d,b) -> Ir_expr.binding ctx ~lambda:false (source binders e) (expr d) (expr b)
    | Lam (d,b) -> Ir_expr.binding ctx ~lambda:true (source binders e) (expr d) (expr b)
    | Let (d,v,b) -> Ir_expr.rebuild ctx (source binders e) [expr d;expr v;expr b]
    | Nat n -> call "Lean.mkLitEx" [obj 0 [|of_z n|]]
    | Str s -> call "Lean.mkLitEx" [obj 1 [|of_string s|]]
    | Proj (s,i,x) -> call "Lean.mkProjEx" [name s;of_int i;expr x] in
  expr root

(* Distinct Expr objects can denote the same free variable. Resolve by
   FVarId and follow only the reachable part of the local context. *)
let locals (ctx:context) lctx fvars defs =
  let found = Hashtbl.create 16 in
  fun (d:D.decoder) id ->
    let n = D.name d.names id in
    match Hashtbl.find_opt found n with
    | Some (Some x) -> x
    | Some None -> fail "cyclic local declaration %s" n
    | None ->
        Hashtbl.add found n None;
        let decl = match to_option (ctx.call "Lean.LocalContext.find?" [lctx;id]) with
          | Some v -> v
          | None -> fail "unknown free variable %s" n in
        let x = fresh d.arena (D.expr d (field_of decl 3)) in
        (* Kernel reduction can unfold even a nondependent let. *)
        Option.iter (fun v -> Ids.add defs x.id (D.expr d v))
          (to_option (ctx.call "Lean.LocalDecl.value?" [decl;of_bool true]));
        Ids.add fvars x.id id;
        Hashtbl.replace found n (Some x);
        x

let run (ctx:context) env lctx query = except (fun () ->
  let arena = arena ~shared:true in
  let names = Hashtbl.create 64 in
  let lookup = Hashtbl.find_opt names in
  let names : D.names = {ctx=();table=Ids.create 64;on_name=Hashtbl.replace names} in
  let binders = Ids.create 32 and fvars = Ids.create 16 and defs = Ids.create 16 in
  let on_binder t source = Ids.add binders t.id source in
  let inherit_binder old t = on_binder t (source binders old) in
  let local = locals ctx lctx fvars defs in
  let d = D.decoder ~local ~on_binder ~label:"kernel query" names arena in
  let closed = D.decoder ~on_binder ~label:"kernel constant" names arena in
  let kenv = ctx.call "Lean.Environment.toKernelEnv" [env] in
  let env = env_of ~decode:(decode_with closed) ~names:lookup ctx kenv D.Safe [] in
  let query = map (D.expr d) query in
  let a = match query with Check a | Whnf a | IsDefEq (a,_) -> a in
  (* Standalone expressions can use free universe parameters. Constants
     in the environment have their own scope and their own level table. *)
  let params = Ids.fold (fun _ u acc ->
    match u with Level.Param n -> n::acc | _ -> acc) d.levels [] in
  let decl : Env.decl = {name="";line=1;kind=Axiom;ty=a;params;
    binders=[];labels=[];domains=[];body_binders=[];synth_order=[]} in
  let c = Type_checker.checker ~fuel:max_int env decl in
  let c = {c with a={c.a with locals=arena.locals;inherit_binder=Some inherit_binder};
                  local_defs=Some defs} in
  let result = encode ctx (lean_name ctx lookup) binders fvars in
  match query with
  | Check a -> result (Type_checker.infer c true a)
  | Whnf a -> result (Type_checker.whnf c a)
  | IsDefEq (a,b) -> of_bool (Type_checker.defeq c a b))

let unary f ctx = function
  | [env;lctx;a] -> Some (run ctx env lctx (f a))
  | _ -> None

let resolve = function
  | "Lean.Kernel.check" -> Some (unary (fun a -> Check a))
  | "Lean.Kernel.whnf" -> Some (unary (fun a -> Whnf a))
  | "Lean.Kernel.isDefEq" -> Some (fun ctx -> function
      | [env;lctx;a;b] -> Some (run ctx env lctx (IsDefEq (a,b))) | _ -> None)
  | _ -> None
