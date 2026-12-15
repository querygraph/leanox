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
        let x = match to_option (ctx.call "Lean.LocalContext.find?" [lctx;id]) with
          | None -> unbound d.arena
          | Some decl ->
              let x = fresh d.arena (D.expr d (field_of decl 3)) in
              (* Kernel reduction can unfold even a nondependent let. *)
              Option.iter (fun v -> Ids.add defs x.id (D.expr d v))
                (to_option (ctx.call "Lean.LocalDecl.value?" [decl;of_bool true]));
              x in
        Ids.add fvars x.id id;
        Hashtbl.replace found n (Some x);
        x

let evaluate ?params (ctx:context) kenv safety lctx query =
  let arena = arena ~shared:true in
  let names = Hashtbl.create 64 in
  let lookup = Hashtbl.find_opt names in
  let names : D.names = {ctx=();table=Ids.create 64;on_name=Hashtbl.replace names} in
  let syntax = Ir_query_syntax.create () in
  let local = locals ctx lctx syntax.fvars syntax.defs in
  let decoder = Ir_query_syntax.decoder syntax names arena in
  let d = decoder ~local ~label:"kernel query" () in
  let closed = decoder ~label:"kernel constant" () in
  let env = env_of ~decode:(decode_with closed) ~names:lookup ctx kenv safety in
  let query = map (D.expr d) query in
  let a = match query with Check a | Whnf a | IsDefEq (a,_) -> a in
  (* A diagnostic replay keeps its declaration's universe scope. Only
     standalone queries can use arbitrary free universe parameters. *)
  let params = match params with
    | Some ps -> ps
    | None -> Ids.fold (fun _ u acc ->
        match u with Level.Param n -> n::acc | _ -> acc) d.levels [] in
  let decl = Env.signature ~name:"" ~line:1 ~params a in
  let c = Type_checker.checker ~fuel:max_int env decl in
  let a = {c.a with locals=arena.locals;syntax=Some (Ir_query_syntax.hooks syntax)} in
  let c = {c with a;local_defs=Some syntax.defs} in
  let result = Ir_query_syntax.encode syntax ctx (lean_name ctx lookup) in
  match query with
  | Check a ->
      (match Type_checker.infer c true a with
       | ty -> result ~whnf:false ty
       | exception (Failure _ as error) ->
           Ir_kernel_diagnostic.explain ctx kenv lctx syntax (result ~whnf:false) c a error)
  | Whnf a -> result ~whnf:true (Type_checker.whnf c a)
  | IsDefEq (a,b) -> of_bool (Type_checker.defeq c a b)

let run (ctx:context) env lctx query = Error.except (fun () ->
  evaluate ctx (ctx.call "Lean.Environment.toKernelEnv" [env]) D.Safe lctx query)

let unary f ctx = function
  | [env;lctx;a] -> Some (run ctx env lctx (f a))
  | _ -> None

let resolve = function
  | "Lean.Kernel.check" -> Some (unary (fun a -> Check a))
  | "Lean.Kernel.whnf" -> Some (unary (fun a -> Whnf a))
  | "Lean.Kernel.isDefEq" -> Some (fun ctx -> function
      | [env;lctx;a;b] -> Some (run ctx env lctx (IsDefEq (a,b))) | _ -> None)
  | _ -> None
