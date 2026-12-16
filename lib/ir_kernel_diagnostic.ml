(* Build Lean.Kernel.Exception only after an inference failure. The
   ordinary checker caches successful subterms. Follow the failing path,
   opening its binders in Lean's LocalContext so the exception carries
   the original names, types, let values and binder annotations. *)
open Ir_value
open Ir_kernel_env
open Term

let explain (ctx:context) env lctx (syntax:Ir_query_syntax.t) encode c root error =
  let call = ctx.call in
  let prefix = call "Lean.Name.mkSimple" [of_string "_kernel_fresh"] in
  let rec infer lctx depth e =
    match Type_checker.infer c true e with
    | ty -> ty
    | exception Failure _ -> locate lctx depth e; raise error
  and ensure_type lctx depth t =
    match (Type_checker.whnf c (infer lctx depth t)).node with
    | Sort _ -> ()
    | _ -> Error.type_expected env lctx (encode t)
  and locate lctx depth e =
    match e.node with
    | App (f,arg) ->
        let ft = Type_checker.whnf c (infer lctx depth f) in
        (match ft.node with
         | Pi (dom,_) ->
             let actual = infer lctx depth arg in
             if Type_checker.defeq c actual dom then raise error;
             Error.app_type_mismatch env lctx (encode e) ~fn:(encode ft) ~arg:(encode actual)
         | _ -> Error.fun_expected env lctx (encode e))
    | Proj (_,_,x) ->
        ignore (infer lctx depth x);
        Error.invalid_proj env lctx (encode e)
    | Lam (ty,body) | Pi (ty,body) | Let (ty,_,body,_) ->
        ensure_type lctx depth ty;
        let source = Ir_query_syntax.source syntax.binders e in
        let name = field_of source 0 in
        let id = call "Lean.Name.mkNum" [prefix;of_int depth] in
        let x = fresh c.a ty in
        Ids.add syntax.fvars x.id id;
        let inner = match e.node with
          | Let (_,v,_,_) ->
              let actual = infer lctx depth v in
              if not (Type_checker.defeq c actual ty) then
                Error.let_type_mismatch env lctx name ~given:(encode actual) ~expected:(encode ty);
              Ids.add syntax.defs x.id v;
              call "Lean.LocalContext.mkLetDecl" [lctx;id;name;encode ty;encode v;of_bool false;unit]
          | _ ->
              let info = of_int (u8_of source 8) in
              call "Lean.LocalContext.mkLocalDecl" [lctx;id;name;encode ty;info;unit] in
        let body = inst c.a body x in
        (match e.node with
         | Pi _ -> ensure_type inner (depth+1) body
         | _ -> locate inner (depth+1) body)
    | _ -> ()
  in
  locate lctx 0 root;
  raise error
