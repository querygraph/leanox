(* Replay rejected signatures with the environment visible to Lean's
   constructor checker. Never publish the private extension. *)
open Ir_value
open Ir_kernel_env
module I = Ir_inductive
module Decl = Ir_kernel_decl

let signature ci =
  let h = D.header () ci in
  let cv = D.constant_val () h in
  let #(_,params) = D.identity (here ()) cv in
  h.safety,params,D.type_expr cv

let replay (ctx:context) env infos =
  let check env lctx (safety,params,ty) =
    Decl.check_term ctx env safety params lctx ty in
  let types = List.filter (fun ci -> tag ci = 5) infos in
  let ctors = List.filter_map (fun ci -> if tag ci = 6 then Some (signature ci) else None) infos in
  let empty = Decl.empty ctx in
  List.iter (fun ci -> check env empty (signature ci)) types;
  let extended = List.fold_left (Decl.insert ctx) env types in
  let first = List.hd types in
  let nparams = I.small (field_of (field_of first 0) 1) in
  let _,_,ty = signature first in
  let b = I.builder ~first:0 ctx "_ind_fresh" in
  let params = I.parameters b nparams ty in
  let add lctx (l:I.local) =
    ctx.call "Lean.LocalContext.mkLocalDecl"
      [lctx;field_of l.x 0;l.name;l.ty;of_int l.bi;unit] in
  let open_fields lctx ty =
    let fields,_ = I.telescope b ~consume:true ty in
    List.fold_left add lctx fields in
  (* Lean opens all telescopes during the nested-occurrence scan.
     Each verified constructor then contributes its own fields again,
     with the common parameters instantiated. *)
  let base = List.fold_left add empty params in
  let scanned = List.fold_left (fun lctx (_,_,ty) -> open_fields lctx ty) base ctors in
  let args = I.xs params in
  ignore (List.fold_left (fun lctx ((_,_,ty) as ctor) ->
    check extended lctx ctor;
    open_fields lctx (I.with_params ctx "a constructor type" ty args)) scanned ctors)

let reject ctx env infos original =
  Decl.refine original (fun () -> replay ctx env infos)
