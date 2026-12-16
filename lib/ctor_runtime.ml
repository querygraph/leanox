(* Lean.Meta.mkCtorIdxImpl. Only the module writer can see this unsafe
   implementation. Proofs continue to reduce the checked casesOn body. *)
open Term
open Env

(* Lean.Compiler.LCNF.builtinRuntimeTypes have special representations. *)
let builtin = function
  | "String" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize"
  | "Float" | "Float32" | "Thunk" | "Task" | "Array" | "ByteArray"
  | "FloatArray" | "Nat" | "Int" -> true
  | _ -> false

let implementation a owner index =
  let rec universe t = match t.node with
    | Pi (_,rest) -> universe rest
    | Sort u -> u
    | _ -> Compact.fail "missing result sort for %s" owner.name in
  let rec telescope acc t = match t.node with
    | Pi (dom,rest) ->
        let x = fresh a dom in
        telescope (x::acc) (inst a rest x)
    | _ -> match acc with
      | [] -> Compact.fail "missing discriminant for %s" index.name
      | x::_ ->
          let tag = make a (Const ("getObjTagNat",[universe owner.ty])) in
          close a ~lambda:true (List.rev acc) (apps a tag [local_type x;x]) in
  {index with name=index.name ^ "._impl";kind=Definition (0,telescope [] index.ty)}

let iter arena ds emit =
  List.iter (fun owner -> match owner.kind with
    | Inductive k when List.length k.ctors <> 1 && not (builtin owner.name) ->
        let id = owner.name ^ ".ctorIdx" in
        List.iter (fun d -> if d.name=id then
          emit (implementation (Lazy.force arena) owner d)) ds
    | _ -> ()) ds
