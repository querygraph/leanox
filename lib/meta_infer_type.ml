(* Lean.Meta.InferType (Lean 4.37, src/Lean/Meta/InferType.lean), ported
   1:1 over Lean values: definitions in Lean's order under Lean's names.
   Expressions are rebuilt by Lean's own constructors and update
   functions (Ir_expr), so hashes and cached data have one definition. *)
open Ir_value
open Ir_expr

(* A cache keyed as Lean's (ExprStructEq × Nat): Expr.equal, so
   structurally equal subterms at one offset share an entry, as in Lean
   (it decides results: see [instantiate_beta_rev_range]). *)
module Struct_cache = struct
  type 'a t = { ctx : context; table : (int, (value * int * 'a) list) Hashtbl.t }
  let create ctx = { ctx; table = Hashtbl.create 16 }
  let key e offset = hash e * 31 + offset
  let find c e offset =
    match Hashtbl.find_opt c.table (key e offset) with
    | None -> None
    | Some bucket ->
        List.find_map (fun (e',o,r) ->
          if o = offset && (e == e' || equal c.ctx ~binders:true e e') then Some r else None) bucket
  let add c e offset r =
    let k = key e offset in
    Hashtbl.replace c.table k ((e,offset,r) :: Option.value ~default:[] (Hashtbl.find_opt c.table k))
  let check c e offset f =
    match find c e offset with
    | Some r -> r
    | None -> let r = f () in add c e offset r; r
end

let rec consume_mdata e = if tag e = mdata then consume_mdata (field e 1) else e
let rec get_app_fn e = if tag e = app then get_app_fn (field e 0) else e
(* The arguments of an application spine, first argument first. *)
let rec get_app_args e acc = if tag e = app then get_app_args (field e 0) (field e 1 :: acc) else acc

(* Expr.instantiateBetaRevRange e start stop args: instantiateRevRange,
   beta-reducing applications whose head becomes a lambda. visit and
   visitWithoutBeta share one cache, and differ on an application whose
   head is a bound variable (only visit beta-reduces), so the cache's
   equality decides which result a structurally equal copy receives:
   it is Lean's, Expr.equal. *)
let instantiate_beta_rev_range ctx e start stop args =
  let start' = to_z start and stop' = to_z stop in
  if loose_range e = 0 || not (Z.lt start' stop') then e
  else
    let args = to_array args in
    if Z.gt stop' (Z.of_int (Array.length args)) then
      (* assert! stop ≤ args.size *)
      ctx.call "panic._at_._private.Lean.Meta.InferType.0.Lean.Expr.instantiateBetaRevRange.visitApp.spec_6"
        [ctx.call "Lean.Expr.instantiateBetaRevRange._closed_2" []]
    else
      let start = Z.to_int start' and stop = Z.to_int stop' in
      let lambda = ref false in
      for i = start to stop - 1 do
        if tag (consume_mdata args.(i)) = lam then lambda := true
      done;
      if not !lambda then instantiate ctx ~rev:true e (Array.sub args start (stop - start))
      else
        let cache = Struct_cache.create ctx in
        let n = stop - start in
        let visit_bvar vidx offset =
          if Z.lt vidx (Z.of_int (offset + n)) then
            shift ctx ~up:true args.(stop - (Z.to_int vidx - offset) - 1) 0 offset
          else mk_bvar ctx (Z.sub vidx (Z.of_int n)) in
        let rec visit_without_beta e offset =
          if offset >= loose_range e then e
          else if tag e = app then
            Struct_cache.check cache e offset (fun () -> visit_app e (field e 0) (field e 1) offset)
          else visit e offset
        and visit_app e f a offset =
          let f' = visit_without_beta f offset in
          rebuild_app ctx e f' (visit a offset)
        and visit e offset =
          if offset >= loose_range e then e
          else Struct_cache.check cache e offset (fun () ->
            match tag e with
            | 0 -> visit_bvar (to_z (field e 0)) offset
            | 5 ->
                let head = get_app_fn e in
                if tag head = bvar then
                  let head = visit head offset in
                  (* getAppRevArgs, mapped in its order (last argument
                     first): the shared cache makes the order matter. *)
                  let rev = List.rev (get_app_args e []) in
                  let rev = Array.of_list (List.map (fun a -> visit a offset) rev) in
                  ctx.call "Lean.Expr.betaRev" [head;of_array rev;of_bool false;of_bool false]
                else visit_app e (field e 0) (field e 1) offset
            | _ -> map_children ctx e offset (fun depth c -> visit c depth))
        in
        visit e 0
