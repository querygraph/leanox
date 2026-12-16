(* A dense enum split has one lazy branch per constructor. Factor the
   checked primitive recursion through a universe-polymorphic matcher,
   preserving Lean's Unit argument even for constant branches. *)
open Env
open Term
open Type_checker

let build state c name owner ctors level motive major branches =
  let a = c.a and app = Recursor.app c in
  let lam = close a ~lambda:true and pi = close a ~lambda:false in
  let ty = const c owner and unit = const c "Unit" in
  let v = Level.Param "u_1" in
  let x = fresh a ty in
  let m = fresh a (pi [x] (mk c (Sort v))) in
  let result z = apps a m [z] in
  let dummy = fresh a unit in
  let handlers = List.map (fun id ->
    fresh a (pi [dummy] (result (const c id)))) ctors in
  let args = m :: x :: handlers in
  let force h = apps a h [const c "Unit.unit"] in
  let body = lam args (app (owner ^ ".casesOn") [v]
      (lam [x] (result x) :: x :: List.map force handlers)) in
  let d = {name;params=["u_1"];line=c.decl.line;kind=Definition (1,body);
           ty=pi args (result x);labels=[];binders=[];domains=[];body_binders=[];synth_order=[]} in
  let fn = Local_rec.matcher state c d body level in
  apps a fn (motive :: major :: List.map (fun rhs -> lam [dummy] rhs) branches)

let lift state c syntax tree =
  match List.find_opt (fun (t,_) -> t==syntax) state.Local_rec.matches with
  | None -> tree
  | Some (_,suffix) ->
      match spine tree with
      | {node=Const (id,[level]);_},motive::args ->
          (match (lookup c id).kind,List.rev args,syntax with
           | Recursor {params=0;indices=0;all=[owner];rules;_},
             major::rev,Parser.Match (_,_,rows)
             when id=owner ^ ".rec" && List.length rev=List.length rules &&
                  List.length rows=List.length rules &&
                  List.for_all (fun (r:rule) -> r.fields=0) rules &&
                  Names.mem "Unit.unit" c.env.names && Names.mem (owner ^ ".casesOn") c.env.names ->
               let ctors = List.map (fun r -> r.ctor) rules in
               build state c (state.parent ^ "." ^ suffix) owner ctors level motive major (List.rev rev)
           | _ -> tree)
      | _ -> tree
