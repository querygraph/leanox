(* Lean.Meta.WrapInstance. A Decidable dictionary separates executable
   data from the proof witnessing it. Preserve the Boolean computation
   and expose the proof only through a checked auxiliary theorem. *)
open Env
open Term
open Type_checker

(* Unfold the selected instance once. Reducing arbitrary computation
   here could evaluate the decision during elaboration. *)
let constructor c value =
  match spine value with
  | {node=Const (id,us);_},args ->
      let d = lookup c id in
      (match d.kind with
       | Definition (_,body) -> beta c.a (apply_levels c d us body) args
       | _ -> value)
  | _ -> value

let adjust ?lift scope c ctx syntax expected value =
  match expected,spine value with
  | Some target,({node=Const ("inferInstanceAs",_);_},[source;instance])
    when Application.head_name source=Some "Decidable" &&
         Application.head_name target=Some "Decidable" && defeq c source target ->
      (match spine target,spine (constructor c instance) with
       | (_,[prop]),({node=Const ("Decidable.intro",[]);_},[_;decision;proof]) ->
           let proof = match lift with
             | Some state when state.Local_rec.abstract_proofs && state.root=c.decl.name ->
                 (match Local_rec.helper state syntax with
                  | Some id -> Local_rec.proof state scope c ctx id (infer c true proof) proof
                  | None -> proof)
             | _ -> proof in
           Recursor.app c "Decidable.intro" [] [prop;decision;proof]
       | _ -> instance)
  | _ -> value
