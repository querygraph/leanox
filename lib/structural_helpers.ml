(* For a direct fold over a non-indexed family, the checked recursor
   already contains the constructor matrix. Reuse its branches for
   both the below step and one-step unfolding. *)
open Term
open Env
open Type_checker

exception Unsupported

let generate c (d:decl) value =
  let a = c.a in
  let lambda = close a ~lambda:true in
  let rec open_args acc t = match t.node with
    | Lam (dom,b) ->
        let x = fresh a dom in
        open_args (x::acc) (inst a b x)
    | _ -> acc,t in
  let args,body = open_args [] value in
  let major,fixed = match args with
    | x::xs -> x,List.rev xs
    | [] -> raise Unsupported in
  let recname,levels,params,motive,branches,rules =
    match spine body with
    | {node=Const (name,(u::_ as levels));_},args when not (Level.zero u) ->
        (match (lookup c name).kind with
         | Recursor r when r.indices=0 && r.motives=1 && List.length args=r.prefix+1 &&
                           List.nth args r.prefix == major && String.ends_with ~suffix:".rec" name ->
             let branches = List.take r.minors (List.drop (r.params+1) args) in
             if List.length branches<>List.length r.rules then raise Unsupported;
             name,levels,List.take r.params args,List.nth args r.params,branches,r.rules
         | _ -> raise Unsupported)
    | _ -> raise Unsupported in
  let family = String.sub recname 0 (String.length recname-4) in
  let below = family ^ ".below" and cases = family ^ ".casesOn" in
  if Env.find c.env below=None || Env.find c.env cases=None then raise Unsupported;
  let us = List.tl levels in
  let history x = Recursor.app c below levels (params @ [motive;x]) in
  let hist = fresh a (history major) in
  let goal = close a ~lambda:false [hist] (beta a motive [major]) in
  let step_levels = sort c (infer c true goal)::us in
  let self = Recursor.app c d.name (List.map (fun p -> Level.Param p) d.params) fixed in
  let used = ref false in
  let branch (rule:rule) minor =
    let fields,rest = Inductive.bind c rule.fields (infer c true minor) in
    let ctor = Recursor.app c rule.ctor us (params @ fields) in
    let h = fresh a (history ctor) in
    let ihs,_ = Recursor.binders c ~reduce:false rest in
    let tail ih = match spine (local_type ih) with
      | f,[x] when same f motive && List.exists ((==) x) fields -> x
      | _ -> raise Unsupported in
    let calls = List.map (fun ih -> mk c (App (self,tail ih))) ihs in
    (* Lean.Meta.PProdN packs recursive fields right-associatively.
       Each entry pairs the immediate result with its own history. *)
    let proj i t = mk c (Proj ("PProd",i,t)) in
    let rec results h = function
      | [] -> []
      | [_] -> [proj 0 h]
      | _::more -> proj 0 (proj 0 h) :: results (proj 1 h) more in
    let rhs = beta a minor (fields @ ihs) in
    if List.exists (fun x -> Matcher.occurs x rhs) ihs then used := true;
    let subst vs = Matcher.replace c (List.combine ihs vs) rhs in
    lambda (fields @ [h]) (subst (results h ihs)),lambda fields (subst calls) in
  let steps,unfolds = List.split (List.map2 branch rules branches) in
  if not !used then raise Unsupported;
  let split levels motive branches =
    Recursor.app c cases levels (params @ (motive::major::branches)) in
  let xs = List.rev args in
  let step = lambda xs (split step_levels (lambda [major] goal) steps) in
  let unfold = lambda xs (split levels motive unfolds) in
  [{d with name=d.name ^ "._f";ty=close a ~lambda:false xs goal;kind=Definition (1,step)};
   {d with name=d.name ^ "._sunfold";line=d.line+1;kind=Definition (1,unfold)}]

let for_definition c (cmd:Parser.command) (d:decl) =
  match d.kind,cmd.value with
  | Definition (_,v),Some source when cmd.scope.owner<>None && cmd.kind="def" ->
      let self name = if Scope.self cmd.scope d.name name then 1 else 0 in
      if Parser.reference_rank self source=0 then [] else
      (try generate {c with decl=d} d v with Unsupported -> [])
  | _ -> []

(* The runtime counterpart has the same one-step body, with recursive
   calls targeting itself. Only the module writer may create it. *)
let runtime a owner (d:decl) =
  let name = owner ^ "._unsafe_rec" in
  let kind = match d.kind with
    | Axiom -> Axiom
    | Definition (rank,v) ->
        let redirect _ x = match x.node with
          | Const (id,us) when id=owner -> make a (Const (name,us))
          | _ -> x in
        Definition (rank,rewrite a ~skip:(fun _ _ -> false) ~leaf:redirect v)
    | _ -> fail "invalid unfolding helper for %s" owner in
  {d with name;kind}
