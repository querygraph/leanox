(* Lean.Elab.Binders leaves the domain of an untyped binder open.
   Recover a constraint from a use in the body. Application.elaborate
   supplies the expected argument type after resolving earlier binders,
   universes and output parameters (notably Membership). The ordinary
   elaborator still checks the entire body against the resulting local. *)
open Term
open Type_checker

let domain c ctx ~field ~resolve ~elab id expression =
  let open Parser in
  let exception Found of Term.t in
  let outer = c.a.locals in
  let accept t =
    if t.loose=0 && t.top<=outer then raise (Found t)
    else fail "escaping quantified binder type" in
  let target = function Ref (s,[]) -> s=id | _ -> false in
  let trial f = try f () with Failure _ when c.fuel>0 -> () in
  let rec visit ?expected blocked t =
    let under name body =
      if name<>id then visit (name::blocked) body in
    (* Do not resolve a later binder as a same-named global, or an
       outer local shadowed by the quantified variable. *)
    let independent t =
      let rank name =
        let root = match String.index_opt name '.' with
          | None -> name | Some i -> String.sub name 0 i in
        if List.mem root blocked then 1 else 0 in
      if reference_rank ~free:true rank t <> 0 then fail "dependent argument" in
    let synth hints t = independent t; elab hints None t in
    match t with
    | Equality (x,y) ->
        let side a b = match a with
          | _ when target a -> trial (fun () -> accept (infer c true (synth [] b)))
          | Apply _ when reference_rank ~free:true (fun n -> if n=id then 1 else 0) a>0 ->
              trial (fun () -> visit ~expected:(infer c true (synth [] b)) blocked a)
          | _ -> () in
        side x y; side y x; visit blocked x; visit blocked y
    | Typed (x,ty) ->
        if target x then trial (fun () -> accept (synth [] ty));
        visit blocked x; visit blocked ty
    | Forall (_,name,ty,b) -> visit blocked ty; under name b
    | Lambda (_,name,ty,b) -> Option.iter (visit blocked) ty; under name b
    | LetIn (name,ty,v,b) -> Option.iter (visit blocked) ty; visit blocked v; under name b
    | Apply _ ->
        let rec flatten args = function
          | Apply (f,x) -> flatten (x::args) f
          | f -> f,args in
        let head,args = flatten [] t in
        let rec direct = function
          | Named (_,x) -> direct x
          | Anonymous fields -> List.exists direct fields
          | x -> target x in
        if List.exists direct args then trial (fun () ->
          let rec check ty x =
            if target x then accept ty;
            match x with
            | Anonymous fields when direct x ->
                (* Specialize the constructor with the expected family
                   parameters, then instantiate dependent field domains
                   with the actual preceding fields. *)
                let d,us,params = Inductive.ind_head c ty in
                (match d.kind with
                 | Inductive {ctors=[ctor];params=n;_} ->
                     let fn = Recursor.app c ctor us (List.take n params) in
                     Application.apply c ctx check fn fields
                 | _ -> fail "ambiguous anonymous constructor")
            | _ -> independent x; elab [] (Some ty) x in
          independent head;
          let apply_head () = ignore (Application.apply c ctx check (synth [] head) args) in
          (* A target is not an input to inference. Wait for the final
             specialized domain, after receiver and instance resolution. *)
          let apply ?receiver ?(explicit=false) expected name us args =
            Application.elaborate ~contextual:direct c ctx ~synth ~check
              ?receiver ~expected ~explicit (lookup c name) us args in
          match head with
          | Field (r,part) ->
              let v = synth [] r in
              let project receiver proj = apply ~receiver None proj [] [] in
              let receiver,name = field ~project v (infer c true v) part in
              ignore (apply ~receiver expected name [] args)
          | (Ref (name,us) | Explicit (name,us)) when not (List.mem_assoc name ctx) ->
              (match resolve name with
               | Some n ->
                   let explicit = match head with Explicit _ -> true | _ -> false in
                   ignore (apply ~explicit expected n us args)
               | None -> apply_head ())
          | _ -> apply_head ());
        visit blocked head; List.iter (visit blocked) args
    | Named (_,x) | Field (x,_) -> visit blocked x
    | Cons (x,y) -> visit blocked x; visit blocked y
    | Conditional (name,p,x,y) ->
        visit blocked p;
        let branch = match name with None -> visit blocked | Some name -> under name in
        branch x; branch y
    | Anonymous xs | ListLit xs -> List.iter (visit blocked) xs
    | _ -> () in
  try visit [id] expression; fail "cannot infer type of quantified variable %s" id
  with Found t -> t
