(* Lean src/kernel/inductive.cpp and slean-kernel/src/inductive.rs.
   Replay the telescopes in the visibility order used by the kernel.
   The primary recursor job reconstructs all eliminators in the block. *)
open Term
open Env
open Type_checker

let bind c n ty =
  let rec loop acc n ty =
    if n = 0 then List.rev acc,ty else begin
      tick c;
      let t,b = pi c ty in
      let x = fresh c.a t in
      loop (x::acc) (n-1) (inst c.a b x)
    end
  in loop [] n ty

let apply_type c = List.fold_left (fun ty x ->
  let dom,b = pi c ty in
  if not (defeq c dom (infer c false x)) then fail "binder type mismatch";
  inst c.a b x)

let ind_head c t =
  let hd,args = spine (whnf c t) in
  match hd.node with
  | Const (s,us) -> lookup c s,us,args
  | _ -> fail "expected an inductive type, found %s" (show t)

let member c s = match Env.find c.env s with
  | Some d -> d.line = c.decl.line
  | None -> false

let check_field c ty =
  let visited = Hashtbl.create 16 in
  let rec occurs e = memo visited e.id (fun () -> match e.node with
    | Const (s,_) -> member c s
    | App (a,b) | Pi (a,b) | Lam (a,b) -> occurs a || occurs b
    | Let (a,b,d,_) -> occurs a || occurs b || occurs d
    | Proj (_,_,x) -> occurs x
    | Bound _ | Local _ | Sort _ | Nat _ | Str _ | Bytes _ -> false)
  in
  let rec positive ty =
    if occurs ty then begin
      let t = whnf c ty in
      match t.node with
      | Pi (dom,b) ->
          if occurs dom then fail "negative inductive occurrence in %s" (show ty);
          positive (inst c.a b (fresh c.a dom))
      | _ ->
          let h,args = spine t in
          (match h.node with
           | Const (s,_) when member c s ->
               if List.exists occurs args then fail "recursive occurrence in an index"
           | _ -> List.iter positive args)
    end
  in positive ty

let check_rule c prefix params levels ind rule =
  let ctor = lookup c rule.ctor in
  let fields = match ctor.kind with
    | Constructor k when k.parent = ind && k.fields = rule.fields -> k.fields
    | _ -> fail "bad reduction rule for %s" rule.ctor
  in
  let ty = apply_type c (apply_levels c ctor levels ctor.ty) params in
  let xs,result = bind c fields ty in
  let _,_,args = ind_head c result in
  let intro = apps c.a (mk c (Const (rule.ctor,levels))) (params @ xs) in
  let indices = List.drop (List.length params) args in
  let expected = apply_type c c.decl.ty (prefix @ indices @ [intro]) in
  let actual = apply_type c (infer c true rule.rhs) (prefix @ xs) in
  if not (defeq c actual expected) then fail "wrong rule result for %s" rule.ctor

let check ?(rules=true) ?(positive=true) c d = match d.kind with
  | Inductive k ->
      let _,ty = bind c k.params d.ty in
      let _,ty = bind c k.indices ty in
      ignore (sort c ty);
      List.iter (fun name ->
        match Env.find c.env name with
        | Some {kind=Constructor v;line;_} when line = d.line && v.parent = d.name -> ()
        | _ -> fail "missing constructor %s" name) k.ctors
  | Constructor k ->
      let parent = lookup c k.parent in
      (match parent.kind with
       | Inductive v when parent.line = d.line && k.params = v.params &&
                          List.mem d.name v.ctors && parent.params = d.params ->
           let params,ty = bind c k.params d.ty in
           ignore (apply_type c parent.ty params);
           let fields,ty = bind c k.fields ty in
           if positive then List.iter (fun x -> check_field c (infer c false x)) fields;
           let head,us,args = ind_head c ty in
           if head.name <> k.parent ||
              not (List.equal Level.equal us (List.map (fun p -> Level.Param p) d.params)) ||
              List.length args <> k.params + v.indices ||
              not (List.equal (defeq c) params (List.take k.params args))
           then fail "invalid constructor result"
       | _ -> fail "inconsistent constructor metadata")
  | Recursor r ->
      let prefix,ty = bind c r.prefix d.ty in
      let _,ty = bind c r.indices ty in
      let major,_ = pi c ty in
      let ind,levels,args = ind_head c major in
      (match ind.kind with
       | Inductive k ->
           let silent = c.env.edition = Lean_4_38 && r.rules = [] in
           if k.indices <> r.indices || (not silent && List.map (fun r -> r.ctor) r.rules <> k.ctors)
           then fail "recursor metadata does not match %s" ind.name;
           if r.k && (not (is_prop c major) ||
             match r.rules with [{fields=0;_}] -> false | rules -> rules <> [] || not silent)
           then fail "invalid K reduction";
           c.rules_visible <- true;
           if d.name = List.hd r.all ^ ".rec" then Recursor.validate ~positive c r.all;
           if rules then List.iter (check_rule c prefix (List.take k.params args) levels ind.name) r.rules
       | _ -> fail "recursor major is not inductive")
  | _ -> invalid_arg "expected inductive block member"
