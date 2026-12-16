(* Lean.Elab.Do.DoOps.default, Lean.Elab.BuiltinDo.Basic and slean-elab-do.
   The target fixes the monad, but each action has its own result type.
   Keep the original monad in Bind/Pure terms and unfold abbreviations
   only when constructing a lift between two different monads. *)
open Term
open Type_checker

type monad = { fn : Term.t; u : Level.t; v : Level.t }

let universe c t =
  match Level.predecessor (sort c t) with
  | Some u -> u
  | _ -> fail "expected a Type in do notation, found %s" (show t)

let split c t =
  match t.node with
  | App (fn,a) ->
      let input,output = pi c (infer c true fn) in
      if output.loose<>0 then fail "dependent monad result";
      {fn;u=universe c input;v=universe c output},a
  | _ -> fail "expected a monadic type, found %s" (show t)

let dictionary c ctx m name =
  Application.instance c ctx (Recursor.app c name [m.u;m.v] [m.fn])

let pure c ctx m a x =
  expect c x a;
  let inst = dictionary c ctx m "Pure" in
  Recursor.app c "Pure.pure" [m.u;m.v] [m.fn;inst;a;x]

let coerce c ctx m v ty =
  let src,a = split c ty in
  if not (Level.equal src.u m.u) then fail "monad lift changes the result universe";
  if defeq c src.fn m.fn then a,v else
  let rec expand fn = match Synth_instance.unfold c fn with
    | Some x -> expand x
    | None -> fn in
  let f = expand src.fn and g = expand m.fn in
  let us = [m.u;src.v;m.v] in
  let inst = Application.instance c ctx (Recursor.app c "MonadLiftT" us [f;g]) in
  a,Recursor.app c "liftM" us [f;g;inst;a;v]

let action c ctx ~synth m want syntax =
  let expected = Option.map (fun a -> mk c (App (m.fn,a))) want in
  let finish a v =
    Option.iter (fun t -> expect c v t) expected;
    a,v in
  let v = match synth ctx expected syntax with
    | v -> v
    | exception Failure _ when expected<>None && c.fuel>0 -> synth ctx None syntax in
  let ty = infer c true v in
  match want,expected with
  | Some a,Some t when defeq c ty t -> a,v
  | _ -> let a,v = coerce c ctx m v ty in finish a v

let bind c ctx m result a v k =
  let inst = dictionary c ctx m "Bind" in
  Recursor.app c "Bind.bind" [m.u;m.v] [m.fn;inst;a;result;v;k]

let local ctx id = match List.assoc_opt id ctx with
  | Some x -> x
  | None -> fail "unknown do variable %s" id

(* Lean.Elab.BuiltinDo.For and slean-elab-do/src/builtin_do/for_.rs.
   Use a right-nested product with no trailing unit. The empty tuple
   lives at the input universe of the monad. *)
let pack c m xs =
  let app = Recursor.app c in
  let rec tuple = function
    | [] -> let us = [Level.Succ m.u] in app "PUnit" us [],app "PUnit.unit" us []
    | [x] -> infer c true x,x
    | x::xs ->
        let a = infer c true x and b,y = tuple xs in
        let level ty = universe c (infer c true ty) in
        let us = [level a;level b] in
        app "Prod" us [a;b],app "Prod.mk" us [a;b;x;y] in
  let ty,x = tuple xs in
  if not (Level.equal (universe c (infer c true ty)) m.u) then
    fail "do state %s is in the wrong universe for %s" (show ty) (show m.fn);
  ty,x

let let_value c ctx id ty value body =
  let x = fresh c.a ty in
  let b = body ((id,x)::ctx) in
  mk c (Let (ty,value,abstract c.a x b,false))

let rec unpack c ctx ids ty tuple body = match ids with
  | [] -> body ctx
  | [id] -> let_value c ctx id ty tuple body
  | id::ids ->
      match spine ty with
      | {node=Const ("Prod",us);_},[a;b] ->
          let field name = Recursor.app c name us [a;b;tuple] in
          let_value c ctx id a (field "Prod.fst") (fun ctx ->
            unpack c ctx ids b (field "Prod.snd") body)
      | _ -> fail "invalid do state %s" (show ty)

(* Search with the element type and its universe unknown. ForIn' also
   determines the Membership dictionary used by the proof binder. *)
let iterator c ctx m syntax source proof =
  let ty = infer c true source in
  let r = universe c (infer c true ty) in
  let cls = if proof=None then "ForIn" else "ForIn'" in
  let solve = Synth_instance.create ~candidates:Application.candidates c ctx in
  let search ty =
    let args = [Some m.fn;Some ty;None] @ (if proof=None then [] else [None]) in
    solve {cls;us=[Some r;None;Some m.u;Some m.v];args;exact=None} in
  (* Lean searches before defaulting overloaded numerals. With only
     literals, a concrete local instance cannot assign the still unknown
     element type. Search first with a rigid element, then specialize. *)
  let rec overloaded = function
    | Parser.Numeral _ -> true
    | Apply (Apply (Ref (("_root_.Add.add"|"_root_.Sub.sub"|"_root_.Mul.mul"|
                          "_root_.Div.div"|"_root_.Mod.mod"),[]),a),b) ->
        overloaded a && overloaded b
    | _ -> false in
  let dict = try match syntax,ty.node with
    | (Parser.ListLit xs | Apply (Ref ("_root_.List.toArray",[]),ListLit xs)),App (family,elem)
        when List.for_all overloaded xs ->
        let hole = fresh c.a (infer c true elem) in
        (match search (mk c (App (family,hole))) with
         | v -> inst c.a (abstract c.a hole v) elem
         | exception Unify.Mismatch -> search ty)
    | _ -> search ty
    with Unify.Mismatch -> fail "no %s instance for %s in %s" cls (show ty) (show m.fn) in
  match spine (infer c true dict) with
  | {node=Const (_,([_;u;_;_] as levels));_},(_::_::elem::ds as params) ->
      let x = fresh c.a elem in
      let evidence = match proof,ds with
        | None,[] -> []
        | Some id,[membership] ->
            let prop = Recursor.app c "Membership.mem" [u;r] [elem;ty;membership;source;x] in
            [id,fresh c.a prop]
        | _ -> fail "invalid %s instance" cls in
      let name = if proof=None then "ForIn.forIn" else "ForIn'.forIn'" in
      x,evidence,Recursor.app c name levels (params @ [dict])
  | _ -> fail "invalid iterator type"

let elaborate c ctx ~elab ~synth target syntax =
  let m,result = split c target in
  match syntax with
  | Parser.DoPure x ->
      let v = match elab ctx (Some result) x with
        | v -> v
        | exception Failure _ when c.fuel>0 -> elab ctx None x in
      let v = Application.coerce c ctx result v in
      pure c ctx m result v
  | DoAction x -> snd (action c ctx ~synth:(synth m.fn) m (Some result) x)
  | DoAssign (id,monadic,rhs,rest) ->
      let ty = infer c true (local ctx id) in
      let next ctx = elab ctx (Some target) rest in
      if monadic then begin
        let _,v = action c ctx ~synth:(synth m.fn) m (Some ty) rhs in
        let x = fresh c.a ty in
        bind c ctx m result ty v (close c.a ~lambda:true [x] (next ((id,x)::ctx)))
      end else begin
        let value = elab ctx (Some ty) rhs in
        expect c value ty;
        let_value c ctx id ty value next
      end
  | DoJoin (id,ids,branches,rest) ->
      let ty,_ = pack c m (List.map (local ctx) ids) in
      let state = fresh c.a ty in
      let tail = unpack c ctx ids ty state (fun ctx -> elab ctx (Some target) rest) in
      let join = close c.a ~lambda:true [state] tail in
      let_value c ctx id (infer c true join) join (fun ctx -> elab ctx (Some target) branches)
  | DoJump (id,ids) ->
      let _,args = pack c m (List.map (local ctx) ids) in
      mk c (App (local ctx id,args))
  | DoStep (ids,early,stop,value) ->
      let values = List.map (local ctx) ids in
      let values = if not early then values else
        let ret = local ctx "$returnType" in
        let slot = match value with
          | None -> Recursor.app c "Option.none" [m.u] [ret]
          | Some v ->
              let x = elab ctx (Some ret) v in
              Recursor.app c "Option.some" [m.u] [ret;Application.coerce c ctx ret x] in
        slot :: (if values=[] then [const c "Unit.unit"] else values) in
      let ty,tuple = pack c m values in
      let ctor = if stop then "ForInStep.done" else "ForInStep.yield" in
      pure c ctx m result (Recursor.app c ctor [m.u] [ty;tuple])
  | DoFor {item;proof;source;ids;step;exit;rest} ->
      let xs = elab ctx None source in
      let x,evidence,for_in = iterator c ctx m source xs proof in
      let values = List.map (local ctx) ids in
      let ret = match exit with
        | Some (_,DoStep _) -> local ctx "$returnType"
        | _ -> result in
      let slots,values = if exit=None then ids,values else
        let ids,values = if ids=[] then ["$pad"],[const c "Unit.unit"] else ids,values in
        "$returned"::ids,Recursor.app c "Option.none" [m.u] [ret]::values in
      let ty,initial = pack c m values in
      let state = fresh c.a ty in
      let body = unpack c ctx slots ty state (fun ctx ->
        let ctx = ("$returnType",ret)::(item,x)::evidence @ ctx in
        let step_ty = Recursor.app c "ForInStep" [m.u] [ty] in
        elab ctx (Some (mk c (App (m.fn,step_ty)))) step) in
      let fn = close c.a ~lambda:true (x :: List.map snd evidence @ [state]) body in
      let run = apps c.a for_in [ty;xs;initial;fn] in
      let state = fresh c.a ty in
      let body = unpack c ctx slots ty state (fun ctx ->
        let tail = elab ctx (Some target) rest in
        match exit with
        | None -> tail
        | Some (id,early) ->
            let slot = local ctx "$returned" in
            let motive = close c.a ~lambda:true [slot] target in
            let payload = fresh c.a ret in
            let success = elab ((id,payload)::ctx) (Some target) early in
            let some = close c.a ~lambda:true [payload] success in
            Recursor.app c "Option.casesOn" [Level.Succ m.v;m.u] [ret;motive;slot;tail;some]) in
      bind c ctx m result ty run (close c.a ~lambda:true [state] body)
  | DoBind (id,annotation,rhs,rest) ->
      let want = match id,annotation with
        | None,_ -> Some (const c "Unit")
        | Some _,Some ty -> Some (elab ctx None ty)
        | Some _,None -> None in
      (* A terminal identity continuation can constrain the action
         itself, e.g. fromJson? where only the return fixes the type.
         Prefer inference first so a returned coercion remains possible. *)
      let run ty = action c ctx ~synth:(synth m.fn) m ty rhs in
      let a,v = match run want with
        | pair -> pair
        | exception (Failure _ as error) ->
            (match rest with
             | DoPure (Ref (n,[])) when id=Some n && n<>"_" && want=None && c.fuel>0 ->
                 run (Some result)
             | _ -> raise error) in
      let x = fresh c.a a in
      let inner = match id with Some n when n<>"_" -> (n,x)::ctx | _ -> ctx in
      let body = elab inner (Some target) rest in
      expect c body target;
      (* The do elaborator contracts a syntactic identity continuation. *)
      (match rest with
       | DoPure (Ref (n,[])) when id=Some n && n<>"_" && defeq c a result -> expect c v target; v
       | _ ->
           let k = close c.a ~lambda:true [x] body in
           bind c ctx m result a v k)
  | _ -> assert false
