(* Bidirectional elaboration for the explicit fragment of Lean.
   Locals are free while elaborating. Only closed terms reach the kernel. *)
open Env
open Type_checker
open Term

(* Class-typed locals participate in synthesis even when their binder
   is explicit or implicit. Brackets also require the class check. *)
let add_instance c ctx required dom x =
  if Application.class_type c.env dom then ("$instance",x)::ctx
  else if required then fail "expected a class, found %s" (show dom)
  else ctx

(* Binder kinds belong to the local, since distinct annotations may
   elaborate to the same interned Pi type. Fresh local ids are unique
   within the declaration and never cross worker boundaries. *)
let rec pi_kinds = function
  | Parser.Forall (k,_,_,b) -> Env.cons k (pi_kinds b)
  | _ -> []

let remember_binders c x = function
  | Some (Parser.Forall _ as t) ->
      c.local_binders <- (x.id,(Parser.labels t,pi_kinds t)) :: c.local_binders
  | _ -> ()

let rec unapply args = function
  | Parser.Apply (f,x) -> unapply (x::args) f
  | head -> head,args

let local ctx s =
  match String.split_on_char '.' s with
  | name::parts -> Option.map (fun x -> x,parts) (List.assoc_opt name ctx)
  | [] -> None

(* Lean.ToExpr.Name.toExprAux uses specialized constructors for up
   to eight string components. Private names contain numeric indices. *)
let name_expr c id =
  let str s = mk c (Str s) in
  let parts = Emit.components id in
  let n = List.length parts in
  if n>0 && n<=8 && List.for_all (function `Str _ -> true | _ -> false) parts then
    Recursor.app c ("Lean.Name.mkStr" ^ string_of_int n) []
      (List.map (function `Str s -> str s | _ -> assert false) parts)
  else
    List.fold_left (fun p -> function
      | `Str s -> Recursor.app c "Lean.Name.str" [] [p;str s]
      | `Num i ->
          let n = nat c (Z.of_int i) in
          let v = Recursor.app c "OfNat.ofNat" [Zero]
            [const c "Nat";n;Recursor.app c "instOfNatNat" [] [n]] in
          Recursor.app c "Lean.Name.num" [] [p;v])
      (const c "Lean.Name.anonymous") parts

let rec elab ?(hint=false) ?lift ?(fixed=[]) ?(binders=[]) ?monad ?(macro=false) ?residual ?pending ?root ?call ?(hints=[]) scope c ctx expected syntax =
  let probe hints = elab ~hints scope c ctx in
  let elaborate ?(fixed=fixed) = elab ?lift ~macro ~fixed in
  let recursive_call ?receiver c info check args =
    if macro then fail "macro_inline does not support recursive definitions";
    Matcher.recursive_call ?receiver c info check args in
  let elab ?fixed ?binders ?monad ?root ?call ?hints ?residual = elaborate ?fixed ?binders ?monad ?residual ?pending ?root ?call ?hints scope in
  let exists n = match Env.find c.env n with
    | Some d -> d.line <= c.decl.line
    | None -> false in
  let resolve name = Scope.resolve ~env:c.env scope exists name in
  let infer_binder id body = Quantifier.domain c ctx ~resolve ~elab:probe id body in
  let required name = match resolve name with
    | Some n -> n | None -> fail "unknown constant %s" name in
  let generalized ctx ids =
    List.fold_left (fun xs id ->
      match List.assoc_opt id ctx with
      | Some ({node=Local _;_} as x) when not (Matcher.member x xs) -> x::xs
      | _ -> fail "invalid generalizing variable %s" id) [] ids in
  let synth = elab ?call c ctx None in
  let check ty = elab ?call c ctx (Some ty) in
  let expected_type () = match expected with
    | Some t -> t
    | None -> fail "an expected type is required here"
  in
  let restore = function
    | Some r -> let previous = !r in (fun () -> r := previous)
    | None -> fun () -> () in
  (* An explicit type can be constrained by either the value in a
     type ascription or the result of a dependent application. *)
  let ascribe err value ty =
    match unapply [] ty with
    | Ref (name,us),args when local ctx name=None ->
        let d = lookup c (required name) in
        let synth hints = elab ?call ~hints c ctx None in
        let ascribed = match Application.expose_head c
            (fun n -> if n=d.name then Some () else None) value with
          | Some (_,t) -> t
          | None -> raise err in
        Application.elaborate c ctx ~synth ~check ~expected:None
          ~ascribed ~explicit:false d us args
    | _ -> raise err in
  let global ?receiver ?(explicit=false) ?(complete=false) expected name us args =
    let d = lookup c name in
    let us = match c.decl.kind,d.kind with
      | Constructor _,Inductive _ when d.line = c.decl.line && us = [] ->
          List.map (fun p -> Level.Param p) d.params
      | _ -> us in
    let synth hints = elab ?call ~hints c ctx None in
    let check_hint ty t = elaborate ~hint:true ?call scope c ctx (Some ty) t in
    let apply ?(synth=synth) d = Application.elaborate ~hint ~check_hint ~ascribe c ctx ~synth ~check ~expected ?monad ?residual
        ?receiver ~complete ~explicit d us args in
    match name,args with
    | "inferInstanceAs",[_] when not explicit ->
        let value = apply d in
        Wrap_instance.adjust ?lift scope c ctx syntax expected value
    | ("HAppend.hAppend" | "HDiv.hDiv"),[x;y] when not explicit && us=[] && receiver=None ->
        (* Prefer a heterogeneous instance. If there is none, retry
           with both operands checked at the same type. This allows
           coercions and gives numerals a type before defaulting. *)
        let goals = restore pending and labels = restore residual in
        (try apply d with Failure _ when c.fuel>0 ->
          goals (); labels ();
          if name="HAppend.hAppend" then apply (lookup c "Append.append") else
          let ty = match expected with
            | Some t -> t
            | None -> infer c true (synth [] (match x with Numeral _ -> y | _ -> x)) in
          apply ~synth:(fun _ arg -> check ty arg) d)
    | _ -> apply d in
  let overloaded id names args =
    (* Trial applications share the step budget, but each must see the
       same unconsumed goals and partial-application metadata. *)
    let goals = restore pending and labels = restore residual in
    let accepts name =
      Fun.protect ~finally:(fun () -> goals (); labels ()) (fun () ->
        try
          let v = global expected name [] args in
          ignore (infer c true v);
          Option.iter (expect c v) expected;
          true
        with Failure _ when c.fuel>0 -> false) in
    match List.filter accepts names with
    | [name] -> global expected name [] args
    | [] -> fail "no matching overload for %s" id
    | ns -> fail "ambiguous identifier %s (%s)" id (String.concat ", " ns) in
  let as_type t =
    if Application.head_name (infer c false t) = Some "Bool" then
      apps c.a (mk c (Const ("Eq",[Level.Succ Zero]))) [const c "Bool";t;const c "Bool.true"]
    else t in
  (* Local functions have no declaration to supply a telescope. Use
     their type to solve explicit underscores from subsequent arguments. *)
  let local_apply ?(explicit=false) ~complete v args =
    let ty = match v.node with Local _ -> local_type v | _ -> infer c true v in
    let labels,local_kinds = match List.assoc_opt v.id c.local_binders with
      | Some info -> info | None -> [],[] in
    let ty,binders = match spine ty with
      | {node=Const (name,us);_},params ->
          (match Env.find c.env name with
           | Some ({kind=Definition (_,body);body_binders=_::_ as kinds;_} as d) ->
               let t = beta c.a (apply_levels c d us body) params in
               (match t.node with Pi _ -> t,kinds | _ -> ty,[])
           | _ -> ty,[])
      | _ -> ty,local_kinds in
    if binders=[] && not complete &&
       not (List.exists (function Parser.Ref ("_",[]) | Named _ -> true | _ -> false) args)
    then Application.apply c ctx check v args else
    let d = {c.decl with name="$apply";params=[];binders;labels;domains=[];body_binders=[];synth_order=[];ty} in
    let synth hints = elab ?call ~hints c ctx None in
    Application.elaborate c ctx ~synth ~check ~expected ~head:v ~complete ~explicit d [] args in
  let rec fields v parts args = match parts with
    | [] when (args<>[] && (match v.node with Local _ -> true | _ -> false)) ||
              List.exists (function Parser.Ref ("_",[]) -> true | _ -> false) args ->
        local_apply ~complete:false v args
    | [] -> Application.apply c ctx check v args
    | part::rest ->
        let ty = infer c true v in
        if Parser.number part then begin
          let i = match int_of_string_opt part with
            | Some i when i > 0 -> i-1
            | _ -> fail "invalid projection index %s" part in
          let d,us,params = Inductive.ind_head c ty in
          let raw = mk c (Proj (d.name,i,v)) in
          let expected = infer c true raw in
          (* Lean uses a named projection for e.1 on a structure. Keep
             raw projections for single-constructor inductives without
             metadata. A registration alone cannot choose the field. *)
          let named = match Env.fields c.env d.name with
            | Some names -> List.nth_opt names i
            | None -> None in
          let p = match named with
            | Some field when exists (d.name ^ "." ^ field) ->
                let p = Recursor.app c (d.name ^ "." ^ field) us (params @ [v]) in
                if defeq c (infer c true p) expected && defeq c p raw then p else raw
            | _ -> raw in
          fields p rest args
        end else
        (* Direct fields and namespace methods precede parent fields.
           Only traverse projections from the imported StructureInfo.
           A shared ancestor in a diamond need only be tried once. *)
        let seen = ref Names.empty in
        let rec path owner =
          if Names.mem owner !seen then None else begin
            seen := Names.add owner () !seen;
            let name = owner ^ "." ^ part in
            (* Dot notation considers explicitly opened namespaces. The
               lexical namespace alone does not extend a foreign type. *)
            match Scope.resolve ~env:c.env {scope with prefixes=[""]} exists name with
            | Some id -> Some ([],owner,id)
            | None -> match Env.record_info c.env owner with
              | None -> None
              | Some r -> List.find_map (fun p ->
                  Option.map (fun (ps,n,f) -> ((owner,p.projection)::ps,n,f))
                    (path p.structure_name)) r.parents
          end in
        let parents,owner,name = match Application.expose_head c path ty with
          | Some (p,_) -> p
          | None ->
              let d,_,_ = Inductive.ind_head c ty in
              match path d.name with
              | Some p -> p | None -> [],d.name,d.name ^ "." ^ part in
        let v = List.fold_left (fun x (id,proj) ->
          global ~receiver:(id,x) None proj [] []) v parents in
        let method_ = global ~receiver:(owner,v) in
        if name = c.decl.name && Option.is_some call then
          fields (recursive_call ~receiver:v c (Option.get call) check args) rest []
        else if rest = [] then method_ expected name [] args
        else fields (method_ None name [] []) rest args in
  let projected ?(complete=false) args n part =
    (* Postpone the receiver's implicit arguments until
       the argument of the implication is available. *)
    let d = lookup c n in
    let xs,ty = Recursor.binders c ~reduce:false d.ty in
    (match spine ty with
     | {node=Const ("Iff",_);_},[a;b] when xs<>[] ->
         let us = List.map (fun p -> Level.Param p) d.params in
         let value = Recursor.app c n us xs in
         let field = match part with "1" -> "mp" | "2" -> "mpr" | _ -> part in
         let fn = Recursor.app c ("Iff." ^ field) [] [a;b;value] in
         let head = close c.a ~lambda:true xs fn in
         let arrow = if field="mp" then Pi (a,b) else Pi (b,a) in
         let ty = close c.a ~lambda:false xs (mk c arrow) in
         let synth hints = elab ?call ~hints c ctx None in
         Application.elaborate c ctx ~synth ~check ~expected ~head ~complete
           ~explicit:false {d with ty} [] args
     | _ when complete -> local_apply ~complete:true (fields (global None n [] []) [part] []) args
     | _ -> fields (global None n [] []) [part] args) in
  match syntax with
  | Parser.Lift _ -> fail "nested action outside a do element"
  | (DoPure _ | DoAction _ | DoBind _ | DoAssign _ | DoFor _ | DoStep _ | DoJoin _ | DoJump _) ->
      Do_notation.elaborate c ctx ~elab:(elab ?call c)
        ~synth:(fun monad -> elab ?call ~monad c) (expected_type ()) syntax
  | Text _ | Character _ | NameLit _ | DeclName | ResolvedName _ ->
      let v = match syntax with
        | Text s -> mk c (Str s)
        | Character i -> Recursor.app c "Char.ofNat" [] [nat c (Z.of_int i)]
        | NameLit id -> name_expr c id
        | DeclName -> name_expr c c.decl.name
        | ResolvedName id -> name_expr c (Scope.quoted c.env scope c.decl.line id)
        | _ -> assert false in
      (match expected with Some t when monad=None -> Application.coerce c ctx t v | _ -> v)
  | Panic (line,column,msg) ->
      let num i = Parser.Numeral (Z.of_int i) in
      global expected "panicWithPosWithDecl" [] [Text scope.module_name; Text c.decl.name;
                                                num line; num column; msg]
  | Hole ->
      let ty = expected_type () in
      (match pending with
       | Some ({contents=(Parser.Each _ | Parser.Scripts (_::_))} as goals) ->
           let script = match !goals with
             | Each script -> script
             | Scripts (script::rest) -> goals := Scripts rest; script
             | Scripts [] -> assert false in
           let proof = elaborate ?call scope c ctx (Some ty) script in
           expect c proof ty; proof
       | _ -> fail "unsolved goal %s" (show ty))
  | ProofBlock (id,script) ->
      (* Lean.Meta.AbstractNestedProofs. A public data definition can
         contain a proof built from private imports. Abstract its free
         locals, keeping the checked proof in the private module part. *)
      let p = elab ~binders ?monad ?root ?call ~hints ?residual c ctx expected script in
      (match lift,expected with
       | Some state,Some ty when state.Local_rec.abstract_proofs && state.root=c.decl.name && is_prop c ty ->
           Local_rec.proof state scope c ctx id ty p
       | _ -> p)
  | Refine (skeleton,scripts) ->
      let goals = ref scripts in
      let ty = expected_type () in
      let proof = elaborate ~pending:goals ?call scope c ctx (Some ty) skeleton in
      (match !goals with Scripts (_::_) -> fail "extra tactic after all goals were solved" | _ -> ());
      expect c proof ty; proof
  | Complete x ->
      let head,args = unapply [] x in
      (match head with
       | Ref (name,us) when Option.is_none (local ctx name) ->
           (match resolve name,String.rindex_opt name '.' with
            | Some n,_ -> global ~complete:true expected n us args
            | None,Some i when us=[] ->
                let part = String.sub name (i+1) (String.length name-i-1) in
                if part="mp" || part="mpr" then
                  projected ~complete:true args (required (String.sub name 0 i)) part
                else fail "unknown constant %s" name
            | _ -> fail "unknown constant %s" name)
       | Explicit (name,us) -> global ~complete:true ~explicit:true expected (required name) us args
       | _ -> local_apply ~complete:true (synth head) args)
  | Anonymous _ | Select _ ->
      let goal = expected_type () in
      let d,us,params = Inductive.ind_head c goal in
      let ctors = match d.kind with
        | Inductive k -> k.ctors | _ -> fail "expected inductive goal" in
      let index = match syntax with
        | Select i -> i
        | _ when List.length ctors = 1 -> 0
        | _ -> fail "anonymous constructor needs a single constructor" in
      let name = match List.nth_opt ctors index with
        | None -> fail "no such constructor of %s" d.name | Some name -> name in
      let n,count = match (lookup c name).kind with
        | Constructor k -> k.params,k.fields
        | _ -> fail "invalid constructor %s" name in
      (match syntax with
       | Select _ -> global ~complete:true expected name us []
       | Anonymous xs ->
           (* Anonymous constructor syntax supplies explicit fields only.
              Instance fields can depend on any earlier supplied field. *)
           let kinds = List.drop n (lookup c name).binders in
           let hidden = List.fold_left (fun n k -> if k=Explicit then n else n+1) 0 kinds in
           let count = count - hidden in
           let xs = if count >= 2 && List.length xs > count then
               List.take (count-1) xs @ [Parser.Anonymous (List.drop (count-1) xs)]
             else xs in
           if List.length xs <> count then fail "wrong number of fields of %s" name;
           if hidden>0 then global expected name us xs else
           let fn = apps c.a (mk c (Const (name,us))) (List.take n params) in
           Application.apply c ctx check fn xs
       | _ -> assert false)
  | Conditional (proof,condition,yes,no) ->
      let cond = synth condition in
      let prop = as_type cond in
      expect c prop (mk c (Sort Zero));
      let branch p want body = match proof with
        | None -> elab ?call c ctx want body,None
        | Some name ->
            let h = fresh c.a p in
            elab ?call c ((name,h)::ctx) want body,Some h in
      let close_branch x = function None -> x | Some h -> close c.a ~lambda:true [h] x in
      let yes,h = branch prop expected yes in
      let ty = match expected with Some t -> t | None -> infer c true yes in
      if Option.fold ~none:false ~some:(fun h -> Matcher.occurs h ty) h then
        fail "conditional result type depends on its hypothesis";
      let no,h' = branch (mk c (App (const c "Not",prop))) (Some ty) no in
      let u = sort c (infer c true ty) in
      let inst = Application.instance c ctx (mk c (App (const c "Decidable",prop))) in
      let name = if proof=None then "ite" else "dite" in
      apps c.a (mk c (Const (name,[u]))) [ty;prop;inst;close_branch yes h;close_branch no h']
  | Bounds ->
      (* get_elem_tactic first looks for a matching local hypothesis.
         For closed inequalities supply a checked decision proof. *)
      let ty = expected_type () in
      (match List.find_opt (fun (_,x) -> defeq c (infer c false x) ty) ctx with
       | Some (_,x) -> x
       | None ->
           let head,args = spine ty in
           check (beta c.a head args) Decide)
  | Decide ->
      let p = expected_type () in
      let inst = Application.instance c ctx (mk c (App (const c "Decidable",p))) in
      let proof = apps c.a (mk c (Const ("Eq.refl",[Level.Succ Zero])))
          [const c "Bool";const c "Bool.true"] in
      let v = apps c.a (const c "of_decide_eq_true") [p;inst;proof] in
      expect c v p; v
  | Named (id,_) -> fail "cannot resolve named argument %s here" id
  | Optional (ty,syntax) ->
      let ty = Option.map (fun t -> as_type (synth t)) ty in
      let v = elab ?call c ctx ty syntax in
      let ty = match ty with None -> infer c true v | Some t -> expect c v t; t in
      let u = sort c (infer c true ty) in
      Recursor.app c "optParam" [u] [ty;v]
  | BinderType -> fail "missing quantified variable"
  | Inferred _ -> fail "field inference outside a structure constructor"
  | Typed (x,ty) ->
      let v,target = match synth ty with
        | t -> let target = as_type t in check target x,target
        | exception (Failure _ as err) when c.fuel>0 ->
            (* The type being ascribed can have hidden arguments known
               only from the value, e.g. (it.toIter : Iter β). *)
            let v = synth x in
            v,as_type (ascribe err (infer c true v) ty) in
      ignore (sort c (infer c true target));
      expect c v target; v
  | Record (source,fields) ->
      let base = Option.map synth source in
      let expected = match base with
        | None -> expected_type ()
        | Some x -> infer c true x in
      let collection =
        if fields<>[] || source<>None || not (Env.is_class c.env "EmptyCollection") then None else
        try
          let value = global (Some expected) "EmptyCollection.emptyCollection" [] [] in
          expect c value expected;
          Some value
        with Failure _ when c.fuel>0 -> None in
      let literal () =
        (match List.find_opt (fun (_,x) -> x==expected) ctx with
         | Some (id,_) -> fail "record literal requires a structure, found type variable %s" id
         | None -> ());
        let d,us,params = Inductive.ind_head c expected in
        let names = match Env.fields c.env d.name with
          | Some names -> names
          | None -> fail "no structure metadata for %s" d.name in
        let seen = Hashtbl.create 8 in
        List.iter (fun (n,v) ->
          if not (List.mem n names) then fail "unknown field %s of %s" n d.name;
          if Hashtbl.mem seen n then fail "duplicate field %s" n;
          Hashtbl.add seen n v) fields;
        (* A method implementation with bare parameters lists only its
           explicit arguments. Recover the other binders from its projection. *)
        let method_body name v = match v with
          | Parser.Lambda (false,_,None,_) | Parser.Apply _ ->
              let rec insert kinds (v:Parser.term) : Parser.term = match kinds,v with
                | (Implicit|Strict)::ks,Apply _ ->
                    Lambda (false,"$implicit",None,insert ks v)
                | (Implicit|Strict|Instance as k)::ks,Lambda (false,_,None,_) ->
                    Lambda (k=Instance,"$implicit",None,insert ks v)
                | Explicit::ks,Lambda (false,id,None,b) ->
                    Lambda (false,id,None,insert ks b)
                | _ -> v in
              (match Env.find c.env (d.name ^ "." ^ name) with
               | Some proj -> insert (List.drop (List.length params+1) proj.binders) v
               | None -> v)
          | _ -> v in
        let given _ name dom = match Hashtbl.find_opt seen name with
          | Some v -> Some (check dom (method_body name v))
          | None -> Option.map (fun x ->
              Recursor.app c (d.name ^ "." ^ name) us (params @ [x])) base in
        let ctor = lookup c (d.name ^ ".mk") in
        let kinds = List.drop (List.length params) ctor.binders in
        let kind i = Option.value ~default:Explicit (List.nth_opt kinds i) in
        let missing name dom =
          let i = Option.get (List.find_index ((=) name) names) in
          if kind i = Instance then Application.instance c ctx dom
          else fail "missing field %s of %s" name d.name in
        (* Resolve omitted implicit fields together with later dependent
           arguments, as for anonymous constructors. Updates and defaults
           supply values of their own and must retain priority. *)
        let rec infer_fields hidden kinds = function
          | [] -> hidden
          | name::rest ->
              let k,ks = next_binder kinds in
              if Hashtbl.mem seen name then infer_fields hidden ks rest
              else k<>Explicit && Env.find c.env (Structure_fields.default_name d.name name)=None
                   && infer_fields (hidden || k=Implicit || k=Strict) ks rest in
        if base=None && List.length fields < List.length names && infer_fields false kinds names then
          let args = List.filter_map (fun name ->
            Option.map (fun v -> Parser.Named (name,method_body name v))
              (Hashtbl.find_opt seen name)) names in
          global (Some expected) ctor.name us args
        else Structure_fields.fill c d.name us params names ~given ~missing in
      (match collection with
       | None -> literal ()
       | Some value ->
           match literal () with
           | exception Failure _ when c.fuel>0 -> value
           | _ -> fail "ambiguous empty record and collection")
  | RawNat z -> nat c z
  | Numeral z ->
      let n = nat c z in
      (match expected with
       | None when Option.is_some (Env.find c.env "instOfNatNat") && Env.is_class c.env "OfNat" ->
           (* Default unconstrained numerals to Nat. Preserve the same
              literal syntax when this term later enters a signature. *)
           let inst = Recursor.app c "instOfNatNat" [] [n] in
           Recursor.app c "OfNat.ofNat" [Zero] [const c "Nat";n;inst]
       | Some ty when Env.is_class c.env "OfNat" ->
           let l = match Level.predecessor (sort c (infer c true ty)) with
             | Some l -> l | None -> fail "invalid numeral type %s" (show ty) in
           let inst = Application.instance c ctx (Recursor.app c "OfNat" [l] [ty;n]) in
           Recursor.app c "OfNat.ofNat" [l] [ty;n;inst]
       | _ -> n)
  | Universe u -> mk c (Sort u)
  | Match (generalizing,xs,alts) ->
      let leaf ctx call goal rhs = elab ?call c ctx (Some goal) rhs in
      let root = Option.map (fun (args,ty) -> List.rev args,ty) root in
      let values = List.map synth xs in
      let expected = match expected with
        | Some ty -> ty
        | None ->
            let synth ctx = elab ?call c ctx None in
            Matcher.result_type ~scope c ~synth ctx values alts
      in
      let tree = Matcher.compile ~scope ~fixed ~generalizing c ~leaf ~ctx ~root ~call ~expected values alts in
      (match lift with None -> tree | Some state -> Enum_match.lift state c syntax tree)
  | Intros next ->
      (* Lean's getIntrosSize traverses the telescope without unfolding. *)
      let rec introduce ctx goal = match goal.node with
        | Pi (dom,b) ->
            tick c;
            let x = fresh c.a (Recursor.domain dom) in
            let ctx = add_instance c ctx false dom x in
            let body = introduce (("$case",x)::ctx) (inst c.a b x) in
            mk c (Lam (dom,abstract c.a x body))
        | Let (dom,v,b) ->
            tick c;
            let x = fresh c.a dom in
            let ctx = add_instance c ctx false dom x in
            let body = introduce (("$case",x)::ctx) (inst c.a b x) in
            mk c (Let (dom,v,abstract c.a x body))
        | _ -> elab ~fixed ?call c ctx (Some goal) next
      in introduce ctx (expected_type ())
  | CaseGoals (steps,goals) ->
      (* Matcher.cases visits minor premises in constructor order. A chain
         of splits shares one sequence of bullets across all its leaves. *)
      let remaining = ref goals in
      let rec split ctx call goal = function
        | [] ->
            let script = match !remaining with
              | Each script -> script
              | Scripts [] -> fail "missing case proof"
              | Scripts (script::rest) -> remaining := Scripts rest; script in
            elab ?call c ctx (Some goal) script
        | (induction,x,ids)::rest ->
            let major = elab ?call c ctx None x in
            Matcher.cases ~scope ~induction ~forced:(generalized ctx ids) c ~ctx ~call ~expected:goal major
              (fun ctx call goal _ columns ->
                let ctx = List.fold_left (fun ctx x -> ("$case",x)::ctx) ctx columns in
                split ctx call goal rest)
      in
      let proof = split ctx call (expected_type ()) steps in
      (match !remaining with Scripts (_::_) -> fail "extra case proof" | _ -> proof)
  | Cases (induction,x,ids,alts) ->
      let leaf ctx call goal rhs = elab ?call c ctx (Some goal) rhs in
      let major = synth x in
      let _,parent,_,ctors,_ = Matcher.family c major in
      if Matcher.decision_cases c parent induction then begin
        let scripts = List.map (function
          | [Parser.Pattern ((("isTrue"|"isFalse") as s),fields)],rhs ->
              let id = match fields with
                | [] | [Parser.Pattern ("_",[])] -> "$case"
                | [Parser.Pattern (id,[])] -> id
                | _ -> fail "%s expects at most one proof binder" s in
              "Decidable." ^ s,(id,rhs)
          | _ -> fail "expected isFalse or isTrue") alts in
        if List.length scripts <> 2 then fail "expected two Decidable alternatives";
        Matcher.cases ~scope c ~ctx ~call ~expected:(expected_type ()) major
          (fun ctx call goal name fields ->
            match List.assoc_opt name scripts,fields with
            | Some (id,rhs),[proof] -> leaf ((id,proof)::ctx) call goal rhs
            | _ -> fail "missing alternative for %s" name)
      end else begin
        List.iter (function
          | [Parser.Pattern (s,_)],_ when List.mem (parent ^ "." ^ s) ctors -> ()
          | _ -> fail "expected a case name for %s" parent) alts;
        Matcher.compile ~scope ~induction ~forced:(generalized ctx ids) c ~leaf ~ctx ~root:None ~call
          ~expected:(expected_type ()) [major] alts
      end
  | ListLit _ | Cons _ ->
      let from_list ty =
        let d,us,args = Inductive.ind_head c ty in
        match d.name,us,args with
        | "List",[u],[a] -> a,u
        | _ -> fail "expected a list type" in
      let element,level = match expected with
        | Some ty -> from_list ty
        | None ->
            let first = match syntax with
              | ListLit (x::_) | Cons (x,_) -> x
              | _ -> fail "cannot infer the type of an empty list"
            in
            (match synth first with
             | v ->
                 let a = infer c true v in
                 (match Level.normalize (sort c (infer c true a)) with
                  | Succ u -> a,u
                  | _ -> fail "list elements must have a type in Type")
             | exception (Failure _ as ex) when c.fuel>0 ->
                 (* An anonymous head needs the element type of the tail. *)
                 match syntax with
                 | Cons (_,tail) -> from_list (infer c true (synth tail))
                 | _ -> raise ex)
      in
      let list = mk c (App (mk c (Const ("List",[level])),element)) in
      let ctor name = mk c (App (mk c (Const ("List." ^ name,[level])),element)) in
      let cons x xs = apps c.a (ctor "cons") [check element x;xs] in
      (match syntax with
       | ListLit xs -> List.fold_right cons xs (ctor "nil")
       | Cons (x,xs) -> cons x (check list xs)
       | _ -> assert false)
  | Ref _ | Explicit _ | Dot _ | Apply _ | Field _ ->
      let head,args = unapply [] syntax in
      let apply fn = Application.apply c ctx check fn args in
      let v = match head,call with
       | Ref (s,[]),Some info when Scope.self scope c.decl.name s && Option.is_none (local ctx s) ->
           recursive_call c info check args
       | (Ref (s,_) | Explicit (s,_)),_ when
           (match lift with
            | Some state when c.decl.name<>state.Local_rec.root ->
                Scope.self scope c.decl.name s && Option.is_none (local ctx s)
            | _ -> false) ->
           fail "unguarded recursive reference to %s" c.decl.name
       | (Ref (s,[]) | Explicit (s,[])),_ when
           (match lift,List.assoc_opt s ctx with
            | Some state,Some x -> Ids.mem state.Local_rec.calls x.id
            | _ -> false) ->
           let head_value = List.assoc s ctx in
           let d = Ids.find (Option.get lift).Local_rec.calls head_value.id in
           let synth hints = elab ?call ~hints c ctx None in
           Application.elaborate c ctx ~synth ~check ~expected ?monad ?residual ~head:head_value
             ~explicit:(match head with Explicit _ -> true | _ -> false) d [] args
       | Ref (s,us),_ ->
           (match local ctx s,us with
            | Some (x,parts),[] -> fields x parts args
            | _ when us <> [] -> global expected (required s) us args
            | _ ->
                (* A global receiver can itself be a qualified name. *)
                let rec receiver prefix parts = match resolve prefix,parts with
                  | Some n,[] -> global expected n [] args
                  | Some n,[("mp" | "mpr") as part] ->
                      projected args n part
                  | Some n,_ -> fields (global None n [] []) parts args
                  | None,_ ->
                      match String.rindex_opt prefix '.' with
                      | None -> fail "unknown constant %s" s
                      | Some i ->
                          let part = String.sub prefix (i+1) (String.length prefix-i-1) in
                          receiver (String.sub prefix 0 i) (part::parts)
                in
                (match Scope.alternatives ~env:c.env scope exists s with
                 | [] -> receiver s []
                 | [id] -> global expected id [] args
                 | names -> overloaded s names args))
       | Explicit (s,[]),_ when List.mem_assoc s ctx ->
           local_apply ~explicit:true ~complete:false (List.assoc s ctx) args
       | Explicit (s,us),_ -> global ~explicit:true expected (required s) us args
       | Field ((Ref (s,[]) as r),(("1"|"2") as part)),_ when local ctx s=None ->
           (match resolve s with
            | Some n -> projected args n part
            | None -> fields (synth r) [part] args)
       | Field ((Apply _ as r),("mp"|"mpr" as part)),_ ->
           (match unapply [] r with
            | Ref (id,[]),before when local ctx id=None ->
                (match Option.bind (resolve id) (Env.find c.env) with
                 | Some d when Constraints.head_name (Synth_instance.result_type d.ty)=Some "Iff" ->
                     projected (before @ args) d.name part
                 | _ -> fields (synth r) [part] args)
            | _ -> fields (synth r) [part] args)
       | Field (r,part),_ -> fields (synth r) [part] args
       | Dot name,_ ->
           (* In a function position, e.g. .ok : α → Except ε α, the
              result type determines the namespace. Keep the original
              target when solving arguments so no opened local escapes. *)
           let binders,result = Recursor.binders c ~reduce:true (expected_type ()) in
           let d,us,xs = Inductive.ind_head c result in
           let ctor = d.name ^ "." ^ name in
           (match (lookup c ctor).kind with
            | Constructor k when k.parent = d.name && binders<>[] ->
                global expected ctor us args
            | Constructor k when k.parent = d.name ->
                let fn = apps c.a (mk c (Const (ctor,us))) (List.take k.params xs) in
                if List.exists (function Parser.Named _ -> true | _ -> false) args ||
                   Application.needs_context expected args (infer c false fn) then global expected ctor us args
                else apply fn
            | Definition _ | Theorem _ | Opaque _ | Axiom -> global expected ctor [] args
            | _ -> fail "unknown constructor %s" ctor)
       | Lambda _,_ ->
           let hints = List.map (fun x -> infer c true (synth x)) args in
           apply (elab ~hints ?call c ctx None head)
       | _ -> apply (synth head) in
      (match expected with
       | Some t when monad=None && not hint -> Application.coerce c ctx t v
       | _ -> v)
  | Lambda (is_instance,s,ty,body) ->
      let goal = Option.map (pi c) expected in
      let dom = match ty,goal with
        | Some (Optional _ | BinderType),Some (d,_) -> Recursor.domain d
        | Some BinderType,None -> infer_binder s body
        | Some t,_ -> as_type (synth t)
        | None,Some (d,_) -> d
        | _ -> (match hints with t::_ -> t | [] -> fail "missing type for %s" s)
      in
      let x = fresh c.a (Recursor.domain dom) in
      remember_binders c x ty;
      let want = Option.map (fun (_,b) -> inst c.a b x) goal in
      (* The telescope also exists when the result type is inferred
         and no structural recursion root is available. *)
      let kind,binders = Env.next_binder binders in
      Option.iter (fun state ->
        Ids.replace state.Local_rec.kinds x.id (if is_instance then Instance else kind)) lift;
      let root = Option.map (fun (xs,t) -> x::xs,t) root in
      let ctx = add_instance c ctx is_instance dom x in
      let fixed = if is_instance then x::fixed else fixed in
      let body = elab ~fixed ~binders ?root ?call ?residual ~hints:(List.drop 1 hints) c ((s,x)::ctx) want body in
      mk c (Lam (dom,abstract c.a x body))
  | Forall (kind,s,ty,body) ->
      let is_instance = kind=Instance in
      let dom = match ty with
        | BinderType -> infer_binder s body
        | Inferred value ->
            Structure_fields.infer_field c ~synth:(fun ctx -> elab c ctx None) ctx value body
        | _ -> as_type (synth ty) in
      let x = fresh c.a (Recursor.domain dom) in
      remember_binders c x (Some ty);
      let ctx = add_instance c ctx is_instance dom x in
      let body = elab ?call c ((s,x)::ctx) None body in
      mk c (Pi (dom,abstract c.a x body))
  | LetRec (helpers,body) ->
      let state = match lift with
        | Some state -> state | None -> fail "let rec requires a declaration body" in
      let prefix = Local_rec.parent state c.decl.name ^ "." in
      let child = {scope with prefixes=prefix::scope.prefixes} in
      let add ctx (h:Parser.helper) =
        let name = prefix ^ h.short in
        let labels = Parser.labels (Option.value ~default:h.implementation h.signature_) in
        let header = {c.decl with name;labels;binders=h.kinds} in
        let ctx = List.filter (fun (n,_) -> n<>h.short) ctx in
        let inner = {c with decl=header} in
        let fn = Fun.protect ~finally:(fun () -> c.fuel <- inner.fuel) (fun () ->
          let ty = match h.signature_ with
            | Some t -> Some (elaborate child inner ctx None t)
            | None -> Local_rec.infer_equations inner ctx
                ~synth:(elaborate scope inner ctx None) h body expected in
          let root = Option.map (fun t -> [],t) ty in
          let value = elaborate ~binders:h.kinds ?root child inner ctx ty h.implementation in
          let actual = infer inner true value in
          let ty = match ty with
            | None -> actual
            | Some ty -> expect inner value ty; ty in
          let local = {header with ty;params=[]} in
          Local_rec.register state child inner ctx local value) in
        (h.short,fn)::ctx in
      let ctx = List.fold_left add ctx (Local_rec.ordered helpers) in
      elab ~binders ?monad ?residual ?root ?call ~hints c ctx expected body
  | LetIn (s,annotation,value,body) ->
      let ty = Option.map synth annotation in
      let v = elab ?call c ctx ty value in
      let dom = match ty with None -> infer c true v | Some t -> t in
      let x = fresh c.a dom in
      (* Keep the let in the emitted term, but make its value available
         for conversion while elaborating subsequent dependent bindings.
         Only the fresh local has this definition. *)
      let defs = match c.local_defs with
        | Some defs -> defs
        | None -> let defs = Ids.create 8 in c.local_defs <- Some defs; defs in
      Ids.add defs x.id v;
      remember_binders c x annotation;
      let ctx = add_instance c ctx false dom x in
      let b = elab ~fixed:(x::fixed) ?call c ((s,x)::ctx) expected body in
      mk c (Let (dom,v,abstract c.a x b))
  | Transport (eq,value) ->
      let proof = synth eq in
      let u,ty,l,r = Tactic.equality c (infer c true proof) in
      let z = fresh c.a ty in
      (* With an expected type abstract the destination. Otherwise the
         supplied term gives the source and determines the motive. *)
      let target,base = match expected with
        | Some t -> t,None
        | None -> let v = synth value in infer c true v,Some v in
      let pattern x = Tactic.replace c x z target in
      let family = pattern (if base=None then r else l) in
      let x,y,h,family = if Unify.occurs z family then l,r,proof,family else
        let family = pattern (if base=None then l else r) in
        if not (Unify.occurs z family) then fail "neither endpoint occurs in the transport type";
        r,l,Recursor.app c "Eq.symm" [u] [ty;l;r;proof],family in
      let dom = Tactic.replace c z x family in
      let v = match base with Some v -> v | None -> check dom value in
      expect c v dom;
      let e = fresh c.a (Recursor.app c "Eq" [u] [ty;x;z]) in
      let motive = close c.a ~lambda:true [z;e] family in
      let level = sort c (infer c true family) in
      Recursor.app c "Eq.rec" [level;u] [ty;x;motive;v;y;h]
  | Equality (x,y) ->
      let x = synth x in
      let ty = infer c true x in
      let u = sort c (infer c false ty) in
      apps c.a (mk c (Const ("Eq",[u]))) [ty;x;check ty y]
  | SplitIf (condition,yes,no) ->
      let id,p = match condition with
        | Some (id,p) ->
            let p = synth p in
            expect c p (mk c (Sort Zero));
            let inst = Application.instance c ctx (mk c (App (const c "Decidable",p))) in
            id,Some (p,inst)
        | None -> "$case",None in
      let branch positive h goal =
        elab ?call c ((id,h)::ctx) (Some goal) (if positive then yes else no) in
      Tactic.split c ~branch p (expected_type ())
  | Rename (id,next) ->
      (match ctx with
       | ("$case",h)::rest -> elab ?call c ((id,h)::rest) expected next
       | _ -> fail "no unnamed case hypothesis")
  | Unfold (id,next) ->
      check (Tactic.unfold c (required id) (expected_type ())) next
  | Change (ty,next) ->
      let goal = match ty with
        | Equality ((Ref ("_",[]) as l),r) | Equality (l,(Ref ("_",[]) as r)) ->
            let u,a,x,y = Tactic.equality c (expected_type ()) in
            let side old = function Parser.Ref ("_",[]) -> old | t -> check a t in
            Recursor.app c "Eq" [u] [a;side x l;side y r]
        | _ -> synth ty in
      ignore (sort c (infer c true goal));
      if not (defeq c goal (expected_type ())) then fail "change requires a definitionally equal goal";
      check goal next
  | Trivial ->
      (* Init.Tactics expands trivial into alternatives. In particular
         rfl builds a candidate whose type still needs to be checked. *)
      let rec solve goal =
        tick c;
        let rec attempt = function
          | [] -> fail "trivial failed to close %s" (show goal)
          | tactic::rest ->
              (try
                 let proof = check goal tactic in
                 expect c proof goal; proof
               with Failure _ when c.fuel>0 -> attempt rest) in
        match spine (whnf c goal) with
        | {node=Const ("True",_);_},[] -> const c "True.intro"
        | {node=Const ("And",_);_},[p;q] ->
            (try Recursor.app c "And.intro" [] [p;q;solve p;solve q]
             with Failure _ when c.fuel>0 -> attempt [Assumption;Contradiction;Decide])
        | _ -> attempt [Assumption;Refl;Contradiction;Decide] in
      solve (expected_type ())
  | Contradiction -> Tactic.contradiction c ctx (expected_type ())
  | Injection (id,names,next) ->
      let p = match List.assoc_opt id ctx with
        | Some p -> p | None -> fail "unknown hypothesis %s" id in
      let used = ref false in
      let intro eqs =
        used := true;
        let rec add ctx ids = function
          | [] -> if ids<>[] then fail "too many identifiers for injection" else ctx
          | h::hs ->
              let n,rest = match ids with [] -> "$case",[] | n::ns -> n,ns in
              add ((n,h)::ctx) rest hs in
        let ctx = add (List.remove_assoc id ctx) names eqs in
        let goal = expected_type () in
        match List.find_opt (fun (_,x) -> defeq c (infer c false x) goal) ctx,next with
        | Some (_,proof),None -> proof
        | Some _,Some _ -> fail "injection closed the goal"
        | None,None -> fail "unsolved goal after injection"
        | None,Some body -> elab ?call c ctx expected body in
      let value = Tactic.injection c ~intro p (expected_type ()) in
      if not !used && (names<>[] || next<>None) then fail "injection closed the goal";
      value
  | Rcases (p,patterns,goals) ->
      let leaf ctx call goal body = elab ?call c ctx (Some goal) body in
      let annotation ctx ty = as_type (elab ?call c ctx None ty) in
      Tactic.rcases ~scope ~fixed c ~ctx ~call ~annotation ~leaf (Option.map synth p)
        patterns goals (expected_type ())
  | Simpa (only,ids,proof) ->
      let simplify = Tactic.simplify c ctx ~only ~resolve:required ~synth ids in
      simplify None (expected_type ()) (fun _ goal ->
        let use p =
          let ty = infer c true p in
          if defeq c ty goal then p else
          simplify (Some p) ty (fun value ty ->
            if not (defeq c ty goal) then
              fail "simpa obtained %s, expected %s" (show ty) (show goal);
            Option.get value) in
        match proof with
        | Some t ->
            (* Anonymous constructors and implicit theorem arguments
               can require the simplified target as an expected type. *)
            (match synth t with
             | p -> use p
             | exception Failure _ when c.fuel>0 ->
                 let p = try check goal t with Failure msg ->
                   fail "simpa using at %s: %s" (show ~depth:8 goal) msg in
                 use p)
        | None ->
            match List.assoc_opt "this" ctx with
            | Some p -> (try use p with Failure _ when c.fuel>0 -> Tactic.finish_simp c ctx goal)
            | None -> Tactic.finish_simp c ctx goal)
  | SimpAll (only,ids,next) ->
      let ids = Parser.AllHyps::ids in
      Tactic.simplify_context c ~only ~resolve:required ~synth ids ctx (expected_type ()) (fun ctx ->
        elab ?call c ctx expected (Parser.Simp (only,ids,None,next)))
  | Simp (only,ids,None,Refl) when (match (expected_type ()).node with Pi _ -> true | _ -> false) ->
      (* Open an outer forall before simplifying. Proof-producing
         rewrites must never use a loose bound variable as a target. *)
      let dom,b = pi c (expected_type ()) in
      let x = fresh c.a dom in
      let target = inst c.a b x in
      let proof =
        try elab ?call c (("$simp",x)::ctx) (Some target) syntax with
        | Failure _ as original when c.fuel>0 && b.loose=0 && is_prop c dom ->
            (* A nondependent premise can simplify to the conclusion
               itself or to False. Keep the transported proof. *)
            Tactic.simplify c ctx ~only ~resolve:required ~synth ids (Some x) dom
              (fun h ty ->
                if defeq c ty target then Option.get h
                else if defeq c ty (const c "False") then
                  Recursor.app c "False.elim" [sort c (infer c true target)]
                    [target;Option.get h]
                else raise original) in
      close c.a ~lambda:true [x] proof
  | Simp (only,ids,loc,next) ->
      let hyp,goal = match loc with
        | None -> None,expected_type ()
        | Some (id,_) ->
            match List.assoc_opt id ctx with
            | Some h -> Some h,infer c true h
            | None -> fail "unknown hypothesis %s" id in
      Tactic.simplify c ctx ~only ~resolve:required ~synth ids hyp goal (fun value goal ->
        match loc,value with
        | Some (id,true),Some h when not only || defeq c goal (const c "False") ->
            Tactic.contradiction c [id,h] (expected_type ())
        | Some (id,_),Some h ->
            let x = fresh c.a goal in
            let body = elab ?call c ((id,x)::ctx) expected next in
            mk c (Let (goal,h,abstract c.a x body))
        | None,None when next=Refl -> Tactic.finish_simp c ctx goal
        | None,None -> check goal next
        | _ -> assert false)
  | Rewrite (rules,next) ->
      let obligations = ref [] in
      let solutions = ref [] in
      let rec rewrite next rules goal = match rules with
        | [] when !obligations=[] -> check goal next
        | [] ->
            (* Reflexivity may identify proof arguments embedded in the
               rewritten side, e.g. the bound proof of an array access. *)
            (match spine (whnf c goal) with
             | {node=Const ("Eq",[u]);_},[ty;l;r] when defeq c l r ->
                 let assign a b =
                   try Unify.solve c !obligations [] a b
                   with Unify.Mismatch -> [] in
                 let inferred = assign l r @ assign r l in
                 let unsolved = List.filter (fun h ->
                   match Unify.find inferred h with
                   | Some v when not (List.exists (fun x -> Unify.occurs x v) !obligations) ->
                       expect c v (local_type h);
                       solutions := (h,v)::!solutions; false
                   | _ -> true) !obligations in
                 (match unsolved with
                  | [] -> ()
                  | [h] ->
                      let dom = local_type h in
                      let v = check dom next in
                      expect c v dom;
                      solutions := (h,v)::!solutions
                  | hs -> fail "rw left %d side goals" (List.length hs));
                 Recursor.app c "Eq.refl" [u] [ty;l]
             | _ ->
                 match next with
                 | Parser.Rewrite (more,tail) -> rewrite tail more goal
                 | _ -> fail "rw left an open main goal and side goals")

        | (backward,p)::ps ->
            let rule = match p with
              | Parser.Ref (s,[]) when local ctx s = None && resolve s <> None ->
                  Tactic.Lemma (lookup c (required s),[])
              | _ ->
                  match synth p with
                  | v -> Tactic.Proof v
                  | exception (Failure _ as ex) when c.fuel>0 ->
                      match unapply [] p with
                      | Ref (s,[]),args when local ctx s=None && resolve s<>None ->
                          Tactic.partial_rule ~check (lookup c (required s)) synth args
                      | _ -> raise ex in
            match rule with
            | Lemma (({kind=Definition _;_} as d),[]) when not backward ->
                rewrite next ps (Tactic.equation c d ~all:false goal)
            | _ -> Tactic.rewrite ~obligations ~instances:ctx c ~backward rule goal (rewrite next ps)
      in
      let proof = rewrite next rules (expected_type ()) in
      Matcher.replace c !solutions proof
  | Refl ->
      let h,args = spine (whnf c (expected_type ())) in
      (match h.node,args with
       | Const ("Eq",us),[ty;x;_] -> apps c.a (mk c (Const ("Eq.refl",us))) [ty;x]
       | _ -> fail "rfl requires an equality goal")
  | Assumption ->
      let ty = expected_type () in
      (match List.find_opt (fun (_,x) -> defeq c (infer c false x) ty) ctx with
       | Some (_,x) -> x
       | None -> fail "no matching assumption")

let declaration ~requested ~origin ~fuel ~old_type a env line vs (cmd : Parser.command) =
  let declared = cmd.scope.universes in
  let cmd,vs,equations = Auto_bound.parameters a env line cmd vs in
  let name = cmd.name and params = cmd.params @ cmd.scope.universes in
  if Names.mem name env.names then fail "duplicate declaration %s" name;
  if List.length params <> List.length (List.sort_uniq String.compare params)
  then fail "duplicate universe parameter";
  let labels = Option.fold ~none:[] ~some:Parser.labels cmd.ty in
  let header = { name; params; labels; domains=[];body_binders=[];synth_order=[]; binders=cmd.binders; ty = make a (Sort Zero); kind = Axiom; line } in
  let c = { (checker ~fuel env header) with a } in
  let vs = List.fold_left (fun vs (id,domains,eq) ->
    if List.exists (fun (n,_,_) -> n=id) vs then vs else
    let outer = a.locals in
    let resolve n = Scope.resolve ~env cmd.scope (fun name ->
      match Env.find env name with Some d -> d.line<line | None -> false) n in
    try
      let ctx = List.fold_right (fun (n,syntax) ctx ->
        let ty = elab cmd.scope c ctx None syntax in
        let x = fresh a (Recursor.domain ty) in
        (n,x)::add_instance c ctx false ty x) domains (Section.context vs) in
      let probe hints = elab ~hints cmd.scope c ctx in
      let ty = Quantifier.domain c ctx ~resolve ~elab:probe id eq in
      (* An auto-bound parameter precedes the explicit telescope. *)
      if ty.top>outer then vs else (id,Implicit,fresh a ty)::vs
    with Failure _ when c.fuel>0 -> vs) vs equations in
  let ctx = Section.context vs in
  let ty = Option.map (elab cmd.scope c ctx None) cmd.ty in
  (* A proof-only edit with the same closed statement may retain the
     exact type node. Consumers of the theorem never look at its proof. *)
  let ty = match old_type,ty with
    | Some old,Some ty when Term.same old ty -> Some old
    | _ -> ty in
  let header,c = if Parser.anonymous cmd then
      let ty = match ty with Some t -> t | None -> fail "anonymous instance needs a type" in
      let name = Decl_name_gen.generate ~origin c cmd.scope ty in
      let header = {header with name} in
      header,{c with decl=header}
    else header,c in
  let theorem = cmd.kind = "theorem" in
  let vs,ctx = if theorem then
    let selected = Section.select ~theorem ~included:cmd.scope.included ~omitted:cmd.scope.omitted vs (Option.to_list ty) in
    selected,Section.context selected
    else vs,ctx in
  let root = Option.map (fun t -> [],t) ty in
  let residual = if ty=None then Some (ref ([],[])) else None in
  let lift = if cmd.auxiliaries=[] then None else
    let abstract_proofs = cmd.scope.owner<>None && cmd.scope.public &&
      (cmd.kind="instance" || cmd.scope.expose) && not theorem &&
      not (Option.fold ~none:false ~some:(is_prop c) ty) in
    Some (Local_rec.create ~abstract_proofs {cmd with name=header.name} vs) in
  let value = Option.map (elab ?lift ~binders:cmd.binders ~macro:(cmd.inline_attr=Some MacroInline) ?residual ?root cmd.scope c ctx ty) cmd.value in
  (* optParam belongs on the declaration type. Infer the result under
     ordinary lambda binders, so returning an optional argument doesn't
     propagate its default into the result type. *)
  let rec inferred v = match v.node with
    | Lam (dom,b) ->
        let plain = Recursor.domain dom in
        let x = fresh a plain in
        let ty,body = inferred (inst a b x) in
        make a (Pi (dom,abstract a x ty)),make a (Lam (plain,abstract a x body))
    | _ -> infer c true v,v in
  let rec has_optional = function
    | Parser.Lambda (_,_,Some (Optional _),_) -> true
    | Lambda (_,_,_,b) -> has_optional b
    | _ -> false in
  let ty,value = match ty,value,cmd.kind with
    | Some t,_,_ -> t,value
    | None,Some v,"def" when has_optional (Option.get cmd.value) ->
        let t,v = inferred v in t,Some v
    | None,Some v,"def" -> infer c true v,value
    | _ -> fail "declaration needs a type"
  in
  let ty = if cmd.ty=None then Equation.reduce_type c ty else ty in
  let ds,ty,value = match lift with
    | None -> [],ty,value
    | Some state ->
        let resolve = Local_rec.resolve state a in
        let ds = Local_rec.finish state line in
        if List.length ds > List.length cmd.auxiliaries then fail "too many auxiliary declarations";
        ds,resolve ty,Option.map resolve value in
  let vs = if theorem then vs else
    Section.select ~theorem ~included:[] ~omitted:[] vs (ty::Option.to_list value) in
  let labels,binders = match residual with
    | None -> labels,cmd.binders
    | Some r ->
        let names = Parser.labels (Option.get cmd.value) in
        let tail,kinds = !r in
        let prefix = cmd.binders in
        let binders = if kinds=[] then prefix else
          prefix @ List.init (List.length names - List.length prefix) (fun _ -> Explicit) @ kinds in
        names @ tail,binders in
  let scope = if theorem then Section.theorem_levels declared cmd.scope ty else cmd.scope in
  let binders,ty,value = Section.close_decl a vs binders ty value in
  let params = Section.parameters scope cmd.params ty value in
  let kind = match cmd.kind,value with
    | "axiom",None -> Axiom
    | "theorem",Some v -> Theorem v
    | "instance",Some v when is_prop c ty -> Theorem v
    | "opaque",Some v -> Opaque v
    | ("def"|"instance"),Some v -> Definition ((if cmd.abbrev then max_int else 1),v)
    | _ -> fail "invalid declaration"
  in
  let labels = List.fold_left (fun acc (name,_,_) -> name::acc) labels vs in
  let rec result_kinds = function
    | Parser.Lambda (_,_,_,b) -> result_kinds b
    | t -> pi_kinds t in
  let body_binders = match kind,cmd.value with
    | Definition _,Some syntax -> result_kinds syntax
    | _ -> [] in
  let rec nested = function
    | Parser.Forall (_,_,dom,b) | Lambda (_,_,Some dom,b) ->
        Env.domain_cons (pi_kinds dom) (nested b)
    | Lambda (_,_,None,b) -> Env.domain_cons [] (nested b)
    | _ -> [] in
  let domains = match cmd.ty,cmd.value with
    | Some t,_ | None,Some t -> nested t
    | _ -> [] in
  let domains = List.fold_left (fun ds _ -> Env.domain_cons [] ds) domains vs in
  let d = {header with kind;ty;binders;params;labels;body_binders;domains} in
  let rules = if theorem && cmd.simp_attr<>None then Simp_index.auxiliary c d else [] in
  if theorem && cmd.scope.public && cmd.scope.owner<>None then
    requested := List.rev_map (fun (d:decl) -> d.name) c.equation_defs;
  ds @ (d::(Structural_helpers.for_definition c cmd d @ rules))

let extend env ds =
  let names = List.fold_left (fun names d ->
    if Names.mem d.name names then fail "duplicate declaration %s" d.name;
    Names.add d.name d names) env.names ds in
  {env with names}

(* Lean.Elab.MutualInductive skips SizeOf and injectivity for classes.
   The scheduler and generator must agree on which names to reserve. *)
let has_constructor_helpers (cmd : Parser.command) =
  cmd.kind <> "class" && cmd.scope.owner<>None && List.length cmd.inductives=1

let inductive ~support ~fuel a env line (cmd : Parser.command) =
  let open Parser in
  let group = cmd.inductives in
  let first = List.hd group in
  let all = List.map (fun t -> t.type_name) group in
  let params = Section.inductive_params cmd in
  if List.length params <> List.length (List.sort_uniq String.compare params)
  then fail "duplicate universe parameter";
  let num_params = first.arity in
  let make_decl name kind ty : Env.decl =
    let binders = match kind with Constructor _ -> Env.hidden num_params | _ -> [] in
    {name;kind;params;binders;labels=[];domains=[];body_binders=[];synth_order=[];ty;line} in
  let context env name kind =
    let header = make_decl name kind (make a (Sort Zero)) in
    { (checker ~fuel env header) with a }
  in
  (* Lean.Elab.MutualInductive.inferResultingUniverse. For one family
     without a result annotation, start with Type, then specialize the
     header and constructor applications at the inferred level. *)
  let infer_result = first.infer_result && List.length group=1 in
  let build level =
    let types = List.map (fun t ->
      if t.universes <> first.universes || t.arity <> num_params then
        fail "all mutual types must have the same parameters";
      let c = context env t.type_name Axiom in
      let rec result = function
        | Forall (k,x,ty,b) -> Forall (k,x,ty,result b)
        | _ -> Universe level in
      let signature = if t.infer_result then result t.signature else t.signature in
      let ty = elab cmd.scope c [] None signature in
      ignore (sort c (infer c true ty));
      let xs,result = Recursor.binders c ~reduce:true ty in
      ignore (sort c result);
      let indices = List.length xs - num_params in
      let kind = Inductive {params=num_params;indices;ctors=List.map fst t.constructors;
                             recursive=false;reflexive=false;nested=0;all} in
      {(make_decl t.type_name kind ty) with binders=t.parameters;labels=Parser.labels t.signature}) group in
    (* The constructors see only the new types. The generator can then
       refer to the constructors but has no user-provided reduction rules. *)
    let typed = extend env types in
    let bounds = ref [] in
    let ctors = List.concat_map (fun t ->
      let parent = t.type_name in
      List.mapi (fun index ((s,syntax),kinds) ->
        let kind fields = Constructor {parent;params=num_params;index;fields} in
        let c = context typed s (kind 0) in
        let ty = elab cmd.scope c [] None syntax in
        ignore (sort c (infer c true ty));
        let fields,_ = Recursor.binders c ~reduce:false ty in
        let n = List.length fields - num_params in
        if n < 0 then fail "constructor %s is missing parameters" s;
        if infer_result then List.iter (fun x ->
          bounds := (sort c (infer c false (local_type x)), local_type x) :: !bounds)
          (List.drop num_params fields);
        let binders = Env.inferred_parameters num_params t.parameters @ kinds in
        {(make_decl s (kind n) ty) with binders;labels=Parser.labels syntax}) (List.combine t.constructors t.ctor_binders)) group in
    types,typed,ctors,!bounds in
  let base = Level.Succ Level.Zero in
  let types,typed,ctors,bounds = build base in
  let types,typed,ctors =
    if not infer_result || bounds=[] then types,typed,ctors else
    let bound = List.fold_left (fun u (v,_) -> Level.maximum u v) Level.Zero bounds in
    let recursive = lazy (let occurs = Recursor.contains_family all in
      List.exists (fun (_,field) -> occurs field) bounds) in
    let level = if List.length ctors=1 && Level.zero bound && not (Lazy.force recursive)
      then Level.Zero
      else Level.normalize (Level.maximum base bound) in
    if Level.equal level base then types,typed,ctors else
    let types,typed,ctors,_ = build level in
    types,typed,ctors in
  let available = extend typed ctors in
  let c = context available (first.type_name ^ ".rec")
      (Recursor {params=num_params;indices=0;prefix=0;motives=0;minors=0;k=false;rules=[];all}) in
  let extras = ref [] and cursor = ref line in
  let auxiliary (d:Env.decl) = incr cursor; extras := {d with line= !cursor} :: !extras in
  let (recursive,reflexive,nested),recs = Recursor.generate ~auxiliary
      ~cases_on:support.No_confusion.cases_on ~construct:(No_confusion.generate support) c all in
  let types = List.map (fun (d:Env.decl) -> match d.kind with
    | Inductive k -> {d with kind=Inductive {k with recursive;reflexive;nested}}
    | _ -> assert false) types in
  let block = types @ ctors @ Array.to_list recs @ List.rev !extras in
  let line = !cursor in
  let helpers ~line get_env = match types with
    | [({kind=Inductive {indices=0;recursive=false;_};_} as owner)]
      when has_constructor_helpers cmd ->
        Constructor_helpers.generate ~fuel ~line ~record:(first.projections<>[])
          a (get_env ()) owner ctors
    | _ -> [] in
  if first.projections = [] then
    block @ helpers ~line:(line+1) (fun () -> extend env block)
  else
  let env = extend env block in
  let owner = List.hd types in
  let levels = List.map (fun p -> Level.Param p) params in
  (* Walk the constructor once. Lean uses named projections for earlier
     fields in dependent result types. Kernel inference checks their
     equivalence to primitive projections when validating the block. *)
  let prior = ref env in
  let ps,_ = Inductive.bind c num_params owner.ty in
  let self = fresh a (apps a (mk c (Const (owner.name,levels))) ps) in
  let remaining = ref (Recursor.specialize_params c (List.hd ctors) levels ps) in
  let projections = List.mapi (fun index field ->
    let name = owner.name ^ "." ^ field in
    let header = {owner with name;kind=Axiom;line=line+index+1} in
    let c = { (checker ~fuel !prior header) with a } in
    let value = close a ~lambda:true (ps @ [self]) (mk c (Proj (owner.name,index,self))) in
    ignore (infer c true value);
    let dom,b = pi c !remaining in
    remaining := (if b.loose=0 then b else
      inst a b (Recursor.app c name levels (ps @ [self])));
    let ty = close a ~lambda:false (ps @ [self]) dom in
    let tail = List.nth first.field_binders index in
    let receiver = if cmd.kind = "class" then Instance else Explicit in
    (* Lean.Expr.inferImplicit with considerRange. A class receiver
       is implicit, so a parameter used only by that receiver can stay
       explicit. Follow dependencies through other implicit arguments. *)
    let binders = if receiver=Explicit then
        Env.inferred_parameters num_params first.parameters @ Env.cons receiver tail
      else
        let xs,result = Recursor.binders c ~reduce:false ty in
        let rec annotate ks = function
          | [] -> []
          | x::xs -> let k,ks = Env.next_binder ks in (x,k)::annotate ks xs in
        let parameters,rest = List.take num_params xs,List.drop num_params xs in
        let visible x ts = List.exists (Matcher.occurs x) ts in
        let determining = List.fold_right (fun (x,k) ts ->
          if k=Env.Explicit || visible x ts then local_type x :: ts else ts)
          (annotate (receiver::tail) rest) [result] in
        let hidden = Env.inferred_parameters num_params first.parameters in
        let _,ks = List.fold_right2 (fun p original (ts,ks) ->
          let dom = local_type p in
          let used = visible p ts in
          let force = Application.head_name dom=Some "outParam" in
          (* A class projection takes instance parameters implicitly.
             Only the receiver itself triggers instance search. *)
          let k = if original=Instance || used || force then Implicit else Explicit in
          (if used || k=Explicit then dom::ts else ts),Env.cons k ks)
          parameters hidden (determining,receiver::tail) in
        ks in
    let kind = if is_prop c ty then Theorem value else Definition (1,value) in
    let projection = {header with ty;kind;binders} in
    prior := extend !prior [projection];
    projection) first.projections in
  (* Lean's record elaborator uses a flattened constructor even for
     structures without parent fields. Give it the same kernel checks
     as a user definition. *)
  let ctor = List.hd ctors in
  let name = ctor.name ^ "._flat_ctor" in
  let line = line + List.length projections + 1 in
  let c = { (checker ~fuel env {ctor with name;line;kind=Axiom}) with a } in
  let args,_ = Inductive.bind c (num_params + List.length projections) ctor.ty in
  let value = close a ~lambda:true args (apps a (mk c (Const (ctor.name,levels))) args) in
  let flat = {ctor with name;line;kind=Definition (max_int,value)} in
  let block = block @ projections @ [flat] in
  let defaults = Structure_fields.helpers ~fuel ~line:(line+1)
    ~elab:(fun c ctx ty -> elab cmd.scope c ctx (Some ty)) a (extend env (projections @ [flat])) first ctor in
  let helpers = helpers ~line:(line+1+List.length defaults) (fun () -> !prior) in
  block @ defaults @ helpers

(* A syntactic dependency is conservative if a local shadows a constant.
   Earlier layers are immutable snapshots. lookup still enforces the
   declaration's source position for references to later declarations. *)
let layers base cmds =
  let ranks = Hashtbl.create (Iarray.length cmds) in
  let buckets = Dynarray.create () in
  let instances = ref 0 in
  let simp_writers = ref 0 and simp_readers = ref 0 in
  (* Consecutive families deriving the same classes can share layers.
     Their instances have distinct, rigid targets. A reference to a
     previous family or its generated names raises the dependency rank
     above the shared layer and starts a new group. Keep the declared
     order of the derivations on each individual family. *)
  let group = ref None in
  let generated = Parser.derived in
  let rec classes i =
    if i>=Iarray.length cmds then [] else
    let d : Parser.command = Iarray.get cmds i in
    if generated d.kind then d.kind::classes (i+1) else [] in
  let methods = Hashtbl.create 32 in
  let contexts = Array.make (Iarray.length cmds) 0 in
  let reference name =
    match Hashtbl.find_opt ranks name with
    | Some k -> k
    | None ->
        (* Nested auxiliary recursors appear only after elaboration. *)
        (match String.rindex_opt name '.' with
         | Some i when String.starts_with ~prefix:"rec_" (String.sub name (i+1) (String.length name-i-1)) ->
             Option.value ~default:0 (Hashtbl.find_opt ranks (String.sub name 0 i))
         | Some _ ->
             let rec parts prefix k = match String.rindex_opt prefix '.' with
               | None -> k
               | Some i ->
                   let part = String.sub prefix (i+1) (String.length prefix-i-1) in
                   let prefix = String.sub prefix 0 i in
                   let rank table key = Option.value ~default:0 (Hashtbl.find_opt table key) in
                   parts prefix (max k (max (rank methods part) (rank ranks prefix)))
             in parts name 0
         | None -> 0)
  in
  Iarray.iteri (fun i (cmd : Parser.command) ->
    (* Namespace prefixes added by Scope.rank are not receiver syntax.
       In namespace B, the bare identifier Tree can refer to B.Tree or
       Tree, but it cannot be an invocation of a method named A.Tree.
       Only dotted source syntax needs the conservative method search. *)
    let reads_simp = ref false in
    let rank = Parser.reference_rank ~patterns:true ~simp:(fun () -> reads_simp := true) (fun id ->
      let lookup = if String.contains id '.' || String.starts_with ~prefix:"rec_" id
        then reference else
        fun name -> Option.value ~default:0 (Hashtbl.find_opt ranks name) in
      Scope.rank cmd.scope lookup id) in
    let optional = function None -> 0 | Some t -> rank t in
    let k = List.fold_left (fun k (t:Parser.inductive) ->
      List.fold_left (fun k (_,ty) -> max k (rank ty))
        (max k (rank t.signature)) (t.constructors @ t.defaults))
      (max (optional cmd.ty) (optional cmd.value)) cmd.inductives in
    (* Include inline terms in the dependency graph. Defer syntax errors
       to the worker so it can report the original path and position. *)
    let k = match cmd.documented with
      | Some doc when cmd.scope.verso ->
          let deps = ref k in
          (try Verso.iter doc (fun _ _ args code ->
             let term = Verso.parse args (Verso.stream code) in
             deps := max !deps (rank term))
           with Failure _ -> ());
          !deps
      | _ -> k in
    let k = match cmd.scope.context with None -> k | Some j -> max k contexts.(j) in
    let k = if !reads_simp then max k !simp_writers else k in
    let k =
      (* Naming has to observe all previous declarations, even unrelated
         ones that might already occupy the generated name. *)
      if Parser.anonymous cmd then Dynarray.length buckets
      else if generated cmd.kind then
        match !group with
        | Some (layer,first,_) -> max k (layer+i-first)
        | None -> max !instances k
      else begin
        let targets = if cmd.inductives=[] then [] else classes (i+1) in
        match !group with
        | Some (layer,_,previous) when targets=previous && k<=layer ->
            group := Some (layer,i,targets); layer
        | _ ->
            let layer = max k !instances in
            group := (if targets=[] then None else Some (layer,i,targets));
            layer
      end in
    (* A group of registrations can publish in source order at the
       same layer. Only ordinary simp observes this table. Do not let
       a future registration move in front of a previous reader. *)
    let k = if cmd.simp_attr=None then k
      else max k (max !simp_readers (!simp_writers - 1)) in
    if !reads_simp then simp_readers := max !simp_readers (k+1);
    if cmd.simp_attr<>None then simp_writers := k+1;
    if cmd.kind = "variable" then contexts.(i) <- k+1;
    let family = has_constructor_helpers cmd in
    if Parser.instance_command cmd.kind || family then
      instances := max !instances (k+1);
    if k = Dynarray.length buckets then Dynarray.add_last buckets [];
    Dynarray.set buckets k (i :: Dynarray.get buckets k);
    let register name =
      if Names.mem name base.names || Hashtbl.mem ranks name then
        fail "duplicate declaration %s" name;
      Hashtbl.add ranks name (k+1);
      Option.iter (fun i ->
        let suffix = String.sub name (i+1) (String.length name-i-1) in
        let previous = Option.value ~default:0 (Hashtbl.find_opt methods suffix) in
        Hashtbl.replace methods suffix (max previous (k+1))) (String.rindex_opt name '.')
    in
    match cmd.inductives with
    | [] ->
        if cmd.kind <> "variable" then register cmd.name;
        List.iter (fun h -> register (Parser.helper_parent cmd ^ "." ^ h.Parser.suffix)) cmd.auxiliaries;
        if generated cmd.kind then List.iter register
          (Parser.derived_names cmd.kind (Parser.derived_owner cmd) cmd.name)
    | ts -> List.iter (fun (t:Parser.inductive) ->
        register t.type_name; register (t.type_name ^ ".rec");
        List.iter (fun suffix -> register (t.type_name ^ "." ^ suffix)) (Parser.inductive_helpers cmd.scope);
        if t.projections <> [] then begin
          register (t.type_name ^ ".mk._flat_ctor");
          if family then List.iter (fun suffix -> register (t.type_name ^ suffix))
            [".mk.inj";".mk.injEq"]
        end;
        if family then List.iter (fun suffix -> register (t.type_name ^ suffix)) ["._sizeOf_1";"._sizeOf_inst"];
        List.iter (fun field -> register (t.type_name ^ "." ^ field)) t.projections;
        List.iter (fun (field,_) -> register (Structure_fields.default_name t.type_name field)) t.defaults;
        List.iter (fun (name,_) ->
          register name;
          if family then register (name ^ ".sizeOf_spec");
          List.iter (fun id -> register (name ^ "." ^ id)) (Parser.constructor_helpers cmd.scope)) t.constructors) ts) cmds;
  buckets

let publish env (cmd:Parser.command) ds last =
  let env = { (extend env ds) with last_id = max last env.last_id } in
  let env = if cmd.match_pattern then
      Olean_extensions.publish env (MatchPattern cmd.name) else env in
  let env = if cmd.protected_ then {env with protected=Names.add cmd.name () env.protected}
    else env in
  let env = List.fold_left (fun (env:Env.t) (t:Parser.inductive) ->
    Olean_extensions.publish env (Protected (t.type_name ^ ".recOn"))) env cmd.inductives in
  let env = if cmd.inductives=[] then env else
    List.fold_left (fun env n -> Olean_extensions.publish env (Protected n))
      env (No_confusion.attributes ds).protected in
  let env = match cmd.simp_attr with
    | None -> env
    | Some priority ->
        let d,kind = Simp_index.source env ~theorem:(cmd.kind="theorem") priority cmd.name ds in
        Simp_index.publish env d kind in
  let env = if cmd.inductives=[] then env else
    match Constructor_helpers.instance cmd.name ds with
    | Some d -> Application.register env Parser.default_priority d
    | None -> env in
  match cmd.kind with
  | kind when Parser.instance_command kind ->
      Application.register env cmd.instance_priority (List.find (fun d -> d.name=cmd.name) ds)
  | "structure" | "class" ->
      let fields = (List.hd cmd.inductives).projections in
      let records = Names.add cmd.name {fields;parents=[]} env.records in
      let classes = if cmd.kind = "class" then Names.add cmd.name () env.classes
        else env.classes in
      {env with classes;records}
  | _ -> env

let publish_exports env aliases =
  List.fold_left (fun env (id,target) ->
    Olean_extensions.publish env (Alias (id,target))) env aliases

module Modules = Set.Make(Int)

type build = {
  mutable env : Env.t;
  mutable exported : Env.t option;
  mutable private_imports : string list;
  mutable included : Modules.t;
  mutable binaries : Imports.Seen.t;
  mutable commands : Parser.command iarray;
  mutable aliases : (string * string) list;
  mutable public_aliases : (string * string) list;
  mutable contexts : Section.t array;
  mutable batches : int list Dynarray.t;
  mutable added : (Env.decl list * int * Env.decl list) array;
  mutable waiting : int;
  mutable users : int list;
}

(* The first import's persistent maps can be reused directly. Replay
   only new modules from subsequent imports, in their own DFS order.
   A sibling's bindings never enter the environment used by a job. *)
let imports (base:Imports.t) sources states state (source:Project.source) =
  let add b =
    let env,seen = Imports.insert base (state.env,state.binaries) b in
    state.env <- env;
    state.binaries <- seen in
  let initial (src:Project.source) = if src.initial then Option.iter add base.initial in
  let rec merge = function
    | Project.Binary path -> add (Names.find path base.by_path)
    | Local i when Modules.mem i state.included -> ()
    | Local i ->
        let src = Iarray.get sources i in
        initial src;
        List.iter merge src.dependencies;
        let built = states.(i) in
        Array.iteri (fun j (ds,last,_) ->
          state.env <- publish state.env (Iarray.get built.commands j) ds last) built.added;
        state.env <- publish_exports state.env built.aliases;
        state.included <- Modules.add i state.included
  in
  if source.modular then begin
    let replay env i all =
      let built = states.(i) and view = ref env in
      Array.iteri (fun j (ds,last,public) ->
        let cmd = Iarray.get built.commands j in
        if all || cmd.scope.public then
          view := publish !view cmd (if all then ds else public) last)
        built.added;
      publish_exports !view (if all then built.aliases else built.public_aliases) in
    let view exporting = Visibility.imports ~base ~sources ~publish:replay ~exporting source in
    let private_,prefixes = view false in
    state.private_imports <- prefixes;
    state.env <- private_;
    state.exported <- Some (if List.for_all (fun i -> i.Module_header.exported && not i.all)
        source.header then private_ else fst (view true))
  end else match source.dependencies with
  | Local i::rest when not (Iarray.get sources i).modular &&
                       (not source.initial || (Iarray.get sources i).initial) ->
      state.env <- states.(i).env;
      state.included <- states.(i).included;
      state.binaries <- states.(i).binaries;
      List.iter merge rest
  | _ ->
      initial source;
      List.iter merge source.dependencies

type output = {
  declarations : Env.decl list;
  requested : string list;
  context : Section.t;
  allocation : Reads.allocation;
}

type entry = {
  syntax : Parser.command;
  support : No_confusion.support option;
  locals : Section.t;
  reads : Reads.t;
  output : output;
}

type table = (string * string * int,entry) Hashtbl.t
type cache = { previous : table; current : table; mutable reused : int }

let label_declarations (cmd:Parser.command) ds =
  let labels = Parser.labels in
  let names (cmd:Parser.command) (d:decl) =
    (* Keep user-written telescope names when they apply to this declaration.
       Section generalization and generated recursors have new binders. *)
    match cmd.inductives with
    | [] -> d.labels
    | [t] when List.exists (fun f -> d.name = t.type_name ^ "." ^ f) t.projections ->
        let rec field i = function
          | Parser.Forall (_,name,ty,_) when i>=t.arity && d.name=t.type_name ^ "." ^ name -> labels ty
          | Forall (_,_,_,b) -> field (i+1) b
          | _ -> [] in
        List.take t.arity (labels t.signature) @ ("self" :: field 0 (snd (List.hd t.constructors)))
    | [t] when List.exists (fun s -> d.name = t.type_name ^ s) [".rec";".recOn";".casesOn"] ->
        let binders = labels t.signature in
        let prefix = List.take t.arity binders @ ["motive"] in
        let major = List.drop t.arity binders @ ["t"] in
        let minors = List.map (fun (id,_) -> List.hd (List.rev (String.split_on_char '.' id))) t.constructors in
        if d.name = t.type_name ^ ".rec" then prefix @ minors @ major
        else prefix @ major @ minors
    | ts ->
        List.find_map (fun (t:Parser.inductive) ->
          if t.type_name = d.name then Some t.signature
          else if d.name = t.type_name ^ ".mk._flat_ctor" then Some (snd (List.hd t.constructors))
          else List.assoc_opt d.name t.constructors) ts
        |> Option.fold ~none:d.labels ~some:labels in
  let rec fill ty names = match ty.node,names with
    | Pi (_,b),x::xs -> x :: fill b xs
    | Pi (_,b),[] -> "_" :: fill b []
    | _ -> [] in
  List.map (fun (d:decl) ->
    if cmd.inductives<>[] && String.ends_with ~suffix:"._default" d.name then d
    else {d with labels=fill d.ty (names cmd d)}) ds

(* Determine which section locals a structure actually uses before
   generating its recursor. Probe the field telescope without the
   not-yet-declared result, then close over its transitive dependencies. *)
let section_structure a env line fuel vs (cmd:Parser.command) =
  let open Parser in
  match vs,cmd.inductives with
  | _::_,[({constructors=[ctor,syntax];_} as t)] when cmd.kind="structure" || cmd.kind="class" ->
      let rec result f = function
        | Forall (k,n,ty,b) -> Forall (k,n,ty,result f b)
        | body -> f body in
      let probe = result (fun _ -> Universe Level.Zero) syntax in
      let rec select fuel params vs =
        let header = {name=t.type_name;params;labels=[];domains=[];body_binders=[];
          synth_order=[];binders=[];ty=make a (Sort Zero);kind=Axiom;line} in
        let c = {(checker ~fuel env header) with a} in
        try
          let ty = elab cmd.scope c (Section.context vs) None probe in
          Section.select ~theorem:false ~included:[] ~omitted:[] vs [ty]
        with Constraints.Fix_levels (ps,us,remaining) ->
          let params = Section.remaining_levels ps us params in
          select remaining params (Section.instantiate a ps us vs) in
      let used = select fuel (cmd.params @ cmd.scope.universes) vs in
      if used=[] then cmd else
      let rec reify bound t = match t.node with
        | Sort u -> Universe u
        | Const (n,us) -> Explicit ("_root_." ^ n,us)
        | Local _ ->
            let n,_,_ = List.find (fun (_,_,v) -> v==t) used in Ref (n,[])
        | Bound i -> Ref (List.nth bound i,[])
        | App (f,x) -> Apply (reify bound f,reify bound x)
        | Pi (dom,b) ->
            let x = "$sectionArg" ^ string_of_int (List.length bound) in
            Forall (Env.Explicit,x,reify bound dom,reify (x::bound) b)
        | _ -> fail "unsupported section parameter type %s" (show t) in
      let wrap body = List.fold_left (fun b (n,k,x) ->
        Forall (k,n,reify [] (local_type x),b)) body used in
      let specialize body =
        let head,args = unapply [] body in
        let head = List.fold_right (fun (n,_,_) f -> Apply (f,Ref (n,[]))) used head in
        List.fold_left (fun f x -> Apply (f,x)) head args in
      let parameters = List.fold_left (fun ks (_,k,_) -> Env.cons k ks) t.parameters used in
      let t = {t with signature=wrap t.signature;arity=t.arity+List.length used;
                      parameters;constructors=[ctor,wrap (result specialize syntax)]} in
      {cmd with inductives=[t]}
  | _ -> cmd

let run_command ~support ~origin ~fuel ~base ~count env (cmd:Parser.command) vs index line old_type =
  let a = { (arena ~shared:true) with next=base+index;step=count } in
  (match vs with (_,_,x)::_ -> a.locals <- x.top | [] -> ());
  let cmd = Auto_bound.fields env line {cmd with scope=Auto_bound.levels vs cmd} in
  let cmd = section_structure a env line fuel vs cmd in
  let requested = ref [] in
  let declarations,context = match cmd.inductives with
    | [] when Parser.derived cmd.kind ->
        let owner = Parser.derived_owner cmd in
        let name = cmd.name in
        let ds = match cmd.kind with
          | "deriveInhabited" -> Derive.inhabited ~fuel ~line ~name a env owner
          | "deriveDecidableEq" | "deriveEnumDecidableEq" -> Derive.dec_eq ~fuel ~line ~name a env owner
          | ("deriveRepr" | "deriveHashable") as kind ->
              Derive_unary.generate ~fuel ~line ~name ~kind a env owner
          | kind -> Derive_beq.generate ~fuel ~line ~name ~kind a env owner in
        ds,[]
    | [] when cmd.kind = "variable" ->
        (* Auto-bound parameters of a variable command are shared by
           all later declarations in the same section. *)
        let cmd,vs,_ = Auto_bound.parameters a env line cmd vs in
        let header = {name="$variable";params=cmd.scope.universes;labels=[];domains=[];body_binders=[];synth_order=[];binders=[];
                      ty=make a (Sort Zero);kind=Axiom;line} in
        let outer = a.locals in
        let rec bind header fuel =
          a.locals <- outer;
          let c = { (checker ~fuel env header) with a } in
          try Section.add c (fun ctx -> elab cmd.scope c ctx None) vs cmd with
          | Constraints.Declare_levels ps ->
              bind {header with params=ps @ header.params} c.fuel in
        [],bind header fuel
    | [] ->
        let rec elaborate fuel vs (cmd:Parser.command) =
          try declaration ~requested ~origin ~fuel ~old_type a env line vs cmd with
          | Constraints.Fix_levels (params,us,remaining) ->
              let universes = Section.remaining_levels params us cmd.scope.universes in
              let cmd = {cmd with scope={cmd.scope with universes}} in
              elaborate remaining (Section.instantiate a params us vs) cmd in
        elaborate fuel vs cmd,[]
    | _ -> inductive ~support:(Option.get support) ~fuel a env line cmd,[] in
  (* The final kernel sees a flattened environment. Check every generated
     edge here too, before a sibling can supply a missing constant. Record
     these lookups for reuse after edits to the source import graph. *)
  List.iter (fun (d:Env.decl) ->
    List.iter (fun name ->
      match Env.find env name with
      | Some dep when dep.line < d.line -> ()
      | _ when List.exists (fun (own:Env.decl) -> own.name = name) declarations -> ()
      | _ -> fail "unavailable generated dependency %s" name)
      (Env.dependencies d)) declarations;
  let declarations = label_declarations cmd declarations in
  let declarations = match cmd.kind with
    | "class" -> ignore (Class_info.outputs (List.hd declarations)); declarations
    | kind when Parser.instance_command kind ->
        let main = if Parser.anonymous cmd then (List.hd (List.rev declarations)).name else cmd.name in
        List.map (fun (d:decl) -> if d.name<>main then d else
          {d with synth_order=Class_info.order env d}) declarations
    | _ -> declarations in
  {declarations;requested= !requested;context;allocation={start=base+index;stride=count;last=a.next}}

let cached_command ~support cache path j env (cmd:Parser.command) vs line run =
  let key = path,cmd.name,(if cmd.kind = "variable" then j else -1) in
  let syntax = {cmd with line=0} in
  let prior = Hashtbl.find_opt cache.previous key in
  let matches old = old.locals == vs && old.support = support && Reads.valid env line old.reads in
  match prior with
  | Some old when syntax = old.syntax && matches old ->
      let output = old.output in
      let delta = line - old.reads.position in
      let output = if delta = 0 then output else
        {output with declarations=List.map (fun (d:Env.decl) ->
          {d with line=d.line+delta}) output.declarations} in
      output,Some (key,old,true)
  | _ ->
      let old_type = match prior with
        | Some old when syntax.kind = "theorem" && vs = [] &&
                        {syntax with value=None;simp_attr=None} =
                        {old.syntax with value=None;simp_attr=None} && matches old ->
            Some (List.find (fun (d:decl) -> d.name=cmd.name) old.output.declarations).ty
        | _ -> None in
      let output,reads = Reads.record env line (fun env -> run env old_type) in
      let output = match prior,output.declarations with
        | Some {output=({declarations=[d];_} as previous);_},[fresh]
          when Reads.same_output previous.allocation output.allocation d fresh ->
            {output with declarations=[{d with line}]}
        | _ -> output in
      output,Some (key,{syntax;support;locals=vs;reads;output},false)

let build ~jobs ~fuel ?cache ?capture ?(on_eval=ignore) ~(base:Imports.t) (project:Project.t) =
  let sources = project.sources in
  let n = Iarray.length sources in
  let evaluations = ref [] in
  (* Link the IR companions of the compiled imports once, on demand.
     Evaluations on other domains wait for it and then share it. *)
  let program =
    let lock = Mutex.create () and linked = ref None in
    fun () -> Mutex.protect lock (fun () ->
      match !linked with
      | Some p -> p
      | None ->
          let paths = Names.fold (fun path _ acc ->
            if not (Filename.check_suffix path ".olean") then acc else
            let ir = Filename.chop_suffix path ".olean" ^ ".ir" in
            if Sys.file_exists ir && Sys.file_exists (ir ^ ".sig") then ir::acc else acc)
            base.by_path [] in
          let p = Ir_eval.link ~jobs (List.sort compare paths) in
          linked := Some p; p) in
  let states = Array.init n (fun i ->
    {env=Imports.empty;exported=None;private_imports=[];included=Modules.empty;binaries=Imports.Seen.empty;aliases=[];public_aliases=[];commands=[: :];contexts=[||];batches=Dynarray.create ();added=[||];
     waiting=List.length (Iarray.get sources i).imports;users=[]}) in
  (* Allocate disjoint positions for declarations, projections and
     term ids before any dependency becomes runnable. *)
  let count = ref 0 in
  let offset = if Iarray.length base.decls = 0 then 0
    else (Iarray.get base.decls (Iarray.length base.decls-1)).line in
  let position = ref offset in
  let ends = Array.make n offset in
  let ready = Queue.create () in
  let slots = Iarray.mapi (fun i (src:Project.source) ->
    if src.imports = [] then Queue.add i ready;
    List.iter (fun j -> states.(j).users <- i :: states.(j).users) src.imports;
    let lines = Dynarray.create () and start = !count in
    Iarray.iter (function
      | Parser.Derive (_,classes) -> List.iter (fun cls ->
          incr count; incr position; Dynarray.add_last lines !position;
          (* The preceding type has not been elaborated yet. Reserve
             room for the larger enum derivation in either case. *)
          let kind = if cls="DecidableEq" then "deriveEnumDecidableEq" else "derive" ^ cls in
          position := !position + List.length (Parser.derived_names kind "" "")) classes
      | Parser.Declaration cmd ->
          incr count;
          position := !position + 1 + List.length cmd.auxiliaries;
          Dynarray.add_last lines !position;
          if cmd.kind="def" || (cmd.kind="theorem" && cmd.simp_attr<>None) then incr position;
          List.iter (fun (d:Parser.inductive) ->
            (* Scope settings are resolved later. Reserve the maximum even
               when the source disables constructor indexes. *)
            position := !position + List.length (Parser.inductive_helpers Scope.empty) +
              List.length (Parser.constructor_helpers Scope.empty) * List.length d.constructors;
            (* The size function and instance precede one theorem per
               constructor. Records also have a flat constructor and
               two injectivity theorems in addition to their fields. *)
            position := !position + 2 + List.length d.constructors;
            if d.projections <> [] then position := !position + 3 + List.length d.projections + List.length d.defaults) cmd.inductives
      | _ -> ()) src.items;
    ends.(i) <- !position;
    start,Iarray.init (Dynarray.length lines) (Dynarray.get lines)) sources in
  let origin = Decl_name_gen.origins base sources offset ends in
  let count = !count in
  if base.last_id > max_int - count then fail "term id space exhausted";
  let active = ref [] in
  let advance i k =
    let state = states.(i) in
    if k < Dynarray.length state.batches then active := (i,k)::!active
    else begin
      if Iarray.exists Parser.anonymous state.commands then
        state.commands <- Iarray.mapi (fun j cmd ->
          if Parser.anonymous cmd then
            let ds,_,_ = state.added.(j) in
            {cmd with name=(List.hd (List.rev ds)).name}
          else cmd) state.commands;
      (* During elaboration each source position had its own alias map.
         Only complete modules publish exports into importers' views. *)
      state.env <- publish_exports state.env state.aliases;
      state.public_aliases <- (match state.exported with
        | None -> state.aliases
        | Some iface -> List.filter (fun (_,n) -> Names.mem n iface.names) state.aliases);
      state.included <- Modules.add i state.included;
      List.iter (fun j ->
        let user = states.(j) in
        user.waiting <- user.waiting - 1;
        if user.waiting = 0 then Queue.add j ready) state.users
    end
  in
  let process pool =
    while !active <> [] || not (Queue.is_empty ready) do
      while not (Queue.is_empty ready) do
        let i = Queue.take ready in
        let state = states.(i) and src = Iarray.get sources i in
        Project.at src.path (fun () ->
          imports base sources states state src;
          let exists id =
            let prefix = id ^ "." in
            let has map = match Names.find_first_opt (fun key -> key >= prefix) map with
              | Some (key,_) -> String.starts_with ~prefix key
              | None -> false in
            has state.env.names || has state.env.aliases || has state.env.quote_only in
          state.commands <- Parser.scoped ~env:state.env
            ~on_exports:(fun pairs -> state.aliases <- pairs) ~module_name:src.module_name ~private_imports:state.private_imports ~owner:(if src.modular then Some src.module_name else None) ~exists src.items;
          state.contexts <- Array.make (Iarray.length state.commands) [];
          state.batches <- layers state.env state.commands;
          state.added <- Array.make (Iarray.length state.commands) ([],0,[]));
        advance i 0
      done;
      (* One domain budget for all ready modules, including narrow ones. *)
      let wave = List.sort compare !active in
      active := [];
      let tasks = Dynarray.create () in
      List.iter (fun (i,k) ->
        let state = states.(i) in
        let start,lines = Iarray.get slots i in
        List.iter (fun j ->
          let cmd = Iarray.get state.commands j in
          let vs = match cmd.scope.context with None -> [] | Some k -> state.contexts.(k) in
          Dynarray.add_last tasks (i,j,state.env,cmd,vs,start+j,Iarray.get lines j))
          (List.rev (Dynarray.get state.batches k))) wave;
      let tasks = Iarray.init (Dynarray.length tasks) (Dynarray.get tasks) in
      let results = Parallel.init ~pool ~jobs ~grain:1 (Iarray.length tasks) (fun slot ->
        let i,j,env,(cmd:Parser.command),vs,index,line = Iarray.get tasks slot in
        let path = (Iarray.get sources i).path in
        let support = match cmd.inductives with
          | [] -> None
          | _::rest ->
              let view = match states.(i).exported with
                | Some iface when cmd.scope.public -> iface
                | _ -> env in
              Some (No_confusion.support ~gen_ctor_idx:cmd.scope.gen_ctor_idx ~mutual:(rest<>[]) view) in
        let temporary = cmd.kind="#eval" || cmd.kind="example" in
        let run env =
          let cmd = if temporary then {cmd with kind="def"} else cmd in
          run_command ~support ~origin ~fuel ~base:base.last_id ~count env cmd vs index line in
        let output,saved =
          try match cache with
            | _ when temporary -> run env None,None
            | None -> run env None,None
            | Some cache -> cached_command ~support cache path j env cmd vs line run
          with Failure msg -> fail "%s:%d: %s: %s" path cmd.line
            (if temporary then cmd.kind else cmd.name) msg
        in
        let cmd = if Parser.anonymous cmd then
            {cmd with name=(List.hd (List.rev output.declarations)).name} else cmd in
        let output,generated = match output.requested,states.(i).exported with
          | [],_ | _,None -> output,[]
          | ids,Some iface ->
              let a = {(arena ~shared:true) with next=output.allocation.last;step=count} in
              let generated = Simple_equation.realize ~fuel ~line ~scope:cmd.scope a env iface ids in
              {output with declarations=output.declarations @ generated;
                allocation={output.allocation with last=a.next}},generated in
        (* Documentation can mention the declaration it documents and
           earlier commands. Recheck it even on an incremental cache hit. *)
        if cmd.scope.verso && output.declarations<>[] then Option.iter (fun doc ->
          Verso.iter doc (fun row col args code ->
            let st = try Verso.stream code with Failure msg ->
              fail "%s:%d:%d: inline Lean: %s" path row col msg in
            try
              let local = extend env output.declarations in
              let d = match List.find_opt (fun (d : Env.decl) -> d.name = cmd.name) output.declarations with
                | Some d -> d
                | None -> List.hd (List.rev output.declarations) in
              let c = checker ~fuel local {d with line=line+1} in
              let syntax = Verso.parse args st in
              let v = elab cmd.scope c (Verso.context c vs) None syntax in
              ignore (infer c true v)
            with Failure msg ->
              let row,col = Verso.location row col code st msg in
              fail "%s:%d:%d: inline Lean: %s" path row col msg))
          cmd.documented;
        (* Conversion in an importer cannot see a hidden body. Check
           again here with the exact view used to elaborate this file.
           Validate exported signatures separately, including inferred
           return types and generated declarations. *)
        let output,public,message =
          if not temporary && states.(i).exported=None then output,[],None else
          try
            let verify env ds =
              let local = extend env ds in
              List.iter (Kernel.check_decl ~required:Names.empty ~fuel local) ds;
              local in
            let local = verify env output.declarations in
            let public = match states.(i).exported with
              | None -> []
              | Some iface ->
                  let ds = Visibility.exported ~fuel ~env cmd output.declarations in
                  Simple_equation.export ~verify:(verify iface) generated ds in
            (* Even a temporary public signature must be valid in the
               interface. Discard examples and evaluations only afterwards. *)
            if not temporary then output,public,None else
            let message = if cmd.kind="example" then None else
              let show ?raw local =
                Eval_command.run ~fuel ~program ?raw local (Names.find cmd.name local.names) in
              (* A value the renderer cannot display goes through its Repr
                 instance and then its ToString instance, as in Lean. *)
              let through printer raw =
                let value = Option.map (fun v -> Parser.Apply (Parser.Ref (printer,[]),v))
                    cmd.value in
                let wrapped = run_command ~support ~origin ~fuel ~base:base.last_id ~count env
                    {cmd with kind="def";value} vs index line None in
                show ~raw (verify env wrapped.declarations) in
              Some (try show local with
                | Failure first when String.starts_with ~prefix:"unsupported or stuck result" first ->
                    try through "repr" false with Failure _ ->
                    try through "toString" true with Failure _ -> failwith first) in
            {output with declarations=[]},[],message
          with Failure msg -> fail "%s:%d: %s: %s" path cmd.line
            (if temporary then cmd.kind else cmd.name) msg in
        i,j,cmd,output,public,saved,message,generated) in
      Iarray.iter (fun (i,j,cmd,output,public,saved,message,generated) ->
        let output,public = if generated=[] then output,public else
          let keep = Simple_equation.unpublished states.(i).env generated in
          {output with declarations=List.filter keep output.declarations},List.filter keep public in
        if i=n-1 then Option.iter (fun text -> evaluations := (j,text)::!evaluations) message;
        (match cache,saved with
         | Some cache,Some (key,entry,hit) ->
             Hashtbl.add cache.current key entry;
             if hit then cache.reused <- cache.reused+1
         | _ -> ());
        let state = states.(i) in
        state.contexts.(j) <- output.context;
        state.added.(j) <- output.declarations,output.allocation.last,public;
        state.env <- publish state.env cmd output.declarations output.allocation.last;
        if cmd.scope.public then state.exported <- Option.map (fun env ->
          publish env cmd public output.allocation.last)
          state.exported) results;
      List.iter (fun (i,k) -> advance i (k+1)) wave
    done in
  Parallel.with_pool process;
  List.sort compare !evaluations |> List.iter (fun (_,text) -> on_eval text);
  Option.iter (fun save ->
    Array.iteri (fun i state -> save i state.env state.exported state.commands state.added state.aliases state.public_aliases) states) capture;
  let added = Dynarray.create () in
  Array.iter (fun state -> Array.iter (fun (ds,_,_) ->
    List.iter (Dynarray.add_last added) ds) state.added) states;
  let decls = Iarray.append base.decls (Iarray.init (Dynarray.length added) (Dynarray.get added)) in
  (* Compile from the same full set of definitions as the kernel. The
     final module's public view may omit attributes of private helpers. *)
  let inline_attrs = Array.fold_left (fun acc state ->
    Iarray.fold_left (fun acc (cmd:Parser.command) -> match cmd.inline_attr with
      | None -> acc | Some k -> Names.add cmd.name k acc) acc state.commands)
    base.inline_attrs states in
  let env = {states.(n-1).env with inline_attrs} in
  if (Iarray.get sources (n-1)).modular then begin
    (* Restore all real bodies and private dependencies before the
       independent kernel pass, export or executable compilation. *)
    let full = Iarray.fold_left Imports.add Imports.empty decls in
    let last_id = Array.fold_left (fun n state -> max n state.env.last_id) base.last_id states in
    {env with decls;names=full.names;last_id}
  end else {env with decls;last_id=max base.last_id env.last_id}

let elaborate ~jobs ~fuel ?prelude ?includes ?roots ?capture ?on_eval ?on_binary ?(protect=ignore) project =
  let key,decode = Imports.prepare ~jobs ?on_binary ?includes ?roots prelude project in
  List.iter (fun (path,_) -> protect path) key.files;
  build ~jobs ~fuel ?capture ?on_eval ~base:(decode ()) project

let file ~jobs ~fuel ?prelude ?root ?includes ?roots path =
  elaborate ~jobs ~fuel ?prelude ?includes ?roots (Project.load ~jobs ?root ?includes path)

(* Sequential requests, parallel work within each request. A failed
   elaboration can still leave a useful decoded import graph. Do not
   retain any source declarations or kernel verdicts between requests. *)
let batch ~jobs ~fuel ~includes =
  let previous = ref None in
  fun ~on_reuse project ->
    let key,decode = Imports.prepare ~jobs ~includes ?previous:!previous None project in
    let base = decode () in
    (match !previous with Some (old,_) when old == key -> on_reuse () | _ -> ());
    if key.files <> [] then previous := Some (key,base);
    build ~jobs ~fuel ~base project
