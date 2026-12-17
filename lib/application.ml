(* Application elaboration, following Lean.Elab.App and Lean.Meta.SynthInstance.
   Telescope holes are fresh locals, never kernel metavariables. Collect
   first-order constraints, then build the application a second time
   against its actual specialized domains. *)
open Env
open Term
open Type_checker

include Constraints

(* A class abbreviation can expose another abbreviation under its
   parameters. Ordinary definitions do not confer class status. *)
let rec class_name env name =
  if Env.is_class env name ||
     (Synth_instance.decision_family name && Env.is_class env "Decidable" &&
      Option.is_some (Env.find env name)) then Some name else
  match Env.find env name with
  | Some {kind=Definition (rank,body);_} when rank=max_int ->
      let rec result t = match t.node with
        | Lam (_,b) | Pi (_,b) -> result b
        | _ -> Option.bind (head_name t) (class_name env) in
      result body
  | _ -> None

let is_class env name = Option.is_some (class_name env name)

(* A local dictionary can be a family, e.g. [∀ i, C (F i)]. *)
let rec class_type env ty = match ty.node with
  | Pi (_,body) -> class_type env body
  | _ -> Option.fold ~none:false ~some:(is_class env) (head_name ty)

let rigid env ty =
  match spine ty with
  | _,arg::_ ->
      (match head_name arg with Some id when inductive env id -> Some id | _ -> None)
  | _ -> None

(* Dispatch uses only term heads. Universes are matched later by
   Synth_instance against the original declaration. *)
let rec dispatch_view env scratch t =
  match spine t with
  | ({node=Const (name,_);_},args) as view ->
      (match Env.find env name with
       | Some {kind=Definition (rank,body);_} when rank=max_int ->
           dispatch_view env scratch (beta (Lazy.force scratch) body args)
       | _ -> view)
  | view -> view

(* DiscrTree.getUnify visits the exact edge ahead of the wildcard
   during synthesis. Preserve that order at each argument position
   inside an equal-priority group, including nested applications. *)
let specificity env target =
  let buf = Buffer.create 8 and scratch = lazy (arena ~shared:false) in
  let rec visit t = match dispatch_view env scratch t with
    | {node=Const _;_},xs -> Buffer.add_char buf '1'; List.iter visit xs
    | _ -> Buffer.add_char buf '0' in
  List.iter visit (snd (spine target));
  Buffer.contents buf

let before (p,a,i,_) (q,b,j,_) =
  p>q || (p=q && (a>b || (a=b && i>j)))

let rec insert candidate = function
  | x::xs when before x candidate -> x::insert candidate xs
  | rest -> candidate::rest

let add_candidate (index:Env.dispatch) head candidate =
  let insert = insert candidate in
  let next = index.next+1 in
  match head with
  | None -> {index with next;general=insert index.general}
  | Some id ->
      let by_head = Names.update id (fun old -> Some (insert (Option.value ~default:[] old))) index.by_head in
      {index with next;by_head}

let candidates env name goal =
  let all () = Option.value ~default:[] (Env.candidates env name) in
  match Names.find_opt name env.dispatch with
  | None -> all ()
  | Some index ->
      match rigid env goal with
      | None -> all ()
      | Some id ->
          Env.record_instances env name;
          let bucket = Option.value ~default:[] (Names.find_opt id index.by_head) in
          let rec merge a b = match a,b with
            | [],xs | xs,[] -> List.map (fun (p,_,_,d) -> p,d) xs
            | ((p,_,_,d) as x)::xs,((q,_,_,e) as y)::ys ->
                if before x y then (p,d)::merge xs b
                else (q,e)::merge a ys in
          merge bucket index.general

let register ?(imported=false) env priority d =
  let rec result t = match t.node with Pi (_,b) -> result b | _ -> t in
  let target = result d.ty in
  match head_name target with
  | None when imported -> env
  | None -> fail "expected class in result of instance %s" d.name
  | Some name ->
      let base = class_name env name in
      if not imported && base=None then fail "%s is not a class" name;
      let add env name target =
        let index = Option.value ~default:{next=0;general=[];by_head=Names.empty}
          (Names.find_opt name env.dispatch) in
        let candidate = priority,specificity env target,index.next,d in
        let instances = Names.update name (fun xs ->
          Some (insert candidate (Option.value ~default:[] xs))) env.instances in
        let dispatch = Names.add name (add_candidate index (rigid env target) candidate) env.dispatch in
        {env with instances;dispatch} in
      let env = add env name target in
      (* An alias can supply or reorder class arguments. Compute both
         the dispatch key and specificity from the expanded application
         so a concrete alias still wins over a generic instance. *)
      match base with
      | Some cls when cls<>name ->
          let a = arena ~shared:false in
          let rec open_result t = match t.node with
            | Pi (dom,b) -> open_result (inst a b (fresh a dom))
            | _ -> t in
          (match dispatch_view env (lazy a) (open_result d.ty) with
           | ({node=Const (n,_);_} as f),args when n=cls -> add env cls (apps a f args)
           | _ -> env)
      | _ -> env

(* Instance attributes are absent from the kernel export. Only use
   entries which are actually present in this imported environment. *)
type metadata = Class of string list | Structure of string list | Priority of int

let catalog =
  String.split_on_char '\n' Instance_index.source
  |> List.fold_left (fun map s ->
    match String.split_on_char ' ' s with
    | [""] -> map
    | "class"::name::fields -> Names.add name (Class fields) map
    | "structure"::name::fields -> Names.add name (Structure fields) map
    | [p;name] -> Names.add name (Priority (int_of_string p)) map
    | _ -> fail "malformed instance metadata %s" s) Names.empty

let index_one env d =
  (* The kernel interchange also omits Init.Prelude's pattern tags. *)
  let env = match d.name with
    | "Unit.unit" | "rfl" | "HEq.rfl" | "Decidable.isFalse" | "Decidable.isTrue"
    | "Nat.add" | "Add.add" | "HAdd.hAdd" | "Neg.neg" | "Mul.mul" | "HMul.hMul"
    | "Inv.inv" | "BitVec.ofNatLT" | "BitVec.ofNat" | "Char.ofNat" | "List.toArray" ->
        {env with match_patterns=Names.add d.name () env.match_patterns}
    | _ -> env in
  (* Init exports these aliases, which the kernel interchange omits. *)
  let env = match d.name with
    | "Decidable.decide" -> {env with aliases=Names.add "decide" [d.name] env.aliases}
    | "Ord.compare" -> {env with aliases=Names.add "compare" [d.name] env.aliases}
    | "Decidable.isFalse" -> {env with aliases=Names.add "isFalse" [d.name] env.aliases}
    | "Decidable.isTrue" -> {env with aliases=Names.add "isTrue" [d.name] env.aliases}
    | "Bool.true" -> {env with aliases=Names.add "true" [d.name] env.aliases}
    | "Bool.false" -> {env with aliases=Names.add "false" [d.name] env.aliases}
    | "Pure.pure" -> {env with aliases=Names.add "pure" [d.name] env.aliases}
    | "Bind.bind" -> {env with aliases=Names.add "bind" [d.name] env.aliases}
    | "Hashable.hash" -> {env with aliases=Names.add "hash" [d.name] env.aliases}
    | "Repr.reprPrec" -> {env with aliases=Names.add "reprPrec" [d.name] env.aliases}
    | "GetElem.getElem" -> {env with aliases=Names.add "getElem" [d.name] env.aliases}
    | "GetElem?.getElem?" -> {env with aliases=Names.add "getElem?" [d.name] env.aliases}
    | "GetElem?.getElem!" -> {env with aliases=Names.add "getElem!" [d.name] env.aliases}
    | "Inhabited.default" -> {env with aliases=Names.add "default" [d.name] env.aliases}
    | "Option.none" -> {env with aliases=Names.add "none" [d.name] env.aliases}
    | "Option.some" -> {env with aliases=Names.add "some" [d.name] env.aliases}
    | _ -> env in
  match Names.find_opt d.name catalog with
  | None -> env
  | Some (Priority p) -> register ~imported:true env p d
  | Some ((Class fields | Structure fields) as metadata) ->
      let classes = match metadata with Class _ -> Names.add d.name () env.classes
        | _ -> env.classes in
      {env with classes;records=Names.add d.name {fields;parents=[]} env.records}

let index env = Iarray.fold_left index_one env env.decls

let instance c ctx goal = Synth_instance.require (Synth_instance.create ~candidates c ctx) goal

(* Resolve CoeT through the instance graph from Init.Coe, including
   CoeDep, CoeHead, CoeOut, Coe, and CoeTail. A small custom prelude
   can also expose the individual classes without the graph. *)
let coerce c ctx target v =
  (* A concrete type argument can fix a section universe before
     record construction needs the specialized constructor telescope. *)
  (match target.node,v.node with
   | Sort _,Local _ ->
       let ty = local_type v in
       if ty.poly then constrain_section c ty target
   | _ -> ());
  (* A delayed higher-kinded argument such as Id is checked against a
     telescope with unresolved output universes. Its inferred type is
     an input to constraint collection, not a target for coercion. *)
  let enabled cls = Env.is_class c.env cls && Option.is_some (Env.find c.env (cls ^ ".coe")) in
  if (match target.node with Pi _ -> true | _ -> false) ||
     not (List.exists enabled ["CoeT";"CoeOut";"Coe";"CoeTail";"CoeHead";"CoeDep"]) then v else
  let source = infer c true v in
  if defeq c source target then v else
  if target.node=Const ("Bool",[]) && (whnf c source).node=Sort Zero then
    let inst = instance c ctx (Recursor.app c "Decidable" [] [v]) in
    Recursor.app c "Decidable.decide" [] [v;inst]
  else
  let us = [sort c (infer c true source);sort c (infer c true target)] in
  let search = Synth_instance.create ~candidates c ctx in
  (* Reduce the projections but leave the selected function opaque.
     Check each expansion against the actual projection definition. *)
  let rec expand depth t =
    if depth=0 then t else
    match spine t with
    | {node=Const (name,_);_},[a;b;d;x]
       when List.mem name ["Coe.coe";"CoeOut.coe";"CoeTC.coe";"CoeHead.coe";
                           "CoeHTC.coe";"CoeOTC.coe";"CoeTail.coe";"CoeHTCT.coe"] ->
        project depth name [a;b] d [expand (depth-1) x] t
    | {node=Const (("CoeT.coe"|"CoeDep.coe") as name,_);_},[a;x;b;d] ->
        project depth name [a;x;b] d [] t
    | _ -> t
  and project depth name params d args t =
    let cls = String.sub name 0 (String.length name-4) in
    match spine (whnf c d) with
    | {node=Const (ctor,_);_},fields when ctor=cls ^ ".mk" ->
        (match List.drop (List.length params) fields with
         | [fn] ->
             let value = beta c.a fn args in
             if defeq c t value then expand (depth-1) value else t
         | _ -> t)
    | _ -> t in
  let rec try_class = function
    | [] -> v
    | cls::rest when not (enabled cls) -> try_class rest
    | cls::rest ->
        let dependent = cls="CoeT" || cls="CoeDep" in
        let params = if dependent then [source;v;target] else [source;target] in
        let goal = Recursor.app c cls us params in
        match search (Synth_instance.known goal) with
        | dict ->
            let args = if dependent then [dict] else [dict;v] in
            expand 32 (Recursor.app c (cls ^ ".coe") us (params @ args))
        | exception Unify.Mismatch -> try_class rest in
  try_class ["CoeT";"CoeDep";"CoeHTCT";"CoeOut";"Coe";"CoeHead";"CoeTail"]

(* Init.Coe.CoeFun has a dependent output. Ask class search for the
   family before instantiating it at this particular receiver. Do not
   retry an ordinary function application whose argument failed. *)
let apply c ctx check fn args =
  let rec function_view seen fn =
    let ty = infer c false fn in
    match (whnf c ty).node with
    | Pi (dom,_) -> fn,dom
    | _ ->
        let reject () = fail "expected a function type, found %s" (show ty) in
        if not (Env.is_class c.env "CoeFun") || List.length seen >= 32 ||
           List.exists (Term.same ty) seen then reject ();
        let u = sort c (infer c true ty) in
        let q = Synth_instance.{cls="CoeFun";us=[Some u;None];args=[Some ty;None];exact=None} in
        match Synth_instance.create ~candidates c ctx q with
        | exception Unify.Mismatch -> reject ()
        | dict ->
            let _,us,params = Synth_instance.split (infer c true dict) in
            let next = Recursor.app c "CoeFun.coe" us (params @ [dict;fn]) in
            ignore (infer c true next);
            function_view (ty::seen) next in
  List.fold_left (fun fn x ->
    let fn,dom = function_view [] fn in
    mk c (App (fn,check dom x))) fn args

type argument = Abstract | Auto | Given of Term.t | Syntax of Parser.term | Goal | Hidden | Dictionary

let default c dom =
  match spine dom with
  | {node=Const ("optParam",_);_},[_;v] -> v
  | {node=Const ("autoParam",_);_},[ty;{node=Const ("List.mergeSort._auto_1",_);_}] ->
      (* Lean's default is fun a b => decide (a ≤ b). For Nat this
         is definitionally Nat.ble, as checked in the oracle suite. *)
      let v = const c "Nat.ble" in
      expect c v ty; v
  | _ -> fail "unsupported default argument %s" (show dom)

(* Keep the direct natural-number path after overload resolution.
   The shortcut is conditional on conversion, including the dictionary. *)
let specialize_method c name fn =
  (* Preserve heterogeneous dispatch for ++. The ordinary Append bridge
     can be projected early, so lowering only needs the original method. *)
  if name="HAppend.hAppend" then
    (match spine fn with
     | _,[a;_;_;dict] ->
         (match spine dict with
          | {node=Const ("instHAppendOfAppend",us);_},[_;inst] ->
              let candidate = Recursor.app c "Append.append" us [a;inst] in
              if Unify.compatible c fn candidate then candidate else fn
          | _ -> fn)
     | _ -> fn)
  else
  let op = match name with
    | "Add.add" -> "Nat.add" | "Mul.mul" -> "Nat.mul" | "Sub.sub" -> "Nat.sub"
    | "Div.div" | "HDiv.hDiv" -> "Nat.div" | "Mod.mod" -> "Nat.mod" | "HPow.hPow" -> "Nat.pow"
    | _ -> "" in
  if op = "" || Option.is_none (Env.find c.env op) then fn else
  let candidate = const c op in
  if Unify.compatible c fn candidate then candidate else fn

let optional dom = match head_name dom with
  | Some ("autoParam"|"optParam") -> true
  | _ -> false

let rec needs_context expected args ty = match args,ty.node with
  | Parser.Apply _::_,Pi ({node=Sort _;_},body) when expected<>None && body.loose>0 -> true
  | _::rest,Pi (_,b) -> needs_context expected rest b
  | [],Pi (dom,_) -> optional dom
  | _ -> false

(* Lean.Elab.App.typeMatchesBaseName stops at the first matching
   namespace. Keep the exposed pattern for parameter inference and
   check the receiver against the declared domain in the final pass. *)
let rec receiver_domain c owner dom =
  if head_name dom = Some owner then Some dom
  else Option.bind (Synth_instance.unfold c dom) (receiver_domain c owner)

let elaborate ?(contextual=Fun.const false) ?(hint=false) ?with_family ?check_hint ?ascribe c ctx ~synth ~check ~expected ?monad ?residual ?ascribed ?receiver ?head ?(complete=false) ~explicit d us args =
  let symbolic = function Parser.Ref ("_",[]) -> true | _ -> false in
  (* A projected polymorphic theorem has a synthesized lambda head.
     Instantiate its universe parameters along with its telescope. *)
  let fn us = match head with
    | Some x -> apply_levels c d us x
    | None -> mk c (Const (d.name,us)) in
  let kinds = if explicit then [] else d.binders in
  let special = function Parser.Named _ -> true | arg -> symbolic arg in
  if d.domains=[] && not complete && List.compare_lengths us d.params = 0 && (explicit ||
      (receiver = None && kinds = [] && not (needs_context expected args d.ty))) && not (List.exists special args) then begin
    Option.iter (fun r ->
      let n = List.length args in
      r := List.drop n d.labels,List.drop n d.binders) residual;
    apply c ctx check (fn us) args
  end else
  let named,args = Parser.arguments args in
  let s = start c d us in
  let rec arity ty = match ty.node with Pi (_,b) -> 1 + arity b | _ -> 0 in
  let remaining = if complete then Option.fold ~none:0 ~some:arity expected else 0 in
  let rec schedule acc ty kinds labels receiver named args =
    let finish () =
      (match named with
       | (id,_)::_ -> fail "unknown named argument %s of %s" id d.name
       | [] -> ());
      if receiver <> None then fail "no receiver argument of %s" d.name;
      List.rev acc,ty,args in
    match ty.node with
    | Pi (dom,body) ->
        let k,ks = next_binder kinds in
        let given,labels,named = Parser.next_argument labels named in
        let push ?known ?(pattern=dom) arg receiver args =
          let x = variable s dom in
          (match known with Some v -> collect s x v | None -> ());
          schedule ((x,pattern,arg)::acc) (inst c.a body x) ks labels receiver named args in
        let supply t = if symbolic t then Hidden else Syntax t in
        (match given with
         | Some (Parser.Apply _ as t) when expected<>None &&
             (match dom.node with Pi _ -> true | _ -> false) ->
             (* A named callback can determine the head of a goal before
                matching it against a wrapper around that callback. *)
             (match synth [] t with
              | v -> push ~known:v (Given v) receiver args
              | exception Failure _ when c.fuel>0 -> push (Syntax t) receiver args)
         | Some t -> push (supply t) receiver args
         | None ->
         let matched = match k,receiver with
           | (Explicit|Instance),Some (owner,v) ->
               Option.map (fun pattern -> pattern,v) (receiver_domain c owner dom)
           | _ -> None in
         match matched with
         | Some (pattern,v) ->
             if hint then collect s pattern (infer c true v);
             push ~pattern (Given v) None args
         | None ->
         match k,receiver,args with
         | _,None,[] when named=[] && complete && remaining > 0 && arity ty <= remaining -> finish ()
         | Strict,None,[] when named=[] && not complete -> finish ()
         | (Implicit|Strict),_,_ -> push Hidden receiver args
         | Instance,_,_ -> push Dictionary receiver args
         | Explicit,_,arg::rest -> push (supply arg) receiver rest
         | Explicit,None,[] when complete -> push Goal None []
         | Explicit,None,[] when not explicit && optional dom ->
             push Auto None []
         | Explicit,None,[] when named<>[] -> push Abstract None []
         | _ -> finish ())
    | _ -> finish ()
  in
  let slots,result,extra = schedule [] d.ty kinds d.labels receiver named args in
  (* A definition inferred from a partial application inherits both the
     abstracted names and the remaining part of the original telescope. *)
  if extra=[] then Option.iter (fun r ->
    let rec keep labels kinds = function
      | [] -> labels,kinds
      | (_,_,arg)::rest ->
          let name,labels = match labels with [] -> "_",[] | n::ns -> n,ns in
          let labels,kinds = keep labels (snd (next_binder kinds)) rest in
          if arg=Abstract then name::labels,Env.cons Explicit kinds else labels,kinds in
    r := keep d.labels d.binders slots) residual;
  if extra = [] then Option.iter (fun target ->
    let result = if named=[] then result else
      let gaps = List.filter_map (function x,_,Abstract -> Some x | _ -> None) slots in
      close c.a ~lambda:false gaps result in
    (* A partial application like id can get its entire domain from
       an abbreviation for a function type. Expose just the outer Pi. *)
    let target = match result.node,target.node with
      | Pi _,Pi _ -> target
      | Pi _,_ -> whnf c target
      | _ -> target in
    (* A common function in an equality need not be visible on either
       side of the goal before reduction. In that case let the supplied
       function and equality proof determine its input domain. *)
    match spine result,spine target with
    | ({node=Const ("Eq",_);_} as eq,[ty;{node=App (f,_);_};{node=App (g,_);_}]),
      (({node=Const ("Eq",_);_} as eq'),[actual;l;r])
        when f==g && List.exists ((==) f) s.vars &&
          (match l.node,r.node with App (a,_),App (b,_) -> not (same a b) | _ -> true) ->
        collect s eq eq'; collect s ty actual
    | _ -> collect s result target) expected;
  Option.iter (fun ty -> match spine ty with
    | {node=Const (name,vs);_},xs when name=d.name && List.length xs=List.length slots ->
        List.iter2 (collect_level s) (List.map (fun p -> Level.Param p) d.params) vs;
        List.iter2 (fun (x,_,k) arg -> if k=Hidden then collect s x arg) slots xs
    | _ -> ()) ascribed;
  let need () = List.length s.levels < List.length d.params ||
    List.exists (function x,_,Hidden -> Option.is_none (Unify.find s.values x) | _ -> false) slots in
  let cached = ref [] in
  let learn x dom v =
    cached := (x,v)::!cached;
    let ty = infer c true v in
    collect s dom ty;
    (* A receiver or argument can be a defined type whose normal form
       has already lost the namespace used in this telescope. *)
    if need () then begin
      let intermediate = match head_name dom with
        | Some id when head_name ty<>Some id ->
            expose_head c (fun n -> if id=n then Some () else None) ty
        | _ -> None in
      Option.iter (fun (_,t) -> collect s dom t) intermediate;
      if need () then begin
        let exposed = whnf c ty in
        (* A dependent projection such as Sigma.snd can become
           nondependent after specializing its family. Reduce beta
           redexes under the Pi before inferring a map result type. *)
        let exposed = match dom.node,exposed.node with
          | Pi _,Pi _ -> Equation.reduce_type c exposed
          | _ -> exposed in
        collect s dom exposed
      end
    end in
  List.iter (function x,dom,Given v -> learn x dom v | _ -> ()) slots;
  (* Learn hidden parameters of a single-constructor family from
     independently inferable fields of an anonymous constructor. The
     final pass still elaborates every field against its exact domain. *)
  let learn_fields dom fields = match spine dom with
    | {node=Const (owner,us);_},params ->
        (match (lookup c owner).kind with
         | Inductive {ctors=[name];indices=0;_} ->
             let ctor = lookup c name in
             let ty = apply_levels c ctor us ctor.ty in
             let ty = List.fold_left (fun ty x -> inst c.a (snd (pi c ty)) x) ty params in
             let rec loop ty xs = match ty.node,xs with
               | Pi (arg,rest),field::more ->
                   (match field with
                    | Parser.Hole | ProofBlock _ | Refine _ | Lambda _ | Anonymous _ | Refl | TermRefl | Assumption -> ()
                    | _ ->
                        (match synth [] field with
                         | v -> collect s arg (infer c true v)
                         | exception Failure _ when c.fuel>0 -> ()));
                   if rest.loose=0 then loop rest more
               | _ -> () in
             loop ty fields
         | _ -> ())
    | _ -> () in
  let delayed = ref [] in
  (* A constructor can constrain its own family parameters. For example
     Tree.pair (.item x) .empty learns the carrier from x before the
     expected type of .empty is known. *)
  let rec qualify dom = function
    | Parser.Dot id ->
        Option.map (fun owner -> Parser.Ref ("_root_." ^ owner ^ "." ^ id,[])) (head_name dom)
    | Apply (f,arg) -> Option.map (fun f -> Parser.Apply (f,arg)) (qualify dom f)
    | _ -> None in
  (* In lift (pure a), the receiver fixes the input family before
     the element type is known. Retry with just that family, leaving
     the inner application free to infer its own argument. *)
  let synth_argument dom arg =
    match synth [] arg with
    | v -> v
    | exception (Failure _ as err) when c.fuel>0 ->
        match with_family,dom.node with
        | Some retry,App (({node=Local _;_} as f),_) ->
            (match Synth_instance.resolve s f with
             | family -> retry family arg
             | exception Not_found -> raise err)
        | _ -> raise err in
  List.iter (function
    | _,_,Syntax arg when contextual arg -> ()
    | _,dom,Syntax (Parser.Anonymous fields) when need () -> learn_fields dom fields
    | _,_,Syntax (Parser.Lambda _ | Record _ | Dot _ | ListLit [] | Bounds | Refl | TermRefl | Assumption | Anonymous _ | Hole | ProofBlock _ | Refine _ | Decide) -> ()
    | _,dom,Syntax _ when (match spine dom with
        | ({node=Local _;_} as x),_::_ -> Class_info.mode (local_type x) = `Output
        | _ -> false) ->
        (* The instance supplies the output predicate. Matching valid xs i
           against i < xs.size as applications would assign valid := LT.lt.
           Check this argument after synthesizing the instance instead. *)
        ()
    | x,dom,Syntax arg when need () ->
        (match qualify dom arg with
         | None ->
             (match synth_argument dom arg with
              | v -> learn x dom v
              | exception Failure _ when c.fuel>0 &&
                  (match dom.node,arg with
                   | Pi _,_ -> true
                   | _,Parser.Apply _ -> check_hint<>None && head_name dom=Some "Eq"
                   | _ -> false) ->
                  delayed := (x,dom,arg)::!delayed
              | exception Failure _ when c.fuel>0 && (match arg with Ref _ -> true | _ -> false) ->
                  (* A later argument can supply the expected type for
                     a polymorphic constant such as none. *)
                  ())
         | Some ctor ->
             (* If still underconstrained, retry with the final domain. *)
             match synth [] ctor with
             | v -> learn x dom v
             | exception Failure _ when c.fuel>0 -> ())
    | _ -> ()) slots;
  (* Insert implicit lambdas when checking a bare function against a
     polymorphic callback. Its own implicit arguments still have to be
     inferred from the opened result, even if the arities coincide. *)
  let check_arg x target arg =
    let rec open_domain kinds ty = match kinds,ty.node with
      | (Implicit|Strict)::rest,Pi (dom,b) ->
          let v = fresh c.a dom in
          let body = open_domain rest (inst c.a b v) in
          mk c (Lam (dom,abstract c.a v body))
      | _ -> check ty arg in
    let rec find ds xs = match ds,xs with
      | ks::ds,(y,_,_)::xs -> if x==y then ks.kinds else find ds xs
      | _ -> [] in
    match arg with
    | (Parser.Ref _ | Parser.Lambda (false,_,None,_)) when d.domains<>[] -> open_domain (find d.domains slots) target
    | _ ->
        match check target arg with
        | v -> v
        | exception (Failure _ as err) when c.fuel>0 ->
            match target.node,ascribe,Unify.find s.values x with
            | Sort _,Some retry,Some value -> retry err value arg
            | _ -> raise err in
  (* An argument such as Id cannot choose a universe by itself. Use
     the now-known input type to specialize it, then learn the output. *)
  List.iter (fun (x,dom,arg) ->
    let us = delayed_levels s x in
    let target = Matcher.replace c s.values (apply_levels c d us dom) in
    let v = match check_hint with
      | Some f when head_name dom=Some "Eq" ->
          (* A chain can learn one endpoint from the outer goal and
             the other from the receiver. No temporary slot may escape. *)
          let proof = f target arg in
          if List.exists (fun x -> Matcher.occurs x proof) s.vars then
            fail "unresolved argument in equality proof";
          proof
      | _ -> check_arg x target arg in
    learn x dom v) (List.rev !delayed);
  (* In a do bind the surrounding monad is known before the action
     result type. Use it only for a still-unknown result constructor.
     Concrete source monads must stay intact for MonadLiftT. *)
  (match monad,result.node with
   | Some m,App (({node=Local _;_} as f),_) when extra=[] && Unify.find s.values f=None ->
       collect s f m
   | _ -> ());
  (* A matching local dictionary may determine output parameters left
     open by the explicit arguments. Recheck the complete goal below. *)
  List.iter (function
    | _,dom,Dictionary when need () ->
        let head = head_name dom in
        let choices = List.filter_map (fun (k,v) ->
          if k<>"$instance" then None else
          let ty = local_type v in
          if head_name ty=head then Some ty else None) ctx in
        (match choices with
         | [ty] ->
             (* A local of the right class can still have a different
                input. Only learn from it if every known argument fits. *)
             let trial = {s with values= !cached @ s.values} in
             (match Synth_instance.subgoal ~allow_inputs:true trial dom with
              | q when Synth_instance.agrees c q ty -> collect s dom ty
              | _ | exception (Not_found | Unify.Mismatch) -> ())
         | _ -> ())
    | _ -> ()) slots;
  (* Delay unannotated lambdas until their input types have been
     constrained by other arguments, even those to their right. *)
  let rec hints dom = match dom.node with
    | App ({node=Const (("outParam"|"semiOutParam"),_);_},family) -> hints family
    | Pi (input,body) ->
        (* A later argument can determine the input of a callback even
           under a type constructor (e.g. Array α). Do not let a
           dependent binder or an unsolved telescope variable escape. *)
        let input = if input.loose<>0 then None else
          match Synth_instance.resolve {s with values= !cached @ s.values} input with
          | t -> Some t
          | exception Not_found -> None in
        (match input with None -> [] | Some t -> t::hints body)
    | _ -> [] in
  let search = lazy (Synth_instance.create ~candidates c ctx) in
  let outputs () =
    let dicts = List.filter_map (function
      | x,dom,Dictionary when Unify.find s.values x=None -> Some (x,dom)
      | _ -> None) slots in
    if dicts<>[] then
      try Synth_instance.infer_outputs (Lazy.force search) s !cached dicts
      with Unify.Mismatch -> fail "cannot infer instance arguments of %s" d.name in
  List.iter (function
    | x,dom,Syntax (Parser.Lambda (_,_,ty,_) as arg) when need () ->
        (* The callback input of modify comes from MonadState's
           output parameter. Resolve ready dictionaries before opening
           an unannotated lambda with an unknown input type. *)
        let inputs = match hints dom with
          | [] when ty=None -> outputs (); hints dom
          | inputs -> inputs in
        if need () then learn x dom (synth inputs arg)
    | _ -> ()) slots;
  if need () then outputs ();
  let us = levels ~arguments:!cached s in
  (* Before elaborating later arguments, a synthesized law can determine
     the implicit operation it governs. For a bare projection the expected
     type already fixes the operation.
     Prefer the instance conclusion over a definitionally equal hint
     from the expected result. Recheck both arguments at their domains. *)
  let refine dom body v rest = match body.node,rest with
    | Pi (law,_),(y,_,Dictionary)::tail
      when tail<>[] && class_type c.env dom && Unify.find s.values y=None ->
        let head,args = spine law in
        (match List.find_index (fun t -> match t.node with Bound 0 -> true | _ -> false) args with
         | None -> v,rest
         | Some i ->
             let dict = Synth_instance.require (Lazy.force search) (inst c.a law v) in
             let actual,params = spine (infer c true dict) in
             let v = if same head actual && List.length args=List.length params then
               let candidate = List.nth params i in
               if defeq c candidate v then (expect c candidate dom; candidate) else v
               else v in
             s.values <- (y,dict)::s.values;
             v,rest)
    | _ -> v,rest in
  let rec build gaps fn ty slots = match slots with
    | [] -> close c.a ~lambda:true (List.rev gaps) (apply c ctx check fn extra)
    | (x,_,arg)::rest ->
        let dom,b = pi c ty in
        let v = match arg with
          | Abstract -> fresh c.a dom
          | Given v -> v
          | Goal ->
              (match Unify.find s.values x with Some v -> v | None -> check (Recursor.domain dom) Parser.Hole)
          | Hidden -> value s x
          | Dictionary ->
              (match Unify.find s.values x with
               | None -> Synth_instance.require (Lazy.force search) dom
               | Some v -> expect c v dom; v)
          | Auto ->
              (match spine dom with
               | {node=Const ("autoParam",_);_},[ty;{node=Const ("Array.set._auto_1",_);_}] ->
                   check ty Parser.Bounds
               | _ -> default c dom)
          | Syntax t ->
              (match Unify.find !cached x with Some v -> v | None -> check_arg x (Recursor.domain dom) t) in
        let v,rest = if arg=Hidden then refine dom b v rest else v,rest in
        let fn = mk c (App (fn,v)) in
        let fn = if arg = Dictionary then specialize_method c d.name fn else fn in
        let gaps = if arg=Abstract then v::gaps else gaps in
        build gaps fn (inst c.a b v) rest in
  build [] (fn us) (apply_levels c d us d.ty) slots
