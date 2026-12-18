(* Lean Meta/Match/Match.lean, slean-meta-match/src/match_/match_.rs.
   Specialize a matrix of patterns in source order. Produce ordinary
   eliminators directly, with no new constants or kernel reduction rules. *)
open Term
open Env
open Type_checker

type row = {
  patterns : Parser.pattern list;
  bindings : (string * Term.t) list;
  rhs : Parser.term;
  used : bool ref;
}

type call = {
  formals : Term.t list;
  major : Term.t;
  changing : Term.t list;
  indices : Term.t list;
  hypotheses : (Term.t * Term.t) list;
  dependent : bool;
  signature : Term.t;
  history : (Term.t * Term.t) option;
}

let member x xs = List.exists ((==) x) xs
let last xs = List.hd (List.rev xs)

(* Replace a fully applied recursive reference by the hypothesis supplied
   by the recursor. Every discarded argument must agree with its original
   parameter or the actual index of the smaller constructor field. *)
let recursive_call ?receiver c call elab args =
  let named,args = Parser.arguments args in
  let rec arguments ty formals kinds labels named acc args =
    match formals with
    | [] ->
        if named<>[] then fail "unknown named argument of %s" c.decl.name;
        List.rev acc,args
    | x::xs ->
        let k,ks = Env.next_binder kinds in
        let dom,body = pi c ty in
        let given,labels,named = Parser.next_argument labels named in
        let value,rest = match given,k,args with
          | _,Explicit,_ when x==call.major && Option.is_some receiver ->
              if given<>None then fail "duplicate recursive receiver";
              Option.get receiver,args
          | Some a,_,rest | None,Explicit,a::rest -> elab (Recursor.domain dom) a,rest
          | None,Explicit,[] ->
              (match spine dom with
               | {node=Const ("optParam",_);_},[_;v] -> v,[]
               | _ -> fail "partial recursive call to %s" c.decl.name)
          | _ -> x,args in
        expect c value dom;
        arguments (inst c.a body value) xs ks labels named ((x,value)::acc) rest
  in
  let actual,rest = arguments call.signature call.formals c.decl.binders c.decl.labels named [] args in
  let arg x = snd (List.find (fun (y,_) -> x == y) actual) in
  let smaller = arg call.major in
  let head,inputs = spine smaller in
  let reject () = fail "recursive call to %s must decrease on a recursive field" c.decl.name in
  let rec prior n history =
    match n.node with
    | App ({node=Const ("Nat.succ",_);_},k) ->
        if defeq c smaller k then mk c (Proj ("PProd",0,history))
        else prior k (mk c (Proj ("PProd",1,history)))
    | _ -> reject ()
  in
  let ih = match call.history with
    | Some (n,h) -> prior n h
    | None ->
        match List.find_opt (fun (field,_) -> field == head) call.hypotheses with
        | Some (_,ih) -> apps c.a ih inputs
        | None ->
            match List.find_opt (fun (field,_) -> same field smaller) call.hypotheses with
            | Some (_,ih) -> ih
            | None -> reject ()
  in
  let _,_,args = Inductive.ind_head c (infer c true smaller) in
  let indices = List.drop (List.length args - List.length call.indices) args in
  List.iter2 (fun i v ->
    if not (defeq c (arg i) v) then fail "recursive index mismatch") call.indices indices;
  List.iter (fun (x,v) ->
    if x != call.major && not (member x call.changing || member x call.indices) &&
       not (defeq c x v) then fail "changed fixed parameter of %s" c.decl.name) actual;
  List.fold_left (fun f a ->
    let dom,_ = pi c (infer c true f) in
    mk c (App (f,elab dom a))) (apps c.a ih (List.map arg call.changing)) rest

type action = Bind of string | Split of string * Parser.pattern list
            | Compare of [ `String of string | `Char of int | `Nat of Z.t ]

(* Expand a name to its constructor spine so a literal can share cases
   with explicit str, num and anonymous patterns in the same column. *)
let name_pattern id =
  let open Parser in
  List.fold_left (fun p -> function
    | `Str s -> Pattern ("Lean.Name.str",[p;Literal ("\"" ^ s ^ "\"")])
    | `Num i -> Pattern ("Lean.Name.num",[p;Pattern (string_of_int i,[])]))
    (Pattern ("Lean.Name.anonymous",[])) (Emit.components id)

let rec inspect ~scope ?(induction=false) c ty parent names = function
  | Parser.Rest -> fail "expected a constructor before .."
  | Parser.Alias _ -> fail "unexpected named pattern"
  | Parser.RecordPattern (fields,rest) ->
      let info = match Env.record_info c.env parent with
        | Some info -> info
        | None -> fail "record pattern requires a structure, found %s" parent in
      let labels = List.map fst fields in
      if List.length labels <> List.length (List.sort_uniq String.compare labels) then
        fail "duplicate field in record pattern for %s" parent;
      List.iter (fun label ->
        if not (List.mem label info.fields) then
          fail "unknown field %s in record pattern for %s" label parent) labels;
      let fields = List.map (fun label -> match List.assoc_opt label fields with
        | Some pattern -> pattern
        | None when rest -> Parser.Pattern ("_",[])
        | None -> fail "missing field %s in record pattern for %s" label parent) info.fields in
      inspect ~scope ~induction c ty parent names (Parser.Pattern ("⟨⟩",fields))
  | Parser.Literal s ->
      if induction then fail "expected a constructor for induction";
      (match s.[0],parent with
       | '"',"String" -> Compare (`String (String.sub s 1 (String.length s-2)))
       | '\'',"Char" -> Compare (`Char (Parser.character s))
       | '`',"Lean.Name" ->
           let id = match Parser.quoted_name s with
             | NameLit id -> id
             | ResolvedName id -> Scope.quoted c.env scope c.decl.line id
             | _ -> assert false in
           inspect ~scope c ty parent names (name_pattern id)
       | _ -> fail "literal pattern %s does not match %s" s parent)
  | Parser.Pattern (s,ps) ->
  let ctor name ps =
    if not (List.mem name names) then fail "%s is not a constructor of %s" name parent;
    let d = lookup c name in
    match d.kind with
    | Constructor _ when induction -> Split (name,ps)
    | Constructor k ->
        (* Only explicit fields consume positional patterns. Omitted
           fields become wildcard columns, including trailing .. . *)
        let rec fill n kinds ps =
          if n=0 then match ps with
            | [] | [Parser.Rest] -> []
            | _ -> fail "too many fields for %s" name
          else
            let kind,kinds = Env.next_binder kinds in
            match kind,ps with
            | Explicit,[] -> fail "too few fields for %s" name
            | Explicit,(Parser.Rest::_) | (Implicit|Strict|Instance),_ ->
                Parser.Pattern ("_",[]) :: fill (n-1) kinds ps
            | Explicit,p::ps -> p :: fill (n-1) kinds ps in
        Split (name,fill k.fields (List.drop k.params d.binders) ps)
    | _ -> fail "expected a constructor, found %s" name
  in
  if s="⟨⟩" then (match names with
    | [id] -> ctor id ps
    | _ -> fail "expected a single constructor for %s" parent)
  else if Parser.number s then begin
    if ps <> [] then fail "invalid numeral pattern";
    let n = Z.of_string s in
    if Z.gt n (Z.of_int 4096) then fail "numeral pattern too large";
    if Z.equal n Z.zero then ctor "Nat.zero" []
    else ctor "Nat.succ" [Parser.Pattern (Z.to_string (Z.pred n),[])]
  end else
  let tagged n = not induction && Env.is_match_pattern c.env n &&
    match Env.find c.env n with Some d -> d.line < c.decl.line | None -> false in
  let resolved n =
    if tagged n then inspect ~scope c ty parent names (Match_pattern.expand c ty (lookup c n) ps)
    else ctor n ps in
  if String.starts_with ~prefix:"." s then resolved (parent ^ s)
  else match Scope.resolve ~env:c.env scope (fun n -> List.mem n names || tagged n) s with
    | Some n -> resolved n
    | None when String.contains s '.' -> ctor s ps
    | None when List.mem (parent ^ "." ^ s) names -> ctor (parent ^ "." ^ s) ps
    | None when ps <> [] -> fail "unknown constructor %s of %s (expected %s)" s parent (String.concat ", " names)
    | None -> Bind s

let bind row name value =
  if name = "_" then row else
  if List.mem_assoc name row.bindings then fail "duplicate pattern variable %s" name else
  {row with bindings=(name,value)::row.bindings}

let replace c subst t =
  if subst = [] || t.top = 0 then t else
  rewrite c.a t ~skip:(fun _ e -> e.top = 0) ~leaf:(fun _ e ->
    match List.find_opt (fun (x,_) -> x == e) subst with
    | Some (_,v) -> v | None -> e)

let occurs = Unify.occurs

let family c value =
  let ty = whnf c (infer c true value) in
  let head,args = spine ty in
  let name,us,names = match head.node with
    | Const (s,us) ->
        (match (lookup c s).kind with
         | Inductive k -> s,us,k.ctors
         | _ -> s,us,[])
    | _ -> "",[],[]
  in ty,name,us,names,args

(* Synthesize a nondependent result type from a branch, then recheck
   all branches using that type. Locals introduced by pattern bindings
   must not occur in the resulting type. *)
let result_type ~scope c ~synth ctx values alternatives =
  let outer = c.a.locals in
  let rec introduce ctx value = function
    | Parser.Alias (name,p) -> introduce ((name,value)::ctx) value p
    | pattern ->
    tick c;
    let ty,parent,us,names,args = family c value in
    match inspect ~scope c ty parent names pattern with
    | Compare _ | Bind "_" -> ctx
    | Bind s -> (s,value)::ctx
    | Split (name,ps) ->
        let d = lookup c name in
        let count = match d.kind with Constructor k -> k.params | _ -> assert false in
        let ty = Recursor.specialize_params c d us (List.take count args) in
        let fields,_ = Inductive.bind c (List.length ps) ty in
        List.fold_left2 introduce ctx fields ps
  in
  let rec try_branch = function
    | [] -> fail "cannot infer match result, supply a result type"
    | (ps,body)::rest ->
        let ctx = List.fold_left2 introduce ctx values ps in
        match infer c true (synth ctx body) with
        | ty when ty.top <= outer -> ty
        | _ -> try_branch rest
        | exception Failure _ when c.fuel > 0 -> try_branch rest
  in try_branch alternatives

(* Lean.Elab.Match.generalize and Lean.Meta.GeneralizeVars. A match
   on d must also abstract x : F d and the locals whose types depend
   on x, in telescope order. The minor premises then reintroduce them
   at the constructor-specific types. *)
let generalize ?(forced=[]) ~fixed ~targets xs =
  let rec loop acc = function
    | [] -> List.rev acc
    | x::rest ->
        let depends y = y.top < x.top && occurs y (local_type x) in
        if (match x.node with Local _ -> true | _ -> false) &&
           not (member x targets || member x acc || member x fixed) &&
           (member x forced || List.exists depends targets || List.exists depends acc)
        then loop (x::acc) rest else loop acc rest
  in loop [] xs

let decision_cases c parent induction =
  parent = "Decidable" && not induction &&
  match Env.find c.env "Decidable.falseTrueCases" with
  | Some d -> d.line < c.decl.line
  | None -> false

let compile ~scope ?(forced=[]) ?(fixed=[]) ?(generalizing=true) ?(induction=false) ?branches c ~leaf ~ctx ~root ~call ~expected values alternatives =
  let rows = List.map (fun (patterns,rhs) ->
    {patterns;rhs;bindings=[];used=ref false}) alternatives in
  let rec solve induction ctx root call expected values rows =
    tick c;
    match rows,values with
    | [],[major] ->
        let ty,parent,us,names,args = family c major in
        if names<>[] && Option.is_none branches then fail "non-exhaustive pattern match";
        split induction ctx root call expected major ty [] parent us args []
    | [],_ -> fail "non-exhaustive pattern match"
    | row::_,[] ->
        row.used := true;
        leaf (row.bindings @ ctx) call expected row.rhs
    | _,major::tail ->
        let ty,parent,us,names,args = family c major in
        (* A literal may have hundreds of bits. When a Nat column
           contains a large literal, use checked equality for all its
           numeric keys, without building a successor chain. *)
        let rec large = function
          | Parser.Alias (_,p) -> large p
          | Parser.Pattern (s,[]) when Parser.number s ->
              Z.gt (Z.of_string s) (Z.of_int 4096)
          | _ -> false in
        let numeric = parent="Nat" && not induction &&
          List.exists (fun row -> match row.patterns with p::_ -> large p | [] -> false) rows in
        let actions = List.map (fun row ->
          match row.patterns with
          | p::ps ->
              let rec peel row = function
                | Parser.Alias (name,sub) -> peel (bind row name major) sub
                | Parser.Pattern (s,[]) when numeric && Parser.number s ->
                    Compare (`Nat (Z.of_string s)),{row with patterns=ps}
                | p -> inspect ~scope ~induction c ty parent names p,{row with patterns=ps} in
              peel row p
          | [] -> fail "missing pattern") rows in
        if List.exists (function Compare _,_ -> true | _ -> false) actions then begin
          (* Retain wildcard rows on both paths, in their original order.
             Different literal tests are disjoint. Each successful test
             consumes a column and the default excludes all tested keys. *)
          let select key = List.filter_map (function
            | Bind s,row -> Some (bind row s major)
            | Compare value,row when key=Some value -> Some row
            | Compare _,_ -> None
            | Split _,_ -> fail "mixed scalar literals and constructor patterns") actions in
          let branch key = solve false ctx root call expected tail (select key) in
          let keys = List.filter_map (function Compare v,_ -> Some v | _ -> None) actions
            |> List.sort_uniq compare in
          let u = sort c (infer c true expected) in
          List.fold_right (fun key otherwise ->
            let value,eq = match key with
              | `Nat n -> nat c n,"Nat.decEq"
              | `String s -> mk c (Str s),"String.decEq"
              | `Char i -> Recursor.app c "Char.ofNat" [] [nat c (Z.of_int i)],"instDecidableEqChar" in
            let p = Recursor.app c "Eq" [Level.Succ Zero] [ty;major;value] in
            let test = Recursor.app c eq [] [major;value] in
            Recursor.app c "ite" [u] [expected;p;test;branch (Some key);otherwise])
            keys (branch None)
        end else if List.for_all (function Bind _,_ -> true | _ -> false) actions then
          let rest = List.map (function
            | Bind s,row -> bind row s major | _ -> assert false) actions in
          solve false ctx root call expected tail rest
        else
          split induction ctx root call expected major ty tail parent us args actions
  and split induction ctx root call expected major ty tail parent us args actions =
    let elim = lookup c (parent ^ ".rec") in
    let nparams,nindices,rules,cases = match elim.kind with
      | Recursor r -> r.params,r.indices,r.rules,r.motives<>1
      | _ -> fail "missing recursor for %s" parent in
    (* A case split on one member of a mutual or nested block needs
       no induction hypotheses for its siblings. Use the checked
       casesOn wrapper, whose major premise precedes its branches. *)
    if cases && induction then fail "induction on %s requires multiple motives" parent;
    let elim = if cases then lookup c (parent ^ ".casesOn") else elim in
    (* Lean registers a separate cases eliminator for Decidable. Its
       two minor premises supply proofs of ¬p and p respectively. Keep
       ordinary structure pattern matching on the primitive recursor. *)
    let elim,rules =
      if Option.is_some branches && decision_cases c parent induction then
        lookup c "Decidable.falseTrueCases",["Decidable.isFalse",1;"Decidable.isTrue",1]
      else elim,List.map (fun (r:Env.rule) -> r.ctor,r.fields) rules in
    let params = List.take nparams args and indices = List.drop nparams args in
    if List.length indices <> nindices then fail "incomplete match type";
    let is_local x = match x.node with Local _ -> true | _ -> false in
    if not (List.for_all is_local indices) ||
       List.length (List.sort_uniq Int.compare (List.map (fun x -> x.id) indices)) <> nindices
    then fail "indexed match needs distinct variable indices";
    let local = if is_local major then major else fresh c.a ty in
    (* A direct match in the declaration body can introduce structural
       recursion. Generalize independent arguments so accumulators can
       change. Parameters of the inductive family remain fixed. *)
    let recursive = match root with
      | Some (formals,signature) when member major formals &&
             List.for_all (fun i -> member i formals) indices ->
          Some (formals,signature)
      | _ -> None
    in
    let dependents xs =
      let forced = if induction then forced else [] in
      if List.exists (fun x -> member x (local::indices) || occurs x ty) forced then
        fail "cannot generalize the induction target or its parameters";
      if generalizing then generalize ~forced ~fixed ~targets:(local::indices) xs else [] in
    let changing = match recursive with
      | None ->
          (* Later columns may be constructor fields which depend on
             the current column, before any row has bound their names.
             Local creation order gives one telescope even when earlier
             splits have replaced variables in the context. *)
          let locals = List.rev_map snd ctx in
          let locals = match tail with
            | [] -> locals
            | _ -> List.sort_uniq (fun x y -> Int.compare x.top y.top)
                     (List.filter is_local (tail @ locals)) in
          let dependents = dependents locals in
          (* A more specific row, e.g. [x] before x::xs, can force a
             second split on the recursive field xs. Generalize its
             hypothesis over that split so its type follows the field
             when a later row binds the reconstructed constructor. *)
          dependents @ (match call with
           | Some info when info.dependent && info.history=None ->
               List.filter_map (fun (field,ih) ->
                 if occurs local field then Some ih else None) info.hypotheses
           | _ -> [])
      | Some (formals,_) ->
          let dependents = dependents formals in
          let rec select kinds = function
            | [] -> []
            | x::xs ->
                let k,ks = Env.next_binder kinds in
                let rest = select ks xs in
                if ((k = Explicit && (generalizing || not (occurs major (local_type x)))) ||
                    member x dependents) && x != major && not (occurs x ty)
                then x::rest else rest
          in select c.decl.binders formals
    in
    let goal = close c.a ~lambda:false changing expected in
    (* Nested natural patterns need results for more than the immediate
       predecessor. Carry Nat.below as an extra argument of the decision
       tree and specialize its type at each split. Nat.brecOn builds
       the history using only primitive recursion. *)
    let nested = List.exists (function
      | Split ("Nat.succ",[Parser.Pattern (s,ps)]),_ ->
          ps <> [] || Parser.number s || s = ".zero" || s = "Nat.zero"
      | _ -> false) actions in
    let self = Parser.reference_rank (fun s -> if Scope.self scope c.decl.name s then 1 else 0) in
    let course = match recursive with
      | Some _ when parent = "Nat" && nested &&
                    List.exists (fun (_,row) -> self row.rhs <> 0) actions ->
          let m = close c.a ~lambda:true [major] goal in
          let u = sort c (infer c true goal) in
          let below = apps c.a (mk c (Const ("Nat.below",[u]))) [m;major] in
          Some (m,u,fresh c.a below)
      | _ -> None
    in
    let history = match course,call with
      | Some (_,_,b),_ -> Some (major,b)
      | _,Some {history=Some (n,b);_} when is_local major && occurs major n -> Some (n,b)
      | _ -> None
    in
    let extra = match history with None -> [] | Some (_,b) -> [b] in
    let goal = close c.a ~lambda:false extra goal in
    let dependent = List.exists (fun x -> occurs x goal) (local::indices) in
    let motive = close c.a ~lambda:true (indices @ [local]) goal in
    let u = sort c (infer c true goal) in
    let levels = if List.length elim.params = List.length us then begin
      if not (Level.zero u) then fail "invalid elimination of %s into data" parent;
      us
    end else u::us in
    let recfn = apps c.a (mk c (Const (elim.name,levels))) (params @ [motive]) in
    let major_args = indices @ [major] in
    let recfn = if cases then apps c.a recfn major_args else recfn in
    let minor f (ctor_name,field_count) =
      let domain,_ = pi c (infer c false f) in
      let fields,rest = Inductive.bind c field_count domain in
      (* Stop at the motive application. Normalizing this application
         would confuse arguments of the result with extra hypotheses. *)
      let ihs,result = Recursor.binders c ~reduce:false rest in
      let h,targets = spine result in
      if h != motive || List.length targets <> nindices+1 then
        fail "malformed minor premise of %s" elim.name;
      let intro = last targets in
      let goal = beta c.a motive targets in
      let generalized = extra @ changing in
      let changed,expected = Inductive.bind c (List.length generalized) goal in
      let subst = List.combine (indices @ [local] @ generalized) (targets @ changed) in
      let history = Option.map (fun (n,b) -> replace c subst n,replace c subst b) history in
      let subst_ctx = List.map (fun (s,x) -> s,replace c subst x) in
      let columns = if induction then fields @ ihs else fields in
      let wild = List.map (fun _ -> Parser.Pattern ("_",[])) columns in
      let specialize (action,row) =
        let row = {row with bindings=subst_ctx row.bindings} in
        match action with
        | Bind s ->
            Some (bind {row with patterns=wild @ row.patterns} s intro)
        | Split (ctor,ps) when ctor = ctor_name ->
            let ps = if induction then ps @ List.drop (List.length ps) wild else ps in
            if List.length ps <> List.length columns then
              fail "%s needs %d fields and induction hypotheses" ctor (List.length columns);
            Some {row with patterns=ps @ row.patterns}
        | Split _ -> None
        | Compare _ -> assert false
      in
      let rows = List.filter_map specialize actions in
      if rows = [] && Option.is_none branches then fail "missing alternative for %s" ctor_name;
      let call = match recursive with
        | None ->
            (match call,history with
             | Some info,Some _ -> Some {info with history}
             | Some info,None when info.hypotheses<>[] ->
                 (* For a constant motive only the lookup key changes.
                    Passing an unused IH into the inner recursor would
                    force a linear traversal even for a small test. *)
                 Some {info with hypotheses=List.map (fun (field,ih) ->
                   replace c subst field,replace c subst ih) info.hypotheses}
             | _ -> call)
        | Some (formals,signature) ->
            let hypotheses = List.map (fun ih ->
              let _,body = Recursor.binders c ~reduce:false (local_type ih) in
              let _,xs = spine body in
              let field,_ = spine (last xs) in
              if not (member field fields) then fail "unexpected recursive field";
              field,ih) ihs in
            Some {formals;signature;major;indices;changing;hypotheses;dependent;history}
      in
      let body = match branches with
        | None -> solve false (subst_ctx ctx) None call expected
            (columns @ List.map (replace c subst) tail) rows
        | Some branch -> branch (subst_ctx ctx) call expected ctor_name columns in
      let branch = close c.a ~lambda:true (fields @ ihs @ changed) body in
      expect c branch domain;
      mk c (App (f,branch))
    in
    let tree = List.fold_left minor recfn rules in
    let tree = if cases then tree else apps c.a tree major_args in
    match course with
    | None -> apps c.a tree (extra @ changing)
    | Some (m,u,_) ->
        let step = close c.a ~lambda:true [major] tree in
        apps c.a (mk c (Const ("Nat.brecOn",[u]))) (m::major::step::changing)
  in
  let result = solve induction ctx root call expected values rows in
  List.iteri (fun i row ->
    if not !(row.used) then fail "redundant alternative %d" (i+1)) rows;
  result

(* Case tactics consume each minor premise under its specialized motive,
   in constructor order. No pattern-matrix rows are used on this path. *)
let cases ~scope ?fixed ?forced ?induction c ~ctx ~call ~expected major branches =
  compile ~scope ?fixed ?forced ?induction ~branches c ~leaf:(fun _ _ _ _ -> assert false)
    ~ctx ~root:None ~call ~expected [major] []
