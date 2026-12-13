(* Lean.Meta.SimpTheorems, Lean.Meta.DiscrTree and slean-sym/simp.
   Discrimination only selects candidates. Each proof still has to
   specialize, type-check and justify the actual rewrite. *)
open Term
open Env

let rec equation ty = match ty.node with
  | Pi (_,body) -> equation body
  | _ -> match spine ty with
    | {node=Const ("Eq",_);_},[_;lhs;rhs]
    | {node=Const ("Iff",_);_},[lhs;rhs] -> Some (lhs,rhs)
    | _ -> None

let pattern d =
  match equation d.ty with
  | Some (lhs,_) ->
      (match spine lhs with
       | {node=Const (head,_);_},args -> Some (head,args)
       | _ -> None)
  | None -> None

(* Like Lean's isPerm, compare the structure after opening the outer
   telescope with metavariables. Keep variables bound inside a lambda
   rigid. A permutative rule must decrease the term order when used. *)
let perm lhs rhs =
  let seen = Hashtbl.create 16 in
  let rec go depth x y =
    x==y || Hashtbl.mem seen (depth,x.id,y.id) ||
    (Hashtbl.add seen (depth,x.id,y.id) ();
     match x.node,y.node with
     | Bound i,Bound j -> i=j || (i>=depth && j>=depth)
     | App (f,a),App (g,b) -> go depth f g && go depth a b
     | Pi (a,b),Pi (x,y) | Lam (a,b),Lam (x,y) -> go depth a x && go (depth+1) b y
     | Let (a,b,c),Let (x,y,z) -> go depth a x && go depth b y && go (depth+1) c z
     | Proj (_,i,a),Proj (_,j,b) -> i=j && go depth a b
     | _ -> Node_key.equal x.node y.node) in
  go 0 lhs rhs

(* Record rigid data arguments. Leave proofs, class parameters, offsets
   and unknown or reducible heads as wildcards. Over-approximating a
   path costs another checked candidate, never an unchecked rewrite. *)
let source_keys env head args =
  let rec data ty = match ty.node with
    | Pi (_,body) -> data body
    | _ ->
        match spine ty with
        | {node=Const (name,_);_},_ ->
            (match find env name with
             | Some {kind=Inductive _;ty;_} ->
                 let rec sort t = match t.node with
                   | Pi (_,body) -> sort body
                   | Sort Level.Zero -> false
                   | Sort _ -> true
                   | _ -> false in
                 sort ty
             | _ -> false)
        | _ -> false in
  let rec argument t acc =
    match spine t with
    | {node=Nat n;_},[] -> LitNat n::acc
    | {node=Str s;_},[] -> LitStr s::acc
    | {node=Const ("Nat.zero",_);_},[] -> LitNat Z.zero::acc
    | {node=Const ("OfNat.ofNat",_);_},[{node=Const ("Nat",_);_};{node=Nat n;_};_] ->
        LitNat n::acc
    | {node=Const (("Nat.succ"|"Nat.add"|"HAdd.hAdd"|"Add.add"),_);_},_ -> Star::acc
    | {node=Const (name,_);_},xs ->
        (match find env name with
         | Some {kind=Definition (rank,_);_} when rank=max_int -> Star::acc
         | Some d when data d.ty -> application name d.binders xs acc
         | _ -> Star::acc)
    | _ -> Star::acc
  and application name kinds xs acc =
    let rec loop kinds = function
      | [] -> acc
      | t::ts ->
          let k,ks = next_binder kinds in
          let tail = loop ks ts in
          if k=Explicit then argument t tail else Star::tail in
    ConstKey (name,List.length xs)::loop kinds xs in
  match find env head with
  | Some d -> application head d.binders args []
  | None -> ConstKey (head,List.length args) :: List.map (fun _ -> Star) args

let rec equality ty = match ty.node with
  | Pi (_,body) -> equality body
  | _ -> match (fst (spine ty)).node with Const ("Eq",_) -> true | _ -> false

(* Lean stores an equality proof in the simp extension, retaining the
   original theorem as the name used for erasure and priorities. *)
let auxiliary c d =
  if equality d.ty then [] else
  let a = c.Type_checker.a in
  let xs,result = Recursor.binders c ~reduce:false d.ty in
  let us = List.map (fun p -> Level.Param p) d.params in
  let proof = Recursor.app c d.name us xs in
  let lhs,rhs,body = match spine result with
    | {node=Const ("Iff",_);_},[p;q] -> p,q,Recursor.app c "propext" [] [p;q;proof]
    | {node=Const ("Not",_);_},[p] ->
        p,make a (Const ("False",[])),Recursor.app c "eq_false" [] [p;proof]
    | _ -> result,make a (Const ("True",[])),Recursor.app c "eq_true" [] [result;proof] in
  let eq = Recursor.app c "Eq" [Succ Zero] [make a (Sort Zero);lhs;rhs] in
  [{d with name=d.name ^ "._simp_1";line=d.line+1;ty=close a ~lambda:false xs eq;
           kind=Theorem (close a ~lambda:true xs body)}]

let source env ~theorem priority origin ds =
  let find name = List.find (fun d -> d.name=name) ds in
  let d = find origin in
  if theorem then
    let d = if equality d.ty then d else find (origin ^ "._simp_1") in
    match equation d.ty,pattern d with
    | Some (x,y),Some (head,args) ->
        let keys = source_keys env head args in
        d,SimpTheorem {origin;priority;post=true;inv=false;perm=perm x y;keys}
    | _ -> failwith ("expected a simp equality with a constant head: " ^ d.name)
  else match d.kind with
    | Definition _ -> d,SimpUnfold
    | _ -> failwith ("simp requires an exposed definition: " ^ d.name)

let priority = function SimpUnfold -> -1 | SimpTheorem k -> k.priority

let empty = {rules=[];star=None;children=Discr.empty}

(* Paths share immutable prefixes within each head. Readers keep the
   whole head bucket as their incremental witness, including misses.
   Serial numbers preserve registration order across wildcard paths. *)
let bucket = function
  | ConstKey (name,_) -> Some name
  | ProjKey (name,i,_) -> Some ("$proj." ^ name ^ "." ^ string_of_int i)
  | Arrow -> Some "$forall"
  | _ -> None

let register env d kind =
  let path = match kind with
    | SimpUnfold ->
        (match d.kind with Definition _ -> Some (d.name,[]) | _ -> None)
    | SimpTheorem k ->
        (match k.keys with
         | key::_ -> Option.map (fun head -> head,k.keys) (bucket key)
         | [] -> None) in
  match path with
  | None -> env
  | Some (head,keys) ->
      let update old =
        let b = Option.value ~default:{serial=0;tree=empty} old in
        let rec add node = function
          | [] -> {node with rules=(b.serial,d.name,kind)::node.rules}
          | Star::rest -> {node with star=Some (add (Option.value ~default:empty node.star) rest)}
          | key::rest ->
              let child prev = Some (add (Option.value ~default:empty prev) rest) in
              {node with children=Discr.update key child node.children} in
        Some {serial=b.serial+1;tree=add b.tree keys} in
      {env with simp=Names.update head update env.simp}

(* Lean may store a path after reducing the left side. In particular
   ne_eq is keyed under Not (Eq ...), while its type still says Ne.
   Keep a path for the written head too. The original proof and its
   direction are checked at the actual occurrence. *)
let publish env d kind =
  let env = register env d kind in
  match kind with
  | SimpTheorem ({keys=key::_;inv=false;_} as k) ->
      (match pattern d with
       | Some (name,args) when bucket key<>Some name ->
           let keys = ConstKey (name,List.length args)::List.map (fun _ -> Star) args in
           register env d (SimpTheorem {k with keys})
       | _ -> env)
  | _ -> env

(* Lean.Meta.DiscrTree.getMatch. A star consumes a complete argument.
   Only inspect a subtree when a non-wildcard edge can distinguish it.
   Avoid delta-reducing ordinary definitions: two iterators may be
   convertible, yet require different simplification rules. *)
let lookup_path (c:Type_checker.checker) f args =
  let rec classify f args =
    let arity = List.length args in
    match f.node,args with
    | Lam _,_::_ -> Type_checker.tick c; inspect (beta c.a f args)
    | Let (_,v,b),_ -> Type_checker.tick c; inspect (apps c.a (inst c.a b v) args)
    | Lam (_,{node=App (fn,{node=Bound 0;_});_}),[] when fn.loose=0 -> inspect fn
    | Const ("Nat.zero",_),[] -> LitNat Z.zero,[]
    | Const ("OfNat.ofNat",_),[{node=Const ("Nat",_);_};{node=Nat n;_};_] -> LitNat n,[]
    | Const (name,_),_ -> ConstKey (name,arity),args
    | Nat n,[] -> LitNat n,[]
    | Str v,[] -> LitStr v,[]
    | Pi (dom,_),[] -> Arrow,[dom]
    | Proj (id,i,target),_ -> ProjKey (id,i,arity),target::args
    | _ -> Other,[]
  and inspect x =
    let f,args = spine x in
    classify f args in
  let rec visit node todo acc =
    Type_checker.tick c;
    match todo with
    | [] -> List.rev_append node.rules acc
    | x::rest ->
        let acc = match node.star with None -> acc | Some child -> visit child rest acc in
        if Discr.is_empty node.children then acc else
        let rec exact x =
          let key,args = inspect x in
          match Discr.find_opt key node.children with
          | Some child -> visit child (args @ rest) acc
          | None ->
              match Synth_instance.unfold c x with
              | Some y -> exact y
              | None -> acc in
        exact x in
  let root = match f.node with
    | Const (id,_) -> ConstKey (id,List.length args),args
    | Proj (id,i,target) -> ProjKey (id,i,List.length args),target::args
    | Pi (dom,_) -> Arrow,[dom]
    | _ -> Other,[] in
  match Option.bind (bucket (fst root)) (simp_rules c.env) with
  | None -> []
  | Some b ->
      (* Lean.Meta.DiscrTree.getMatchWithExtra. A theorem may match
         only the function part of an application, e.g. map id = id.
         Look up just the registered arities of this head. *)
      let matches = match fst root with
        | ConstKey (_,arity) ->
            Discr.fold (fun key node acc -> match key with
              | ConstKey (_,n) when n<=arity ->
                  visit node (if n=arity then args else List.take n args) acc
              | _ -> acc) b.tree.children b.tree.rules
        | key -> match Discr.find_opt key b.tree.children with
          | None -> b.tree.rules
          | Some node -> visit node (snd root) b.tree.rules in
      List.sort (fun (i,_,k) (j,_,l) ->
        let ord = Int.compare (priority l) (priority k) in
        if ord<>0 then ord else Int.compare i j) matches

(* Like DiscrTree.reduceUntilBadKey, look through abbreviations unless
   doing so would lose the head. Retain the original path for local
   declarations and use the original application in the proof. *)
let candidates (c:Type_checker.checker) f args =
  let rec at f args =
    let arity = List.length args in
    let matches = lookup_path c f args in
    let here = List.map (fun ((_,_,kind) as rule) ->
      let extra = match kind with
        | SimpTheorem {keys=ConstKey (_,n)::_;_} -> arity-n
        | _ -> 0 in
      extra,rule) matches in
    match f.node with
    | Const (name,us) ->
        (match find c.env name with
         | Some ({kind=Definition (rank,body);_} as d) when rank=max_int && d.line<c.decl.line ->
             Type_checker.tick c;
             let head,ys = spine (beta c.a (Type_checker.apply_levels c d us body) args) in
             (match head.node with
              | Const _ | Proj _ | Pi _ -> here @ at head ys
              | _ -> here)
         | _ -> here)
    | _ -> here in
  at f args
