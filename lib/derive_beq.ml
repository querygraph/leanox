(* Lean.Elab.Deriving.{BEq,ReflBEq,LawfulBEq} and slean-tactic's
   elab/deriving/{beq,refl_beq,lawful_beq}. Construct kernel terms in
   the worker's arena. Proofs refer to the actual selected comparison. *)
open Env
open Term
open Type_checker

type comparison = Proof | Recursive | Field of Level.t * Term.t
type row = { ctor : string; left : Term.t list; right : Term.t list;
             fields : comparison list }

let generate ~fuel ~line ~name ~kind a env owner =
  let d = match Env.find env owner with
    | Some d -> d | None -> fail "unknown deriving target %s" owner in
  let cls = match kind with
    | "deriveBEq" -> "BEq"
    | "deriveReflBEq" -> "ReflBEq"
    | "deriveLawfulBEq" -> "LawfulBEq"
    | _ -> fail "unsupported derivation %s" kind in
  let header = {d with name;line;kind=Axiom} in
  let c = {(checker ~fuel env header) with a} in
  let us = List.map (fun p -> Level.Param p) d.params in
  let app = Recursor.app c and apply = apps a and fresh = fresh a in
  let lam = close a ~lambda:true and pi = close a ~lambda:false in
  let unsupported reason = fail "cannot derive %s for %s: %s" cls owner reason in
  let ps,u,ctors = match d.kind with
    | Inductive {params;ctors;indices=0;nested=0;all=[_];_} ->
        let ps,result = Inductive.bind c params d.ty in
        ps,sort c result,ctors
    | _ -> unsupported "expected a single non-indexed, non-nested inductive" in
  let level l = match Level.predecessor l with
    | Some v -> v | None -> unsupported "expected a type in Type" in
  let v = level u and one = Level.Succ Level.Zero in
  let ty = app owner us ps in
  let comparison l t = app "BEq" [l] [t] in
  let dictionaries = List.filter_map (fun p ->
    match (whnf c (local_type p)).node with
    | Sort l when not (Level.zero l) ->
        let l = level l in Some (l,p,fresh (comparison l p))
    | _ -> None) ps in
  let requirements = if cls="BEq" then [] else
    List.map (fun (l,p,b) -> fresh (app cls [l] [p;b])) dictionaries in
  let dicts = List.map (fun (_,_,b) -> b) dictionaries @ requirements in
  let args = ps @ dicts in
  let binders = Env.hidden (List.length ps) @ List.map (fun _ -> Instance) dicts in
  let header = {header with binders} in
  let ctx = List.map (fun x -> "$instance",x) dicts in
  let instance = Application.instance c ctx in
  let target = lazy (instance (comparison v ty)) in
  let bool = const c "Bool" and yes = const c "Bool.true" and no = const c "Bool.false" in
  let eq l t x y = app "Eq" [l] [t;x;y] in
  let refl l t x = app "Eq.refl" [l] [t;x] in
  let holds x = eq one bool x yes in
  let and_ x y = app "Bool.and" [] [x;y] in
  let test t l b x y = app "BEq.beq" [l] [t;b;x;y] in
  let check x y = test ty v (Lazy.force target) x y in
  let intro row xs = app row.ctor us (ps @ xs) in
  let x = fresh ty and y = fresh ty in
  let rows = List.map (fun ctor ->
    let cd = lookup c ctor in
    let n = match cd.kind with Constructor k -> k.fields | _ -> assert false in
    let fields () = fst (Inductive.bind c n (Recursor.specialize_params c cd us ps)) in
    let left = fields () and right = fields () in
    let classify z =
      let t = local_type z in
      if List.exists (fun p -> Matcher.occurs p t) left &&
          (cls="LawfulBEq" || not (is_prop c t)) then unsupported "dependent fields";
      if is_prop c t then Proof
      else if defeq c t ty then Recursive
      else let l = level (sort c (infer c true t)) in
        Field (l,instance (comparison l t)) in
    {ctor;left;right;fields=List.map classify left}) ctors in
  let rec_on l motive branches x =
    app (owner ^ ".rec") (l::us) (ps @ [motive] @ branches @ [x]) in
  let cases l motive branches y =
    app (owner ^ ".casesOn") (l::us) (ps @ [motive;y] @ branches) in
  let hypotheses row motive =
    List.filter_map (function Recursive,z -> Some (z,fresh (motive z)) | _ -> None)
      (List.combine row.fields row.left) in
  let ih ihs z = snd (List.find (fun (x,_) -> x==z) ihs) in
  let triples row ys = List.combine row.fields (List.combine row.left ys) in
  let rec conjunction = function
    | [] -> yes | [b] -> b | b::bs -> and_ b (conjunction bs) in
  let compare () =
    (* A single tag function avoids a quadratic decision matrix on enums.
       Share all other mismatch branches across rows. *)
    if List.length rows >= 2 && List.for_all (fun row -> row.left=[]) rows then
      let branches = List.mapi (fun i _ -> mk c (Nat (Z.of_int i))) rows in
      let tag = lam [x] (cases one (lam [x] (const c "Nat")) branches x) in
      app "Nat.beq" [] [apply tag [x];apply tag [y]]
    else
      let result = pi [y] bool in
      let misses = List.map (fun r -> lam r.right no) rows in
      let branch r =
        let ihs = hypotheses r (fun _ -> result) in
        let tests = List.filter_map (function
          | Proof,_ -> None
          | Recursive,(x,y) -> Some (apply (ih ihs x) [y])
          | Field (l,b),(x,y) -> Some (test (local_type x) l b x y)) (triples r r.right) in
        let hit = lam r.right (conjunction tests) in
        let branches = List.map2 (fun s miss -> if r==s then hit else miss) rows misses in
        lam (r.left @ List.map snd ihs @ [y]) (cases one (lam [y] bool) branches y) in
      let l = sort c (infer c true result) in
      apply (rec_on l (lam [x] result) (List.map branch rows) x) [y] in
  let reflexivity () =
    let motive x = holds (check x x) in
    let rec combine = function
      | [] -> yes,refl one bool yes
      | [t] -> t
      | (b,h)::rest ->
          let tail,p = combine rest in
          let z = fresh bool in
          let congr = app "congrArg" [one;one] [bool;bool;b;yes;lam [z] (and_ z tail);h] in
          let both = and_ b tail in
          both,app "Eq.trans" [one] [bool;both;tail;yes;congr;p] in
    let branch r =
      let ihs = hypotheses r motive in
      let tests = List.filter_map (function
        | Proof,_ -> None
        | Recursive,x -> Some (check x x,ih ihs x)
        | Field (l,b),x ->
            let t = local_type x in
            let inst = instance (app "ReflBEq" [l] [t;b]) in
            Some (test t l b x x,app "ReflBEq.rfl" [l] [t;b;inst;x]))
          (List.combine r.fields r.left) in
      lam (r.left @ List.map snd ihs) (snd (combine tests)) in
    lam [x] (rec_on Zero (lam [x] (motive x)) (List.map branch rows) x) in
  (* Eliminate a successful conjunction by cases on its first operand.
     This avoids relying on propositional extensionality. *)
  let split = lazy (
    let p = fresh bool and q = fresh bool in
    let both p = app "And" [] [holds p;holds q] in
    let motive p = pi [fresh (holds (and_ p q))] (both p) in
    let h = fresh (holds no) and k = fresh (holds q) in
    let impossible = app "False.elim" [Zero] [both no;app "Bool.false_ne_true" [] [h]] in
    let intro = app "And.intro" [] [holds yes;holds q;refl one bool yes;k] in
    lam [p;q] (app "Bool.rec" [Zero] [lam [p] (motive p);lam [h] impossible;lam [k] intro;p])) in
  let soundness () =
    let goal x y = pi [fresh (holds (check x y))] (eq u ty x y) in
    let motive x = pi [y] (goal x y) in
    let branch r =
      let lhs = intro r r.left in
      let ihs = hypotheses r motive in
      let second s =
        let rhs = intro s s.right in
        let h = fresh (holds (check lhs rhs)) in
        let body = if r!=s then
          app "False.elim" [Zero] [eq u ty lhs rhs;app "Bool.false_ne_true" [] [h]]
        else
          let fields = triples r s.right in
          let tests = List.filter_map (function
            | Proof,_ -> None
            | Recursive,(x,y) -> Some (check x y)
            | Field (l,b),(x,y) -> Some (test (local_type x) l b x y)) fields in
          let rec suffixes = function
            | [] -> [] | [b] -> [b]
            | b::bs -> let tail = suffixes bs in and_ b (List.hd tail)::tail in
          let rec prove done_ before proof tests suffix h = function
            | [] -> proof
            | (Proof,(_,y))::more -> prove (y::done_) before proof tests suffix h more
            | (kind,(x,y))::more ->
                let t = local_type x in
                let l = sort c (infer c true t) in
                let here,later = match List.tl suffix with
                  | [] -> h,h
                  | q::_ ->
                      let p = List.hd tests in
                      let pair = apply (Lazy.force split) [p;q;h] in
                      let proj side = app side [] [holds p;holds q;pair] in
                      proj "And.left",proj "And.right" in
                let equality = match kind with
                  | Recursive -> apply (ih ihs x) [y;here]
                  | Field (level,b) ->
                      let inst = instance (app "LawfulBEq" [level] [t;b]) in
                      app "LawfulBEq.eq_of_beq" [level] [t;b;inst;x;y;here]
                  | Proof -> assert false in
                let build z = intro r (List.rev_append done_ (z::List.map (fun (_,(x,_)) -> x) more)) in
                let after = build y in
                let congr = app "congrArg" [l;u] [t;ty;x;y;lam [x] (build x);equality] in
                let proof = app "Eq.trans" [u] [ty;lhs;before;after;proof;congr] in
                prove (y::done_) after proof (List.tl tests) (List.tl suffix) later more in
          prove [] lhs (refl u ty lhs) tests (suffixes tests) h fields in
        lam (s.right @ [h]) body in
      let body = cases Zero (lam [y] (goal lhs y)) (List.map second rows) y in
      lam (r.left @ List.map snd ihs @ [y]) body in
    lam [x] (rec_on Zero (lam [x] (motive x)) (List.map branch rows) x) in
  match cls with
  | "BEq" ->
      let aux = {header with name=name ^ ".beq";ty=pi (args @ [x;y]) bool;
                  kind=Definition (1,lam (args @ [x;y]) (compare ()))} in
      let b = app "BEq.mk" [v] [ty;app aux.name us args] in
      [aux;{header with line=line+1;ty=pi args (comparison v ty);kind=Definition (1,lam args b)}]
  | _ ->
      let b = Lazy.force target in
      let proof = if cls="ReflBEq" then app "ReflBEq.mk" [v] [ty;b;reflexivity ()]
        else let parent = instance (app "ReflBEq" [v] [ty;b]) in
          app "LawfulBEq.mk" [v] [ty;b;parent;soundness ()] in
      [{header with ty=pi args (app cls [v] [ty;b]);kind=Theorem (lam args proof)}]
