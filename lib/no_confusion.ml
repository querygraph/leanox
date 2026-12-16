(* Lean.Meta.Constructions.{CtorIdx,NoConfusion} and the corresponding
   slean-meta-match constructions. These are ordinary definitions built
   from the open recursor telescopes, never primitive reduction rules. *)
open Term
open Env
open Type_checker

type equation = { hetero : bool; level : Level.t }

let equation c x y =
  let ty = infer c false x in
  {hetero=not (defeq c ty (infer c false y));level=sort c (infer c false ty)}

let relation c e x y =
  let ty = infer c false x in
  if e.hetero then Recursor.app c "HEq" [e.level] [ty;x;infer c false y;y]
  else Recursor.app c "Eq" [e.level] [ty;x;y]

let refl c e x =
  Recursor.app c (if e.hetero then "HEq.refl" else "Eq.refl") [e.level] [infer c false x;x]

(* The right telescope may depend on earlier right arguments. Transport
   the whole remaining telescope along each equality, in order. After
   specializing the earlier arguments at the left endpoints, the next
   HEq always has homogeneous endpoints. Keep its original binder type. *)
let rec transport c v xs ys eqs target base =
  match xs,ys,eqs with
  | [],[],[] -> base
  | x::xs,y::ys,h::hs ->
      let ty = local_type x in
      let u = sort c (infer c false ty) in
      let h = match (fst (spine (local_type h))).node with
        | Const ("HEq",_) -> Recursor.app c "eq_of_heq" [u] [ty;x;y;h]
        | _ -> h in
      (* Revert only the transitive dependents of y. Independent
         parameters and their equalities stay in the outer context. *)
      let dependent = ref [y] in
      let tail = List.filter (fun z ->
        let move = List.exists (fun v -> Matcher.occurs v (local_type z)) !dependent in
        if move then dependent := z :: !dependent;
        move) (ys @ hs) in
      let body = close c.a ~lambda:false tail target in
      let motive = close c.a ~lambda:true [y] body in
      let vars,result = Inductive.bind c (List.length tail) (beta c.a motive [x]) in
      let moved = List.combine tail vars in
      let update z = Option.value ~default:z (List.assq_opt z moved) in
      let step = transport c v xs (List.map update ys) (List.map update hs) result base in
      let minor = close c.a ~lambda:true vars step in
      let w = List.fold_right (fun z l ->
        Level.imax (sort c (infer c false (local_type z))) l) tail v in
      Recursor.app c "Eq.ndrec" [w;u] ([ty;x;motive;minor;y;h] @ tail)
  | _ -> assert false

let prime = List.map (fun s -> s ^ "'")
let eq_label n i = if n=1 then "eq" else "eq_" ^ string_of_int (i+1)

(* Lean.Elab.MutualInductive.mkAuxConstructions queries the exporting
   environment for a public family. Retain just the decisions as cache
   inputs, since an import can change visibility without changing the
   environment used to elaborate the constructors. *)
type support = {
  cases_on : bool;
  ctor_idx : bool;
  ctor_elim : bool;
  confusion : bool;
  enum : bool;
  sparse : bool;
}

let support ~gen_ctor_idx ~mutual env =
  let has name = Names.mem name env.names in
  let all = List.for_all has in
  let ctor_idx = gen_ctor_idx && has "Nat" in
  { cases_on = has "PUnit" && (not mutual || has "PUnit.unit");
    ctor_idx;
    ctor_elim = ctor_idx && all ["Nat.ble";"cond";"Eq";"Eq.symm";"Eq.ndrec";
                     "PULift";"PULift.up";"PULift.down"];
    confusion = all ["PUnit";"Eq";"HEq";"Eq.ndrec";"eq_of_heq";"heq_of_eq";"id"];
    enum = ctor_idx && all ["noConfusionEnum";"noConfusionTypeEnum"];
    sparse = all ["dite";"Nat.decEq";"Not"] }

let generate support c add params (f:Recursor.family) (cases:Recursor.case list) =
  let a = c.a and owner = f.owner and us = f.levels in
  let name = owner.name and ps = f.arguments in
  let n = List.length ps and m = List.length f.indices in
  let last = f.indices @ [f.major] in
  let xs = ps @ last in
  let app = Recursor.app c and var = fresh a in
  let lam = close a ~lambda:true and pi = close a ~lambda:false in
  (* Constructor-facing helpers retain the declared parameter annotations.
     The two independent telescopes of noConfusion use erased domains. *)
  let rec annotated i source t =
    if i=0 then t else
    match source.node,t.node with
    | Pi (dom,rest),Pi (_,body) -> mk c (Pi (dom,annotated (i-1) rest body))
    | Pi (dom,rest),Lam (_,body) -> mk c (Lam (dom,annotated (i-1) rest body))
    | _ -> assert false in
  let define ?(declared=false) name params labels binders args result rank rhs =
    let retain t = if declared then annotated n owner.ty t else t in
    add {name;params;labels;binders;ty=retain (pi args result);
         line=owner.line;kind=Definition (rank,retain (lam args rhs));domains=[];body_binders=[];synth_order=[]} in
  let index = name ^ ".ctorIdx" and elim = name ^ ".casesOn" in
  let one = Level.Succ Level.Zero in
  if support.ctor_idx then begin
    let ty = const c "Nat" in
    let rhs = match cases with
      | [_] -> nat c Z.zero
      | _ ->
          let alts = List.mapi (fun i (k:Recursor.case) ->
            lam k.fields (nat c (Z.of_int i))) cases in
          app elim (one::us) (ps @ [lam last ty] @ last @ alts) in
    define ~declared:true index owner.params (owner.labels @ ["_"]) (hidden (n+m)) xs ty 1 rhs
  end;
  let has_elim = List.length cases>1 && support.ctor_elim in
  if has_elim then Ctor_elim.generate c add params f cases;
  if support.confusion then begin
    let v = Level.Param (List.hd params) in
    let levels = v::us and sort_v = mk c (Sort v) in
    let p = var sort_v in
    let nc = name ^ ".noConfusion" and typ = name ^ ".noConfusionType" in
    let target xs ys = app typ levels (p :: xs @ ys) in
    let abbrev ?declared id labels binders args result = define ?declared id params labels binders args result max_int in
    let enum = n=0 && m=0 && cases<>[] &&
      List.for_all (fun (k:Recursor.case) -> k.fields=[]) cases &&
      (match owner.kind with Inductive {all=[_];_} -> true | _ -> false) &&
      support.enum in
    if enum then begin
      let ty = local_type f.major in
      let x = f.major and y = var ty in
      let h = var (relation c (equation c x y) x y) in
      let args = [ty;app index us [];p;x;y] in
      let body,proof = match cases with
        | [_] -> let b = var p in pi [b] p,lam [b] b
        | _ -> app "noConfusionTypeEnum" [f.universe;v] args,
               app "noConfusionEnum" [f.universe;v] (args @ [h]) in
      abbrev typ ["P";"x";"y"] [] [p;x;y] sort_v body;
      abbrev nc ["P";"x";"y";"h"] (hidden 3) [p;x;y;h] (target [x] [y]) proof
    end else begin
      let ys0,_ = Recursor.binders c ~reduce:false owner.ty in
      let qs = List.take n ys0 in
      let ys = ys0 @ [var (app name us ys0)] in
      let right = List.drop n ys in
      let labels = owner.labels @ ["t"] in
      let header = "P" :: labels @ prime labels in
      let args = p :: xs @ ys in
      let right_fields ctor ps =
        let d = lookup c ctor in
        Recursor.binders c ~reduce:true (Recursor.specialize_params c d us ps) in
      (* Test heterogeneity before specializing any parameters. In
         particular a field of type α still gets HEq in the homogeneous
         constructor lemma. Proof fields never enter the continuation. *)
      let rows = List.map (fun (k:Recursor.case) ->
        let zs,_ = right_fields k.ctor qs in
        let fields = List.combine k.fields zs |> List.filter_map (fun (x,y) ->
          if is_prop c (local_type x) then None else Some (x,y,equation c x y)) in
        let domains = List.map (fun (x,y,e) -> var (relation c e x y)) fields in
        let cont = lam (qs @ zs) (pi domains p) in
        let refls = List.map (fun (x,_,e) -> refl c e x) fields in
        k,zs,cont,refls) cases in
      let split ps last = app elim (Level.Succ v::us) (ps @ [lam last sort_v] @ last) in
      let linear = has_elim && List.length rows>2 && support.sparse in
      let inner = lazy (split qs right) in
      let defaults = lazy (List.map (fun (_,zs,_,_) -> lam zs p) rows) in
      let idx = app index us ys in
      let alts = List.mapi (fun i ((k:Recursor.case),zs,cont,_) ->
        let same = lam zs (pi [var (beta a cont (qs @ zs))] p) in
        let body = if linear then begin
          let i = nat c (Z.of_int i) in
          let test = app "Eq" [one] [const c "Nat";idx;i] in
          let dec = app "Nat.decEq" [] [idx;i] in
          let h = var test and ne = var (app "Not" [] [test]) in
          let yes = app (k.ctor ^ ".elim") (Level.Succ v::us)
            (qs @ [lam right sort_v] @ right @ [h;same]) in
          app "dite" [Level.Succ v] [sort_v;test;dec;lam [h] yes;lam [ne] p]
        end else
          let branches = List.mapi (fun j other -> if i=j then same else other) (Lazy.force defaults) in
          apps a (Lazy.force inner) branches in
        lam k.fields body) rows in
      let bs = inferred_parameters n owner.binders @ hidden m in
      abbrev typ header (cons Explicit (bs @ cons Explicit bs)) args sort_v (apps a (split ps last) alts);
      let alts = List.map (fun ((k:Recursor.case),_,cont,refls) ->
        let branch = var (beta a cont (ps @ k.fields)) in
        lam (k.fields @ [branch]) (apps a branch refls)) rows in
      let base = app elim levels (ps @ [lam last (target xs xs)] @ last @ alts) in
      let eqs = List.map2 (equation c) xs ys in
      let hs = List.map2 (fun e (x,y) -> var (relation c e x y)) eqs (List.combine xs ys) in
      let result = target xs ys in
      let proof = transport c v xs ys hs result base in
      let count = List.length hs in
      abbrev nc (header @ List.init count (eq_label count)) (hidden (List.length args))
        (args @ hs) result proof;
      let param_refls = List.map2 (refl c) (List.take n eqs) ps in
      List.iter (fun ((k:Recursor.case),_,cont,_) ->
        if k.fields<>[] then begin
          let zs,ret = right_fields k.ctor ps in
          let indices = List.drop n (snd (spine (whnf c ret))) in
          let intro fields = app k.ctor us (ps @ fields) in
          let lhs = k.result_indices @ [intro k.fields] in
          let rhs = indices @ [intro zs] in
          let proofs = List.mapi (fun i (expected,(x,y)) ->
            let e = equation c x y in
            let binder,h = if i<m && defeq c x y then None,refl c e x
              else let h = var (relation c e x y) in Some (eq_label (m+1) i,h),h in
            let h = if expected.hetero && not e.hetero then
                app "heq_of_eq" [e.level] [infer c false x;x;y;h] else h in
            binder,h) (List.combine (List.drop n eqs) (List.combine lhs rhs)) in
          let names,vars = List.split (List.filter_map fst proofs) in
          let branch = var (beta a cont (ps @ zs)) in
          let body = app nc levels (p :: ps @ lhs @ ps @ rhs @ param_refls @ List.map snd proofs @ [branch]) in
          let args = ps @ [p] @ k.fields @ zs in
          let labels = (lookup c k.ctor).labels in
          let fields = List.drop n labels in
          let labels = List.take n labels @ ["P"] @ fields @ prime fields @ names @ ["k"] in
          abbrev ~declared:true (k.ctor ^ ".noConfusion") labels (hidden (List.length args))
            (args @ vars @ [branch]) p (app "id" [v] [p;body])
        end) rows
    end
  end

(* Metadata is attached only to declarations in the generating block.
   In particular an ordinary user definition named noConfusion gets
   neither the compiler treatment nor reducibility of a generated one. *)
type info = Regular of int * int * int | Per_ctor of int * int
type attributes = { protected : string list; inline : string list;
                    auxiliary : string list; sparse : string list;
                    reducible : string list; confusion : (string * info) list }

let ctor_arity ty =
  let rec arity t = match t.node with Pi (_,b) -> 1 + arity b | _ -> 0 in
  let rec last t = match t.node with
    | Pi (_,({node=Pi _;_} as b)) -> last b
    | Pi (ty,_) -> ty
    | _ -> assert false in
  arity ty - 1,arity (last ty)

let attributes ds =
  let table = List.fold_left (fun table d -> Names.add d.name d table) Names.empty ds in
  let generated name = match Names.find_opt name table with
    | Some {kind=Definition _;_} -> true | _ -> false in
  let auxiliary = ref [] and sparse = ref [] in
  let protected = ref [] and inline = ref [] and reducible = ref [] and confusion = ref [] in
  List.iter (fun d -> match d.kind with
    | Inductive k ->
        let idx = d.name ^ ".ctorIdx" and nc = d.name ^ ".noConfusion" in
        if generated idx then begin
          protected := idx :: !protected;
          if List.length k.ctors=1 then inline := idx :: !inline
        end;
        let elim = d.name ^ ".ctorElim" in
        if generated elim && generated (elim ^ "Type") then begin
          let ctors = List.map (fun ctor -> ctor ^ ".elim") k.ctors in
          sparse := ctors @ !sparse;
          auxiliary := elim :: ctors @ !auxiliary;
          protected := elim :: (elim ^ "Type") :: ctors @ !protected;
          reducible := (elim ^ "Type") :: !reducible
        end;
        if generated nc && generated (nc ^ "Type") then begin
          let typ = nc ^ "Type" in
          let size = k.params + k.indices + 1 in
          let rec uses_cases t = match t.node with
            | Lam (_,b) -> uses_cases b
            | _ -> match (fst (spine t)).node with
              | Const (s,_) -> s = d.name ^ ".casesOn"
              | _ -> false in
          (match (Names.find typ table).kind with
           | Definition (_,v) when uses_cases v -> protected := nc :: typ :: !protected
           | _ -> ());
          reducible := nc :: typ :: !reducible;
          confusion := (nc,Regular (1+3*size,size,2*size)) :: !confusion;
          List.iter (fun ctor ->
            let name = ctor ^ ".noConfusion" in
            match Names.find_opt name table with
            | Some d ->
                reducible := name :: !reducible;
                let arity,fields = ctor_arity d.ty in
                confusion := (name,Per_ctor (arity,fields)) :: !confusion
            | None -> ()) k.ctors
        end
    | _ -> ()) ds;
  {auxiliary= !auxiliary;sparse= !sparse;protected= !protected;inline= !inline;reducible= !reducible;confusion= !confusion}
