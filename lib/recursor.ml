(* Lean src/kernel/inductive.cpp, slean-kernel/src/inductive.rs.
   Reconstruct eliminators using only type and constructor declarations.
   Auxiliary families for nested occurrences are kept in their restored
   form (e.g. List (Tree A)) throughout construction. *)
open Term
open Env
open Type_checker

type family = {
  owner : decl;
  rec_name : string;
  levels : Level.t list;
  arguments : Term.t list;
  indices : Term.t list;
  major : Term.t;
  universe : Level.t;
  ctors : string list;
}

type recursive_field = {
  field : Term.t;
  binders : Term.t list;
  target : int;
  indices : Term.t list;
}

type case = {
  family : int;
  ctor : string;
  fields : Term.t list;
  result_indices : Term.t list;
  recursive : recursive_field list;
}

(* Parameter annotations are erased when the kernel creates locals. *)
let rec domain ty =
  let h,args = spine ty in
  match h.node,args with
  | Const (("optParam"|"autoParam"),_),[t;_]
  | Const (("outParam"|"semiOutParam"),_),[t] -> domain t
  | _ -> ty

let binders c ~reduce ty =
  let rec loop acc ty =
    let t = if reduce then whnf c ty else ty in
    match t.node with
    | Pi (dom,b) ->
        tick c;
        let x = fresh c.a (domain dom) in
        loop (x::acc) (inst c.a b x)
    | _ -> List.rev acc,t
  in loop [] ty

let specialize_params c d us args =
  (* The block's own types are used as they stand. Those of a nested
     family are instantiated even at levels of the same names, which
     simplifies them. *)
  let ty = if d.line = c.decl.line then d.ty
    else specialize c.a d.params us d.ty in
  List.fold_left (fun ty x ->
    let dom,b = pi c ty in
    if not (defeq c dom (infer c false x)) then fail "inconsistent parameters of %s" d.name;
    inst c.a b x) ty args

let elim_param params =
  let rec choose i =
    let p = if i=0 then "u" else "u_" ^ string_of_int i in
    if List.mem p params then choose (i+1) else p
  in choose 0

let app c s us xs = apps c.a (mk c (Const (s,us))) xs

(* What the block's declaration says its types may do, checked as Lean
   4.38 checks it (inductive.cpp: check_inductive_types, init_K_target,
   init_projs_eta, check_large_elim). None before 4.38, whose kernel
   derived it. A nested family takes part with the flags of its own
   type, but never has eta. *)
type permissions = { impredicative : bool; k : bool; large : bool }

let permissions c ~members ~recursive families cases =
  match c.env.edition with
  | Edition.Lean_4_37 -> None
  | Lean_4_38 ->
      let declared (f:family) = match f.owner.kind with
        | Inductive {features=Declared d;_} -> d
        | _ -> fail "%s does not say what it may do" f.owner.name in
      let main = declared families.(0) in
      let universe = families.(0).universe in
      let refuse (f:family) what = fail "%s is wrongly marked: %s" f.owner.name what in
      let alone = Array.length families = 1 in
      if main.impredicative && not (Level.zero universe) then
        refuse families.(0) "impredicative, but not always a proposition";
      Array.iteri (fun i f ->
        let d = declared f and count = List.length f.ctors in
        if i < members && (d.impredicative <> main.impredicative || d.large_elim <> main.large_elim) then
          refuse f "unlike the rest of its block";
        if d.k && not (alone && Level.zero universe && Array.length cases = 1 && cases.(0).fields = []) then
          refuse f "K needs a single proposition whose one constructor has no fields";
        if d.projections && (count <> 1 || f.indices <> [] || main.impredicative) then
          refuse f "projections need one constructor, no indices and a predicative type";
        if i < members && d.eta && (not d.projections || recursive) then
          refuse f "eta needs projections and no recursion") families;
      if main.large_elim && (main.impredicative ||
         not (Level.positive universe || (alone && match families.(0).ctors with
           | [] -> true | [_] -> main.eta || main.k | _ -> false))) then
        refuse families.(0) "it may eliminate only into propositions";
      Some {impredicative=main.impredicative; k=main.k; large=main.large_elim}

let contains_family all =
  let visited = Hashtbl.create 32 in
  let rec occurs e = memo visited e.id (fun () ->
    match e.node with
    | Const (s,_) -> List.mem s all
    | App (f,a) | Pi (f,a) | Lam (f,a) -> occurs f || occurs a
    | Let (t,v,b,_) -> occurs t || occurs v || occurs b
    | Proj (_,_,x) -> occurs x
    | _ -> false)
  in
  occurs

(* Every occurrence of the block [all] in a term is applied to the
   block's own universes and parameters. *)
let uniform all occurs us ps =
  let nparams = List.length ps and seen = Hashtbl.create 32 in
  let rec visit e =
    if occurs e && not (Hashtbl.mem seen e.id) then begin
      Hashtbl.add seen e.id ();
      let h,args = spine e in
      match h.node with
      | Const (s,ls) when List.mem s all ->
          if ls <> us || not (List.equal (==) ps (List.take nparams args)) then
            fail "nonuniform parameters for %s" s;
          List.iter visit (List.drop nparams args)
      | _ ->
          List.iter visit args;
          (match h.node with
           | Pi (x,y) | Lam (x,y) -> visit x; visit y
           | Let (t,v,b,_) -> visit t; visit v; visit b
           | Proj (_,_,v) -> visit v
           | _ -> ())
    end in
  visit

let rec open_params c acc ty n =
  if n = 0 then List.rev acc,ty else
  let dom,b = pi c ty in
  let x = fresh c.a (domain dom) in
  open_params c (x::acc) (inst c.a b x) (n-1)

(* A container is checked at its own declaration, perhaps by another
   domain and later. If it is refused there, the families that a nested
   occurrence of it needs may have no end, so ask here what bounds them:
   that its constructors use it at its own parameters. *)
let check_container c (d:decl) = match d.kind with
  | Inductive k ->
      let occurs = contains_family k.all in
      let us = List.map (fun p -> Level.Param p) d.params in
      List.iter (fun name ->
        let ctor = lookup c name in
        if ctor.params <> d.params then fail "inconsistent parameters of %s" name;
        let ps,ty = open_params c [] ctor.ty k.params in
        uniform k.all occurs us ps ty) k.ctors
  | _ -> fail "expected inductive"

(* The original constructor parameter variables are shared across all
   families. A nested type may depend on these, never on a field. *)
let analyze ~positive c all =
  let main = lookup c (List.hd all) in
  let nparams = match main.kind with Inductive k -> k.params | _ -> fail "expected inductive" in
  let ps,_ = open_params c [] main.ty nparams in
  let us = List.map (fun p -> Level.Param p) main.params in
  let last_param = c.a.locals in
  let families = Dynarray.create () and containers = Hashtbl.create 4 in
  let occurs = contains_family all in
  let add name levels arguments rec_name =
    let owner = lookup c name in
    let ty = specialize_params c owner levels arguments in
    (* The types of a block's families come before all of them. For a
       nested family that excludes an index over the block itself, as
       for [Fam T : T -> Type]. *)
    if owner.line <> main.line then begin
      if occurs ty then fail "the type of a nested %s mentions %s" name main.name;
      if not (Hashtbl.mem containers name) then begin
        Hashtbl.add containers name (); check_container c owner
      end
    end;
    let indices,result = binders c ~reduce:true ty in
    let universe = sort c result in
    let ctors = match owner.kind with
      | Inductive k when List.length indices = k.indices && List.length arguments = k.params -> k.ctors
      | _ -> fail "bad inductive arity: %s" name
    in
    let major = fresh c.a (app c name levels (arguments @ indices)) in
    Dynarray.add_last families {owner;rec_name;levels;arguments;indices;major;universe;ctors}
  in
  List.iter (fun s -> add s us ps (s ^ ".rec")) all;
  let universe = (Dynarray.get families 0).universe in
  let members = List.length all in
  let recursive = ref false and reflexive = ref false in
  let uniform = uniform all occurs us ps in
  let find name levels arguments =
    let rec at i =
      if i = Dynarray.length families then None else
      let f = Dynarray.get families i in
      if f.owner.name = name && f.levels = levels && List.equal same f.arguments arguments
      then Some i else at (i+1)
    in at 0
  in
  (* Add a family for each nested occurrence of the block in a
     constructor's type as it is written, outermost first. Reduction may
     drop an occurrence later; its family stays, as Lean's does. *)
  let discover ty =
    let visited = Hashtbl.create 32 in
    let rec visit e =
      if occurs e && not (Hashtbl.mem visited e.id) then begin
        Hashtbl.add visited e.id ();
        if not (nested e) then match e.node with
          | App (x,y) | Pi (x,y) | Lam (x,y) -> visit x; visit y
          | Let (t,v,b,_) -> visit t; visit v; visit b
          | Proj (_,_,x) -> visit x
          | _ -> ()
      end
    and nested e = match spine e with
      | {node=Const (name,levels);_},(_::_ as args) when not (List.mem name all) ->
          let owner = lookup c name in
          (match owner.kind with
           | Inductive k when owner.line < main.line && k.params <= List.length args &&
                              List.exists occurs (List.take k.params args) ->
               let arguments = List.take k.params args in
               if List.exists (fun x -> x.top > last_param || x.loose <> 0) arguments
               then fail "nested parameters depend on local fields of %s" main.name;
               if find name levels arguments = None then
                 List.iter (fun nested ->
                   let i = Dynarray.length families - members + 1 in
                   add nested levels arguments (Printf.sprintf "%s.rec_%d" main.name i)) k.all;
               true
           | _ -> false)
      | _ -> false
    in visit ty
  in
  let resolve t (h,args) = match h.node with
    | Const (name,levels) ->
        (match (lookup c name).kind with
         | Inductive k when List.length args = k.params + k.indices ->
             let arguments = List.take k.params args and indices = List.drop k.params args in
             if List.exists occurs indices then fail "recursive occurrence in an index";
             (match find name levels arguments with
              | Some i -> i,indices
              | None -> fail "invalid recursive application of %s" name)
         | _ -> fail "invalid recursive occurrence in %s" (show t))
    | _ -> fail "invalid recursive occurrence %s" (show t)
  in
  let classify field =
    let ty = local_type field in
    uniform ty;
    if not (occurs ty) then None else begin
      recursive := true;
      (match ty.node with Pi _ -> reflexive := true | _ -> ());
      let binders,result = binders c ~reduce:true ty in
      if positive && List.exists (fun x -> occurs (local_type x)) binders then
        fail "negative occurrence in %s" (show ty);
      if not (occurs result) then None else
      (* A nested family is one that the type mentions as written. An
         unsafe field can hide recursion under a parameter or an alias
         such as IO.Ref, and gets no hypothesis then. *)
      match spine result with
      | {node=Local _;_},_ when not positive -> None
      | {node=Const (name,_);_},_ when not positive && not (List.mem name all)
          && not (contains_family [name] ty) -> None
      | application ->
          let target,indices = resolve result application in
          Some {field;binders;target;indices}
    end
  in
  let impredicative = match main.kind with
    | Inductive {features=Declared d;_} -> d.impredicative
    | _ -> Level.zero universe in
  let cases = Dynarray.create () in
  let rec process i =
    if i < Dynarray.length families then begin
      let f = Dynarray.get families i in
      if not (Edition.level_equal c.env.edition universe f.universe) then fail "mutual universe mismatch for %s" f.owner.name;
      List.iteri (fun index ctor ->
        tick c;
        let d = lookup c ctor in
        let ty = specialize_params c d f.levels f.arguments in
        discover ty;
        let fields,result = binders c ~reduce:false ty in
        (match d.kind with
         | Constructor k when k.index = index && k.parent = f.owner.name &&
                              k.fields = List.length fields -> ()
         | _ -> fail "wrong constructor metadata for %s" ctor);
        let recursive = List.filter_map (fun x ->
          let u = sort c (infer c false (local_type x)) in
          if not (impredicative || Edition.level_geq c.env.edition universe u) then
            fail "field universe %s exceeds %s in %s" (Level.show u) (Level.show universe) ctor;
          classify x) fields in
        uniform result;
        let target,result_indices = resolve result (spine result) in
        if target <> i then fail "bad result for %s" ctor;
        Dynarray.add_last cases {family=i;ctor;fields;result_indices;recursive}) f.ctors;
      process (i+1)
    end
  in
  process 0;
  let nested = Dynarray.length families - members in
  let families = Dynarray.to_array families and cases = Dynarray.to_array cases in
  main,ps,families,cases,permissions c ~members ~recursive:!recursive families cases,
    (!recursive,!reflexive,nested)

let generate ?auxiliary ?(cases_on=false) ?construct ?(positive=true) c all =
  let main,ps,fs,cases,permissions,flags = analyze ~positive c all in
  let universe = fs.(0).universe in
  let large = match permissions with
    | Some p -> p.large
    | None ->
    Level.positive universe ||
    (Array.length fs = 1 &&
     match cases with
     | [||] -> true
     | [|k|] ->
         List.for_all (fun x ->
           Level.zero (sort c (infer c false (local_type x))) ||
           List.exists ((==) x) k.result_indices) k.fields
     | _ -> false)
  in
  let k = match permissions with
    | Some p -> p.k
    | None -> Array.length fs = 1 && Level.zero universe &&
              Array.length cases = 1 && cases.(0).fields = [] in
  (* From 4.38 a recursor into propositions only never computes. *)
  let computes = large || permissions = None in
  let params,level = if large then
    let p = elim_param main.params in p::main.params,Level.Param p
    else main.params,Level.Zero in
  let rec_levels = List.map (fun p -> Level.Param p) params in
  let pi = close c.a ~lambda:false and lam = close c.a ~lambda:true in
  let motives = Array.map (fun (f:family) ->
    fresh c.a (pi (f.indices @ [f.major]) (mk c (Sort level)))) fs in
  let motive i indices arg = apps c.a motives.(i) (indices @ [arg]) in
  let minors = Array.map (fun case ->
    let f = fs.(case.family) in
    let intro = app c case.ctor f.levels (f.arguments @ case.fields) in
    let goal = motive case.family case.result_indices intro in
    let ihs = List.map (fun r ->
      let body = motive r.target r.indices (apps c.a r.field r.binders) in
      fresh c.a (pi r.binders body)) case.recursive in
    fresh c.a (pi (case.fields @ ihs) goal)) cases in
  let prefix = ps @ Array.to_list motives @ Array.to_list minors in
  let rules = Array.make (Array.length fs) [] in
  Array.iteri (fun i case ->
    let calls = List.map (fun r ->
      let target = fs.(r.target).rec_name in
      let arg = apps c.a r.field r.binders in
      lam r.binders (app c target rec_levels (prefix @ r.indices @ [arg]))) case.recursive in
    let rhs = lam (prefix @ case.fields) (apps c.a minors.(i) (case.fields @ calls)) in
    let rule = {ctor=case.ctor; fields=List.length case.fields; rhs} in
    rules.(case.family) <- rule::rules.(case.family)) cases;
  let hidden n =
    let count = List.length ps in
    Env.inferred_parameters count main.binders @ Env.hidden (n-count) in
  let recs = Array.mapi (fun i (f:family) ->
    let ty = pi (prefix @ f.indices @ [f.major]) (motive i f.indices f.major) in
    let kind = Recursor {params=List.length ps; indices=List.length f.indices;
      prefix=List.length prefix; k; all; motives=Array.length fs; minors=Array.length cases;
      rules=if computes then List.rev rules.(i) else []} in
    {name=f.rec_name;params;labels=[];domains=[];body_binders=[];synth_order=[];binders=hidden (List.length ps + Array.length fs);ty;kind;line=main.line}) fs in
  (* Reuse the open constructor telescopes before closing the native
     declaration group. These auxiliary definitions are checked as
     ordinary definitions and never trusted as kernel recursors. *)
  Option.iter (fun add ->
    List.iteri (fun i name ->
      let f = fs.(i) in
      let last = f.indices @ [f.major] in
      let result = motive i f.indices f.major in
      let common = ps @ Array.to_list motives in
      let args = common @ last @ Array.to_list minors in
      let define suffix implicit args value =
        add {name=name ^ suffix;params;labels=[];domains=[];body_binders=[];synth_order=[];binders=hidden implicit;
             ty=pi args result;kind=Definition (max_int,value);line=main.line} in
      let implicit = List.length common + List.length f.indices in
      (* Lean.Meta.Constructions.CasesOn. A proof may be opaque, so the
         recursor cannot necessarily reduce on it. For a nonrecursive,
         unindexed proposition with one constructor, large elimination
         guarantees that every field can be projected from the proof. *)
      let recursive,_,_ = flags in
      if cases_on && large && Level.zero universe && not recursive &&
         f.indices=[] && Array.length cases=1 then begin
        let fields = List.mapi (fun j _ -> mk c (Proj (name,j,f.major))) cases.(0).fields in
        define ".casesOn" implicit args (lam args (apps c.a minors.(0) fields));
        define ".recOn" implicit args (mk c (Const (name ^ ".casesOn",rec_levels)))
      end else begin
        define ".recOn" implicit args (lam args (app c f.rec_name rec_levels (prefix @ last)));
        (* Other families of a mutual block have constant unit motives.
           No additional elimination principle is assumed. *)
        if cases_on then begin
          let unit_ty = mk c (Const ("PUnit",[level])) in
          let dummy = mk c (Const ("PUnit.unit",[level])) in
          let motives' = Array.mapi (fun j (g:family) ->
            if i=j then motives.(i) else lam (g.indices @ [g.major]) unit_ty) fs in
          let selected = ref [] in
          let methods = Array.map (fun case ->
            let ihs = List.map (fun r ->
              let body = if r.target=i then motive i r.indices (apps c.a r.field r.binders)
                else unit_ty in
              fresh c.a (pi r.binders body)) case.recursive in
            let body = if case.family<>i then dummy else begin
              let intro = app c case.ctor f.levels (f.arguments @ case.fields) in
              let ty = pi case.fields (motive i case.result_indices intro) in
              let minor = fresh c.a ty in
              selected := minor :: !selected;
              apps c.a minor case.fields
            end in
            lam (case.fields @ ihs) body) cases in
          let actual = ps @ Array.to_list motives' @ Array.to_list methods @ last in
          let args = ps @ [motives.(i)] @ last @ List.rev !selected in
          define ".casesOn" (List.length ps + 1 + List.length f.indices)
            args (lam args (app c f.rec_name rec_levels actual));
          if large && not (Level.zero f.universe) then
            Option.iter (fun build ->
              let own = Array.to_list cases |> List.filter (fun k -> k.family=i) in
              build c add params f own) construct
        end
      end) all) auxiliary;
  flags,recs

let validate ~positive c all =
  let (recursive,reflexive,nested),recs = generate ~positive c all in
  List.iter (fun name ->
    let d = lookup c name in
    match d.kind with
    (* Lean finds no reflexive field under an annotation (mdata), which
       is gone by now, so its flag may be false where ours is true. No
       rule depends on it. *)
    | Inductive k when k.recursive = recursive &&
                        (match k.features with Reflexive r -> reflexive || not r | Declared _ -> true) &&
                        k.all = all && k.nested = nested &&
                        d.params = (lookup c (List.hd all)).params -> ()
    | _ -> fail "incorrect inductive metadata for %s" name) all;
  Array.iter (fun expected ->
    let d = if expected.name = c.decl.name then c.decl else lookup c expected.name in
    let mismatch what = fail "incorrect %s for %s" what d.name in
    if d.line <> c.decl.line || d.params <> expected.params then mismatch "recursor parameters";
    if not (same d.ty expected.ty) then mismatch "recursor type";
    match d.kind,expected.kind with
    | Recursor a,Recursor b ->
        if a.params <> b.params || a.indices <> b.indices || a.k <> b.k ||
           a.motives <> b.motives || a.minors <> b.minors ||
           a.prefix <> b.prefix || a.all <> b.all then mismatch "recursor metadata";
        if not (List.equal (fun (x:rule) (y:rule) ->
          x.ctor = y.ctor && x.fields = y.fields && same x.rhs y.rhs) a.rules b.rules)
        then mismatch "recursor computation rules"
    | _ -> mismatch "recursor kind") recs
