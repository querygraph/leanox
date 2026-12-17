(* An inductive declaration's constants as Lean builds them (Lean 4.36
   src/kernel/inductive.cpp, add_inductive_fn): the types, constructors
   and recursors, as Lean values with Lean's binder names (motive, t, the
   constructors' fields, field_ih), which the elaborator shows.

   This is presentation only. The decisions that need the kernel (the
   universe the recursor eliminates into, K-like reduction, recursive,
   reflexive and nested flags) come from LeanOx's kernel through
   [analyze], and LeanOx's kernel checks the whole block afterwards,
   recursors included, so nothing built here is trusted. Like Lean's
   kernel, it reduces an inductive type to whnf before each binder
   ([whnf_type]) and reads constructor types syntactically. *)
open Ir_value
module E = Ir_expr

(* What LeanOx's kernel decides about a block. *)
type analysis = {
  elim : string option;   (* the recursors' extra universe, if large *)
  k : bool;
  recursive : bool;
  reflexive : bool;
  nested : int;
}

let rec lean_list = function [] -> unit | x :: rest -> obj 1 [|x;lean_list rest|]
let nat = of_int

(* Building expressions over locals, as Lean's kernel does with a local
   context: a local is a free variable with a name, a type and a binder
   kind; binding over locals abstracts them, the last one innermost. *)
type local = { x : value; name : value; ty : value; bi : int }
type builder = { ctx : context; prefix : value; mutable next : int }

let builder ?(first=1) (ctx:context) prefix =
  {ctx;prefix=ctx.call "Lean.Name.mkSimple" [of_string prefix];next=first}

let local b ?(consume=false) name ty bi =
  let id = b.ctx.call "Lean.Name.mkNum" [b.prefix;nat b.next] in
  b.next <- b.next + 1;
  let ty = if consume then b.ctx.call "Lean.Expr.consumeTypeAnnotations" [ty] else ty in
  {x=b.ctx.call "Lean.mkFVar" [id];name;bi;ty}

let is_pi e = tag e = E.pi
let binding_body e = field_of e 2
(* A local for the binder of a Pi type. *)
let local_for b ?consume t = local b ?consume (field_of t 0) (field_of t 1) (E.byte t 8)
let instantiate1 b body l = E.instantiate b.ctx ~rev:false body [|l.x|]
let xs locals = List.map (fun l -> l.x) locals

let telescope b ~consume ?(expose=Fun.id) t =
  let rec go t acc =
    let t = expose t in
    if not (is_pi t) then List.rev acc,t else
    let l = local_for b ~consume t in
    go (instantiate1 b (binding_body t) l) (l::acc) in
  go t []

(* Lean's kernel puts an inductive type through whnf before each binder
   (inductive.cpp: check_inductive_types and mk_rec_infos), so a type
   such as ObjectProperty C := C → Prop has its index behind a
   definition. Unfold definitions and contract beta, let and metadata
   at the head until a Pi or a sort appears. Constructor types are read
   syntactically, as Lean reads them. LeanOx's kernel checks the
   resulting block, so a reduction missing here can only reject. *)
let rec whnf_type (ctx:context) ~find t =
  let again = whnf_type ctx ~find in
  match tag t with
  | k when k = E.pi || k = E.sort -> t
  | k when k = E.mdata -> again (field_of t 1)
  | k when k = E.let_ -> again (E.instantiate ctx ~rev:false (field_of t 3) [|field_of t 2|])
  | _ ->
      let reduced = Ir_beta.head_beta ctx t in
      if reduced != t then again reduced else
      let head = Ir_beta.app_fn t in
      if tag head <> E.const then t else
      match find (field_of head 0) with
      | Some ci when tag ci = 1 ->
          (* A definition: instantiate its value at the head's levels. *)
          let v = field_of ci 0 in
          let value = ctx.call "Lean.Expr.instantiateLevelParams"
              [field_of v 1;field_of (field_of v 0) 1;field_of head 1] in
          let rec args e acc = if tag e = E.app then args (field_of e 0) (field_of e 1 :: acc) else acc in
          again (List.fold_left (fun f a -> ctx.call "Lean.mkAppEx" [f;a]) value (args t []))
      | _ -> t

let syntactic what t = if is_pi t then t
  else fail "LeanOx kernel bridge: %s is not syntactically a Pi type" what

let parameters b n t =
  let rec go t i acc =
    if i = n then List.rev acc else
    let t = syntactic "an inductive type" t in
    let p = local_for b ~consume:true t in
    go (instantiate1 b (binding_body t) p) (i+1) (p::acc) in
  go t 0 []

let with_params ctx what t args =
  List.fold_left (fun t a -> E.instantiate ctx ~rev:false (binding_body (syntactic what t)) [|a|]) t args

let bind b ~lambda locals body =
  let xs = Array.of_list (xs locals) in
  let n = Array.length xs in
  let body = E.abstract b.ctx body n xs in
  let mk = if lambda then "Lean.mkLambdaEx" else "Lean.mkForallEx" in
  fst (List.fold_right (fun l (body,i) ->
    b.ctx.call mk [l.name;E.abstract b.ctx l.ty i xs;body;of_int l.bi],i-1) locals (body,n-1))

let app b f a = b.ctx.call "Lean.mkAppEx" [f;a]
let apps b f = List.fold_left (app b) f
let spine e =
  let rec go e args = if tag e = E.app then go (field_of e 0) (field_of e 1 :: args) else e,args in
  go e []

(* Does a constant satisfying [p] occur in [e]? *)
let exists_const p e =
  let seen = Hashtbl.create 16 in
  let rec occurs e =
    let k = address e in
    not (Hashtbl.mem seen k) && begin
      Hashtbl.add seen k ();
      match tag e with
      | 4 -> p (field_of e 0)
      | 5 -> occurs (field_of e 0) || occurs (field_of e 1)
      | 6 | 7 -> occurs (field_of e 1) || occurs (field_of e 2)
      | 8 -> occurs (field_of e 1) || occurs (field_of e 2) || occurs (field_of e 3)
      | 10 -> occurs (field_of e 1)
      | 11 -> occurs (field_of e 2)
      | _ -> false
    end in
  occurs e

(* A name as text, for messages. *)
let rec name_text n =
  if not (is_ctor n && (tag n = 1 || tag n = 2)) then "" else
  let p = name_text (field_of n 0) and c = field_of n 1 in
  let s = if tag n = 1 && is_string c then to_string c
    else if tag n = 2 && is_num c then Z.to_string (to_z c) else "?" in
  if p = "" then s else p ^ "." ^ s

let small v =
  if is_num v && Z.fits_int (to_z v) then to_int v
  else fail "expected a small number, found a %s" (kind v)

(* A family the recursors eliminate: a declared type, or an inductive
   type nested in a constructor (the List Tree of Tree.node : List Tree
   -> Tree), with its parameters and its constructors' types
   instantiated. Lean's kernel makes each nested occurrence an
   auxiliary type of a mutual block and renames it back afterwards;
   building on the occurrence itself gives the same constants, and is
   how LeanOx's kernel builds them (Recursor.analyze). *)
type family = {
  fname : value;
  levels : value;
  args : value list;
  nindices : int;
  after_params : value;
  ctors : (value * value) list;
  rec_name : value;
}

(* A constructor of a family: its fields, its result's indices, and its
   recursive fields with their binders and target family. *)
type case = {
  ctor : value;
  fields : local list;
  indices : value list;
  recursive : (local * (local list * (int * value list))) list;
}

(* Lean normally installs all types, then constructors, then recursors.
   When restoring nested occurrences it installs one family at a time,
   then the auxiliary recursors. The private module enumerates a hash
   trie, so changing insertion order can change declaration order. *)
let restored_families types constructors recursors =
  let rec loop i types recursors =
    match types, recursors with
    | [], auxiliary -> auxiliary
    | t :: ts, r :: rs -> t :: (constructors.(i) @ (r :: loop (i+1) ts rs))
    | _ :: _, [] -> fail "missing recursor for nested family" in
  loop 0 types recursors

let build (ctx:context) ~find decl (analyze : value list -> analysis) =
  let call = ctx.call in
  let b = builder ctx "_ind_fresh" in
  let unsafe = E.byte decl 0 = 1 in
  let lparams = field_of decl 0 in
  let nparams = match E.small_index (field_of decl 1) with
    | Some n -> n
    | None -> fail "invalid inductive datatype, number of parameters is too big" in
  let types = Array.of_list (list_of "inductive types" (field_of decl 2)) in
  let ind_name t = field_of t 0 and ind_type t = field_of t 1 in
  let ctors t = list_of "constructors" (field_of t 2) in
  let ctor_name c = field_of c 0 and ctor_type c = field_of c 1 in
  let levels = lean_list (List.map (fun n -> call "Lean.mkLevelParam" [n])
                            (list_of "level parameters" lparams)) in
  let const n ls = call "Lean.mkConst" [n;ls] in
  let app = app b and apps = apps b in
  let all = lean_list (Array.to_list (Array.map ind_name types)) in
  (* Lean's kernel drops optParam and autoParam from the locals it makes. *)
  let local name ty bi = local b ~consume:true name ty bi in
  (* Substitution for a function-valued parameter can leave a field
     such as (fun _ => Tree) key. Expose the recursive result for the
     induction hypothesis, retaining the field's original type. *)
  let recursive_telescope = telescope b ~consume:true ~expose:(Ir_beta.head_beta ctx) in
  let index_telescope = telescope b ~consume:true ~expose:(whnf_type ctx ~find) in
  let telescope t = telescope b ~consume:true t in
  let with_params = with_params ctx in
  let pis = bind b ~lambda:false and lams = bind b ~lambda:true in
  (* The parameters, from the first type. *)
  let params = parameters b nparams (ind_type types.(0)) in
  let param_xs = xs params in
  let has_ind_occ = exists_const (fun n -> Array.exists (fun t -> E.name_eq n (ind_name t)) types) in
  let families = Dynarray.create () in
  let add_family fname levels args ty ctors rec_name =
    let after_params = with_params "an inductive type" ty args in
    Dynarray.add_last families {fname;levels;args;after_params;rec_name;
      nindices=List.length (fst (index_telescope after_params));
      ctors=List.map (fun (n,t) -> n,with_params "a constructor type" t args) ctors} in
  Array.iter (fun t ->
    add_family (ind_name t) levels param_xs (ind_type t)
      (List.map (fun c -> ctor_name c,ctor_type c) (ctors t))
      (call "Lean.Name.mkStr" [ind_name t;of_string "rec"])) types;
  (* The family an application belongs to, with its indices. *)
  let family_of t =
    let head,args = spine t in
    if tag head <> E.const then None else
    let rec search i =
      if i = Dynarray.length families then None else
      let f = Dynarray.get families i in
      let n = List.length f.args in
      if E.name_eq (field_of head 0) f.fname && E.levels_eq (field_of head 1) f.levels
         && List.length args = n + f.nindices
         && List.for_all2 (E.equal ctx ~binders:false) f.args (List.take n args)
         && not (List.exists has_ind_occ (List.drop n args))
      then Some (i,List.drop n args) else search (i+1) in
    search 0 in
  let main = ind_name types.(0) in
  let main_rec = call "Lean.Name.mkStr" [main;of_string "rec"] in
  let info_of n = match find n with
    | Some ci when tag ci = 5 -> field_of ci 0
    | _ -> fail "LeanOx kernel bridge: unknown inductive type %s" (name_text n) in
  (* A nested occurrence J As: J's whole block becomes families. *)
  let nest t =
    let head,args = spine t in
    if tag head <> E.const || has_ind_occ head then false else
    match find (field_of head 0) with
    | Some ci when tag ci = 5 ->
        let v = field_of ci 0 in
        let np = small (field_of v 1) and ni = small (field_of v 2) in
        if List.length args <> np + ni || not (List.exists has_ind_occ (List.take np args)) then false
        else begin
          let occurrence_levels = field_of head 1 in
          List.iter (fun j ->
            let v = info_of j in
            let cval = field_of v 0 in
            let names = field_of cval 1 in
            let inst e = call "Lean.Expr.instantiateLevelParams" [e;names;occurrence_levels] in
            let ctors = List.map (fun c ->
              let cv = field_of (field_of (Option.get (find c)) 0) 0 in
              c,inst (field_of cv 2)) (list_of "constructors" (field_of v 4)) in
            let k = Dynarray.length families - Array.length types + 1 in
            add_family j occurrence_levels (List.take np args) (inst (field_of cval 2)) ctors
              (call "Lean.Name.appendIndexAfter" [main_rec;nat k])) (list_of "inductive types" (field_of v 3));
          true
        end
    | _ -> false in
  let recursive_field l =
    let xs,result = recursive_telescope l.ty in
    match family_of result with
    | Some r -> Some (xs,r)
    | None -> if nest result then Option.map (fun r -> xs,r) (family_of result) else None in
  (* Each family's constructors, in order; a nested occurrence found
     on the way adds families after the current ones. *)
  let cases = Dynarray.create () in
  let rec process i =
    if i < Dynarray.length families then begin
      let f = Dynarray.get families i in
      Dynarray.add_last cases (List.map (fun (ctor,ty) ->
        let fields,result = telescope ty in
        let recursive = List.filter_map (fun l -> Option.map (fun r -> l,r) (recursive_field l)) fields in
        let indices = match family_of result with
          | Some (j,indices) when j = i -> indices
          | _ -> fail "invalid return type for '%s'" (name_text ctor) in
        {ctor;fields;indices;recursive}) f.ctors);
      process (i+1)
    end in
  process 0;
  let families = Dynarray.to_array families and cases = Dynarray.to_array cases in
  let ntypes = Array.length types in
  (* Types and constructors, with the flags still to be decided. *)
  let inductive_infos a =
    Array.to_list (Array.mapi (fun i t ->
      obj 5 [|call "Lean.mkInductiveValEx" [ind_name t;lparams;ind_type t;nat nparams;nat families.(i).nindices;all;
        lean_list (List.map (fun c -> c.ctor) cases.(i));nat a.nested;of_bool a.recursive;of_bool unsafe;of_bool a.reflexive]|]) types) in
  let constructors = Array.mapi (fun i t ->
    List.mapi (fun cidx (c,case) ->
      obj 6 [|call "Lean.mkConstructorValEx" [case.ctor;lparams;ctor_type c;ind_name t;nat cidx;
        nat nparams;nat (List.length case.fields);of_bool unsafe]|])
      (List.combine (ctors t) cases.(i))) types in
  let ctor_infos = List.concat (Array.to_list constructors) in
  let a = analyze (inductive_infos {elim=None;k=false;recursive=false;reflexive=false;nested=0} @ ctor_infos) in
  if a.nested <> Array.length families - ntypes then
    fail "LeanOx kernel bridge: found %d nested occurrences where the kernel finds %d"
      (Array.length families - ntypes) a.nested;
  (* Level zero is the scalar 0. *)
  let elim_level,rec_lparams,rec_levels = match a.elim with
    | None -> unit,lparams,levels
    | Some u ->
        let n = call "Lean.Name.mkSimple" [of_string u] in
        let l = call "Lean.mkLevelParam" [n] in
        l,obj 1 [|n;lparams|],obj 1 [|l;levels|] in
  (* Motives, majors and indices, one for each family. *)
  let infos = Array.mapi (fun i f ->
    let indices,_ = index_telescope f.after_params in
    let major = local (call "Lean.Name.mkSimple" [of_string "t"])
        (apps (const f.fname f.levels) (f.args @ xs indices)) 0 in
    let motive_ty = pis indices (pis [major] (call "Lean.mkSort" [elim_level])) in
    let name = call "Lean.Name.mkSimple" [of_string "motive"] in
    let name = if Array.length families > 1 then call "Lean.Name.appendIndexAfter" [name;nat (i+1)] else name in
    local name motive_ty 0,indices,major) families in
  let motive i = let m,_,_ = infos.(i) in m.x in
  let motives = Array.to_list (Array.map (fun (m,_,_) -> m) infos) in
  let minors = Array.mapi (fun i f -> List.map (fun c ->
    let intro = apps (const c.ctor f.levels) (f.args @ xs c.fields) in
    let goal = app (apps (motive i) c.indices) intro in
    let ihs = List.map (fun (u,(binders,(j,idx))) ->
      let ty = pis binders (app (apps (motive j) idx) (apps u.x (xs binders))) in
      local (call "Lean.Name.appendAfter" [u.name;of_string "_ih"]) ty 0) c.recursive in
    let name = call "Lean.Name.replacePrefix" [c.ctor;f.fname;unit] in
    local name (pis c.fields (pis ihs goal)) 0) cases.(i)) families in
  let all_minors = List.concat (Array.to_list minors) in
  let recursors = Array.to_list (Array.mapi (fun i f ->
    let m,indices,major = infos.(i) in
    let ty = pis params (pis motives (pis all_minors (pis indices (pis [major]
        (app (apps m.x (xs indices)) major.x))))) in
    let ty = call "Lean.Expr.inferImplicit" [ty;nat max_int;of_bool false] in
    let rules = List.map2 (fun c minor ->
      let calls = List.map (fun (u,(binders,(j,idx))) ->
        lams binders (app (apps (const families.(j).rec_name rec_levels)
                             (param_xs @ xs (motives @ all_minors) @ idx)) (apps u.x (xs binders)))) c.recursive in
      let rhs = lams params (lams motives (lams all_minors (lams c.fields
          (apps minor.x (xs c.fields @ calls))))) in
      obj 0 [|c.ctor;nat (List.length c.fields);rhs|]) cases.(i) minors.(i) in
    obj 7 [|call "Lean.mkRecursorValEx" [f.rec_name;rec_lparams;ty;all;nat nparams;nat f.nindices;
      nat (Array.length families);nat (List.length all_minors);lean_list rules;of_bool a.k;of_bool unsafe]|]) families) in
  let types = inductive_infos a in
  if a.nested = 0 then types @ ctor_infos @ recursors
  else restored_families types constructors recursors


(* T.casesOn, from T.rec (Lean 4.36 src/library/constructions/cases_on.cpp):
   the recursor with the other motives constant PUnit, and minor premises
   without the inductive hypotheses. A definition, which the kernel
   checks when the elaborator adds it. *)
let cases_on (ctx:context) kenv n =
  let call = ctx.call in
  let b = builder ctx "_cnstr_fresh" in
  let find n = to_option (call "Lean.Kernel.Environment.find?" [kenv;n]) in
  let ind = match find n with
    | Some ci when tag ci = 5 -> field_of ci 0
    | _ -> fail "error in 'casesOn' generation, '%s' is not an inductive datatype" (name_text n) in
  let rec_name = call "Lean.Name.mkStr" [n;of_string "rec"] in
  let rv = match find rec_name with
    | Some ci when tag ci = 7 -> field_of ci 0
    | _ -> fail "unknown recursor of '%s'" (name_text n) in
  let cval v = field_of v 0 in
  let rec_lparams = field_of (cval rv) 1 and rec_type = field_of (cval rv) 2 in
  let nparams = small (field_of rv 2) and nindices = small (field_of rv 3)
  and nmotives = small (field_of rv 4) and nminors = small (field_of rv 5) in
  let all = list_of "inductive types" (field_of rv 1) in
  let binders,result_type = telescope b ~consume:false rec_type in
  let fvars = Array.of_list binders in
  let levels = lean_list (List.map (fun p -> call "Lean.mkLevelParam" [p])
                            (list_of "level parameters" rec_lparams)) in
  let nlevels v = List.length (list_of "level parameters" v) in
  let elim_level = if nlevels rec_lparams = nlevels (field_of (cval ind) 1) then unit
    else field_of levels 0 in
  let punit = call "Lean.mkConst" [call "Lean.Name.mkSimple" [of_string "PUnit"];lean_list [elim_level]] in
  let star = call "Lean.mkConst" [call "Lean.Name.mkStr" [call "Lean.Name.mkSimple" [of_string "PUnit"];of_string "unit"];
                                  lean_list [elim_level]] in
  let rec to_unit ~lambda c =
    if is_pi c then
      call (if lambda then "Lean.mkLambdaEx" else "Lean.mkForallEx")
        [field_of c 0;field_of c 1;to_unit ~lambda (binding_body c);of_int 0]
    else punit in
  let params = Array.to_list (Array.sub fvars 0 nparams) in
  let motives = Array.to_list (Array.sub fvars nparams nmotives) in
  let main = List.nth_opt motives (let rec idx i = function
    | [] -> -1 | j :: rest -> if E.name_eq j n then i else idx (i+1) rest in idx 0 all) in
  let main_motive = match main with Some m -> m | None -> fail "no motive for '%s'" (name_text n) in
  let is_main_motive l = l == main_motive in
  let motive_args = List.map (fun m -> if is_main_motive m then m.x else to_unit ~lambda:true m.ty) motives in
  let tail = Array.to_list (Array.sub fvars (nparams+nmotives+nminors) (nindices+1)) in
  let fvar_is l e = tag e = E.fvar && E.name_eq (field_of e 0) (field_of l.x 0) in
  let new_minors = ref [] and minor_args = ref [] in
  let process minor is_main =
    let rec go t params non_rec =
      if not (is_pi t) then List.rev params,List.rev non_rec,t else
      let dom = field_of t 1 in
      let l = local_for b t in
      let rec result it = if is_pi it then result (binding_body it) else it in
      let head,_ = spine (result dom) in
      let params,non_rec =
        if List.exists (fun m -> fvar_is m head) motives then
          if fvar_is main_motive head then l :: params,non_rec
          else local b (field_of t 0) (to_unit ~lambda:false dom) (E.byte t 8) :: params,non_rec
        else l :: params,(if is_main then l :: non_rec else non_rec) in
      go (instantiate1 b (binding_body t) l) params non_rec in
    let params,non_rec,result = go minor.ty [] [] in
    if is_main then begin
      let c = local b minor.name (bind b ~lambda:false non_rec result) minor.bi in
      new_minors := c :: !new_minors;
      minor_args := bind b ~lambda:true params (apps b c.x (xs non_rec)) :: !minor_args
    end else minor_args := bind b ~lambda:true params star :: !minor_args in
  let minor_index = ref 0 in
  List.iter (fun j ->
    let count = match find j with
      | Some ci when tag ci = 5 -> List.length (list_of "constructors" (field_of (field_of ci 0) 4))
      | _ -> fail "unknown inductive type '%s'" (name_text j) in
    for _ = 1 to count do
      process fvars.(nparams+nmotives+ !minor_index) (E.name_eq j n);
      incr minor_index
    done) all;
  while !minor_index < nminors do
    process fvars.(nparams+nmotives+ !minor_index) false;
    incr minor_index
  done;
  let cases_params = params @ [main_motive] @ tail @ List.rev !new_minors in
  let rec_app = apps b (call "Lean.mkConst" [rec_name;levels])
      (xs params @ motive_args @ List.rev !minor_args @ xs tail) in
  let ty = bind b ~lambda:false cases_params result_type in
  let value = bind b ~lambda:true cases_params rec_app in
  let unsafe e = exists_const (fun c -> match find c with
    | Some ci -> let u = call "Lean.ConstantInfo.isUnsafe" [ci] in is_num u && to_bool u
    | None -> false) e in
  let safety = if unsafe ty || unsafe value then 0 else 1 in
  let cases_name = call "Lean.Name.mkStr" [n;of_string "casesOn"] in
  obj 1 [|call "Lean.mkDefinitionValEx" [cases_name;rec_lparams;ty;value;of_int 1;of_int safety;lean_list [cases_name]]|]

let resolve name : (context -> value list -> value option) option =
  match name with
  | "Lean.mkCasesOnImp" -> Some (fun ctx -> function
      | [kenv;n] ->
          Some (match cases_on ctx kenv n with
            | decl -> obj 1 [|decl|]
            | exception Failure msg -> obj 0 [|obj 12 [|of_string msg|]|])
      | _ -> None)
  | _ -> None
