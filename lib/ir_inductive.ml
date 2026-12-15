(* An inductive declaration's constants as Lean builds them (Lean 4.36
   src/kernel/inductive.cpp, add_inductive_fn): the types, constructors
   and recursors, as Lean values with Lean's binder names (motive, t, the
   constructors' fields, field_ih), which the elaborator shows.

   This is presentation only. The decisions that need the kernel (the
   universe the recursor eliminates into, K-like reduction, recursive,
   reflexive and nested flags) come from LeanOx's kernel through
   [analyze], and LeanOx's kernel checks the whole block afterwards,
   recursors included, so nothing built here is trusted. Lean's kernel
   puts each type through whnf where this reads it syntactically; a block
   where that differs fails the check rather than being accepted. *)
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
let nat n = Int (Z.of_int n)

(* Building expressions over locals, as Lean's kernel does with a local
   context: a local is a free variable with a name, a type and a binder
   kind; binding over locals abstracts them, the last one innermost. *)
type local = { x : value; name : value; ty : value; bi : int }
type builder = { ctx : context; prefix : value; mutable next : int }

let builder (ctx:context) prefix =
  {ctx;prefix=ctx.call "Lean.Name.mkSimple" [Str prefix];next=0}

let local b ?(consume=false) name ty bi =
  b.next <- b.next + 1;
  let id = b.ctx.call "Lean.Name.mkNum" [b.prefix;nat b.next] in
  let ty = if consume then b.ctx.call "Lean.Expr.consumeTypeAnnotations" [ty] else ty in
  {x=b.ctx.call "Lean.mkFVar" [id];name;bi;ty}

let is_pi e = E.tag e = E.pi
let binding_body e = field_of e 2
(* A local for the binder of a Pi type. *)
let local_for b ?consume t = local b ?consume (field_of t 0) (field_of t 1) (E.byte t 8)
let instantiate1 b body l = E.instantiate b.ctx ~rev:false body [|l.x|]
let xs locals = List.map (fun l -> l.x) locals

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
  let rec go e args = if E.tag e = E.app then go (field_of e 0) (field_of e 1 :: args) else e,args in
  go e []

(* Does a constant satisfying [p] occur in [e]? *)
let exists_const p e =
  let seen = Hashtbl.create 16 in
  let rec occurs e =
    let k = address e in
    not (Hashtbl.mem seen k) && begin
      Hashtbl.add seen k ();
      match E.tag e with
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
let rec name_text n = match n with
  | Obj _ | Packed _ when tag_of n = 1 ->
      let p = name_text (field_of n 0) and s = match view (field_of n 1) with Str s -> s | _ -> "?" in
      if p = "" then s else p ^ "." ^ s
  | Obj _ | Packed _ when tag_of n = 2 ->
      let p = name_text (field_of n 0) and s = match field_of n 1 with Int z -> Z.to_string z | _ -> "?" in
      if p = "" then s else p ^ "." ^ s
  | _ -> ""

let build (ctx:context) decl (analyze : value list -> analysis) =
  let call = ctx.call in
  let b = builder ctx "_ind_fresh" in
  let unsafe = E.byte decl 0 = 1 in
  let lparams = field_of decl 0 in
  let nparams = match field_of decl 1 with
    | Int n when Z.fits_int n -> Z.to_int n
    | _ -> fail "invalid inductive datatype, number of parameters is too big" in
  let types = Array.of_list (list_of "inductive types" (field_of decl 2)) in
  let ind_name t = field_of t 0 and ind_type t = field_of t 1 in
  let ctors t = list_of "constructors" (field_of t 2) in
  let ctor_name c = field_of c 0 and ctor_type c = field_of c 1 in
  let levels = lean_list (List.map (fun n -> call "Lean.mkLevelParam" [n])
                            (list_of "level parameters" lparams)) in
  let const n ls = call "Lean.mkConst" [n;ls] in
  let app = app b and apps = apps b in
  let ind_consts = Array.map (fun t -> const (ind_name t) levels) types in
  let all = lean_list (Array.to_list (Array.map ind_name types)) in
  (* Lean's kernel drops optParam and autoParam from the locals it makes. *)
  let local name ty bi = local b ~consume:true name ty bi in
  let local_for = local_for b ~consume:true in
  let instantiate1 = instantiate1 b in
  let pis = bind b ~lambda:false and lams = bind b ~lambda:true in
  let syntactic what t = if is_pi t then t else fail "LeanOx kernel bridge: %s is not syntactically a Pi type" what in
  let is_fvar_of l e = E.tag e = E.fvar && E.name_eq (field_of e 0) (field_of l.x 0) in
  (* The parameters, from the first type. *)
  let params =
    let rec go t i acc =
      if i = nparams then List.rev acc else
      let t = syntactic "an inductive type" t in
      let p = local_for t in go (instantiate1 (field_of t 2) p) (i+1) (p::acc) in
    go (ind_type types.(0)) 0 [] in
  let param_xs = List.map (fun p -> p.x) params in
  (* Skip the parameters of a telescope, as the shared locals. *)
  let skip_params what t =
    List.fold_left (fun t p -> instantiate1 (field_of (syntactic what t) 2) p) t params in
  let telescope what t =
    let rec go t acc =
      if is_pi t then let l = local_for t in go (instantiate1 (field_of t 2) l) (l::acc)
      else List.rev acc,t in
    go (skip_params what t) [] in
  let nindices = Array.map (fun t -> List.length (fst (telescope "an inductive type" (ind_type t)))) types in
  let has_ind_occ = exists_const (fun n -> Array.exists (fun t -> E.name_eq n (ind_name t)) types) in
  let valid_ind_app t =
    let head,args = spine t in
    if E.tag head <> E.const then None else
    let rec find i =
      if i = Array.length types then None
      else if E.name_eq (field_of head 0) (ind_name types.(i))
           && List.length args = nparams + nindices.(i)
           && List.for_all2 is_fvar_of params (List.take nparams args)
           && not (List.exists has_ind_occ (List.drop nparams args))
      then Some (i,List.drop nparams args)
      else find (i+1) in
    find 0 in
  let rec_argument t =
    let rec go t xs = if is_pi t then let l = local_for t in go (instantiate1 (field_of t 2) l) (l::xs)
      else Option.map (fun r -> List.rev xs,r) (valid_ind_app t) in
    go t [] in
  (* Types and constructors, with the flags still to be decided. *)
  let inductive_infos a =
    Array.to_list (Array.mapi (fun i t ->
      obj 5 [|call "Lean.mkInductiveValEx" [ind_name t;lparams;ind_type t;nat nparams;nat nindices.(i);all;
        lean_list (List.map ctor_name (ctors t));nat a.nested;of_bool a.recursive;of_bool unsafe;of_bool a.reflexive]|]) types) in
  let ctor_infos = List.concat (Array.to_list (Array.map (fun t ->
    List.mapi (fun cidx c ->
      let fields = List.length (fst (telescope "a constructor type" (ctor_type c))) in
      obj 6 [|call "Lean.mkConstructorValEx" [ctor_name c;lparams;ctor_type c;ind_name t;nat cidx;
        nat nparams;nat fields;of_bool unsafe]|]) (ctors t)) types)) in
  let a = analyze (inductive_infos {elim=None;k=false;recursive=false;reflexive=false;nested=0} @ ctor_infos) in
  if a.nested > 0 then fail "LeanOx kernel bridge: nested inductive types are not supported yet";
  (* Level zero is the scalar 0. *)
  let elim_level,rec_lparams,rec_levels = match a.elim with
    | None -> unit,lparams,levels
    | Some u ->
        let n = call "Lean.Name.mkSimple" [Str u] in
        let l = call "Lean.mkLevelParam" [n] in
        l,obj 1 [|n;lparams|],obj 1 [|l;levels|] in
  (* Motives, majors and indices, one for each type. *)
  let infos = Array.mapi (fun i t ->
    let indices,_ = telescope "an inductive type" (ind_type t) in
    let major = local (call "Lean.Name.mkSimple" [Str "t"])
        (apps ind_consts.(i) (param_xs @ List.map (fun l -> l.x) indices)) 0 in
    let motive_ty = pis indices (pis [major] (call "Lean.mkSort" [elim_level])) in
    let name = call "Lean.Name.mkSimple" [Str "motive"] in
    let name = if Array.length types > 1 then call "Lean.Name.appendIndexAfter" [name;nat (i+1)] else name in
    local name motive_ty 0,indices,major) types in
  let motive i = let m,_,_ = infos.(i) in m.x in
  (* A constructor's fields, and its recursive ones with their binders. *)
  let fields_of c =
    let fields,result = telescope "a constructor type" (ctor_type c) in
    let recursive = List.filter_map (fun l -> Option.map (fun r -> l,r) (rec_argument l.ty)) fields in
    fields,result,recursive in
  let minors = List.concat (Array.to_list (Array.mapi (fun _ t ->
    List.map (fun c ->
      let fields,result,recursive = fields_of c in
      let target,indices = match valid_ind_app result with
        | Some r -> r | None -> fail "LeanOx kernel bridge: invalid constructor result" in
      let intro = apps (const (ctor_name c) levels) (param_xs @ List.map (fun l -> l.x) fields) in
      let goal = app (apps (motive target) indices) intro in
      let ihs = List.map (fun (u,(xs,(j,idx))) ->
        let ty = pis xs (app (apps (motive j) idx) (apps u.x (List.map (fun l -> l.x) xs))) in
        local (call "Lean.Name.appendAfter" [u.name;Str "_ih"]) ty 0) recursive in
      let name = call "Lean.Name.replacePrefix" [ctor_name c;ind_name t;unit] in
      local name (pis fields (pis ihs goal)) 0) (ctors t)) types)) in
  let motives = Array.to_list (Array.map (fun (m,_,_) -> m) infos) in
  let rec_name t = call "Lean.Name.mkStr" [ind_name t;Str "rec"] in
  let minor_array = Array.of_list minors in
  let next_minor = ref 0 in
  let recursors = Array.to_list (Array.mapi (fun i t ->
    let m,indices,major = infos.(i) in
    let ty = pis params (pis motives (pis minors (pis indices (pis [major]
        (app (apps m.x (List.map (fun l -> l.x) indices)) major.x))))) in
    let ty = call "Lean.Expr.inferImplicit" [ty;nat max_int;of_bool false] in
    let rules = List.map (fun c ->
      let fields,_,recursive = fields_of c in
      let calls = List.map (fun (u,(xs,(j,idx))) ->
        let x_args = List.map (fun l -> l.x) xs in
        lams xs (app (apps (const (rec_name types.(j)) rec_levels)
                        (param_xs @ List.map (fun l -> l.x) (motives @ minors) @ idx)) (apps u.x x_args))) recursive in
      let minor = minor_array.(!next_minor) in
      incr next_minor;
      let rhs = lams params (lams motives (lams minors (lams fields
          (apps minor.x (List.map (fun l -> l.x) fields @ calls))))) in
      obj 0 [|ctor_name c;nat (List.length fields);rhs|]) (ctors t) in
    obj 7 [|call "Lean.mkRecursorValEx" [rec_name t;rec_lparams;ty;all;nat nparams;nat nindices.(i);
      nat (Array.length types);nat (List.length minors);lean_list rules;of_bool a.k;of_bool unsafe]|]) types) in
  inductive_infos a @ ctor_infos @ recursors

let small v = match v with
  | Int n when Z.fits_int n -> Z.to_int n
  | v -> fail "expected a small number, found a %s" (kind v)

(* T.casesOn, from T.rec (Lean 4.36 src/library/constructions/cases_on.cpp):
   the recursor with the other motives constant PUnit, and minor premises
   without the inductive hypotheses. A definition, which the kernel
   checks when the elaborator adds it. *)
let cases_on (ctx:context) kenv n =
  let call = ctx.call in
  let b = builder ctx "_cnstr_fresh" in
  let find n = match call "Lean.Kernel.Environment.find?" [kenv;n] with
    | Int _ -> None | some -> Some (field_of some 0) in
  let ind = match find n with
    | Some ci when tag_of ci = 5 -> field_of ci 0
    | _ -> fail "error in 'casesOn' generation, '%s' is not an inductive datatype" (name_text n) in
  let rec_name = call "Lean.Name.mkStr" [n;Str "rec"] in
  let rv = match find rec_name with
    | Some ci when tag_of ci = 7 -> field_of ci 0
    | _ -> fail "unknown recursor of '%s'" (name_text n) in
  let cval v = field_of v 0 in
  let rec_lparams = field_of (cval rv) 1 and rec_type = field_of (cval rv) 2 in
  let nparams = small (field_of rv 2) and nindices = small (field_of rv 3)
  and nmotives = small (field_of rv 4) and nminors = small (field_of rv 5) in
  let all = list_of "inductive types" (field_of rv 1) in
  let rec telescope t acc =
    if is_pi t then let l = local_for b t in telescope (instantiate1 b (binding_body t) l) (l::acc)
    else Array.of_list (List.rev acc),t in
  let fvars,result_type = telescope rec_type [] in
  let levels = lean_list (List.map (fun p -> call "Lean.mkLevelParam" [p])
                            (list_of "level parameters" rec_lparams)) in
  let nlevels v = List.length (list_of "level parameters" v) in
  let elim_level = if nlevels rec_lparams = nlevels (field_of (cval ind) 1) then unit
    else field_of levels 0 in
  let punit = call "Lean.mkConst" [call "Lean.Name.mkSimple" [Str "PUnit"];lean_list [elim_level]] in
  let star = call "Lean.mkConst" [call "Lean.Name.mkStr" [call "Lean.Name.mkSimple" [Str "PUnit"];Str "unit"];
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
  let fvar_is l e = E.tag e = E.fvar && E.name_eq (field_of e 0) (field_of l.x 0) in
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
      | Some ci when tag_of ci = 5 -> List.length (list_of "constructors" (field_of (field_of ci 0) 4))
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
    | Some ci -> (match call "Lean.ConstantInfo.isUnsafe" [ci] with Int z -> not (Z.equal z Z.zero) | _ -> false)
    | None -> false) e in
  let safety = if unsafe ty || unsafe value then 0 else 1 in
  let cases_name = call "Lean.Name.mkStr" [n;Str "casesOn"] in
  obj 1 [|call "Lean.mkDefinitionValEx" [cases_name;rec_lparams;ty;value;of_int 1;of_int safety;lean_list [cases_name]]|]

let resolve name : (context -> value list -> value option) option =
  match name with
  | "Lean.mkCasesOnImp" -> Some (fun ctx -> function
      | [kenv;n] ->
          Some (match cases_on ctx kenv n with
            | decl -> obj 1 [|decl|]
            | exception Failure msg -> obj 0 [|obj 12 [|Str msg|]|])
      | _ -> None)
  | _ -> None
