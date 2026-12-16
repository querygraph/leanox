(* Lean.Meta.Structure.instantiateStructDefaultValueFn? and
   Lean.Elab.StructInst. Dependencies of a default can point to later
   fields. Resolve each once, with explicit fields and updates first. *)
open Env
open Term
open Type_checker

let default_name owner field = owner ^ "." ^ field ^ "._default"

let default env ~inherited owner name =
  match Env.find env (default_name owner name) with
  | None when inherited -> Env.find env (owner ^ "." ^ name ^ "._inherited_default")
  | result -> result

let fill ?flat ?proof ?finish c owner us params names ~given ~missing =
  let ctor = match flat with Some d -> d | None -> lookup c (owner ^ ".mk") in
  let ty = Recursor.specialize_params c ctor us params in
  let fields,_ = Inductive.bind c (List.length names) ty in
  let by_name = Hashtbl.create 16 and by_id = Ids.create 16 in
  List.iteri (fun i (name,x) ->
    Hashtbl.add by_name name (i,x);
    Ids.add by_id x.id name) (List.combine names fields);
  let values = Hashtbl.create 16 in
  let rec get name =
    match Hashtbl.find_opt values name with
    | Some (Some value) -> value
    | Some None -> fail "cyclic default for %s.%s" owner name
    | None ->
        Hashtbl.add values name None;
        let i,x = match Hashtbl.find_opt by_name name with
          | Some field -> field
          | None -> fail "unknown default dependency %s.%s" owner name in
        let dom = rewrite c.a (local_type x) ~skip:(fun _ t -> t.top=0)
            ~leaf:(fun _ t -> match Ids.find_opt by_id t.id with
              | Some n -> get n | None -> t) in
        let value = match given i name dom with
          | Some v -> v
          | None ->
              match default c.env ~inherited:(Option.is_some flat) owner name with
              | Some ({kind=Definition (_,v);_} as d) when d.line<c.decl.line ->
                  (* Only the outer lambdas supply dependencies. Type
                     labels also include binders of a function-valued
                     result, which lies behind the id wrapper. *)
                  let apply fn arg = match fn.node with
                    | Lam (ty,b) -> expect c arg ty; inst c.a b arg
                    | _ -> fail "invalid field default %s" d.name in
                  let rec dependencies labels fn = match fn.node,labels with
                    | Lam _,label::rest -> dependencies rest (apply fn (get label))
                    | Lam _,[] -> fail "missing dependency name for %s" d.name
                    | _ -> fn in
                  let fn = List.fold_left apply (apply_levels c d us v) params in
                  let result = dependencies (List.drop (List.length params) d.labels) fn in
                  let ty,v = match spine result with
                    | {node=Const ("id",_);_},[ty;v] -> ty,v
                    | _ -> dom,result in
                  (match proof with Some f -> f name ty v | None -> v)
              | _ -> missing name dom in
        expect c value dom;
        Hashtbl.replace values name (Some value);
        value in
  (* Lean elaborates tactic fields before filling deferred defaults.
     A dependency can still force a later field through get. *)
  if flat<>None then List.iter2 (fun name x ->
    if Constraints.head_name (local_type x)=Some "autoParam" then ignore (get name)) names fields;
  let values = List.map get names in
  let values = match finish with
    | None -> values
    | Some f -> List.map2 f names values in
  let args = params @ values in
  match flat,ctor.kind with
  | Some _,Definition (_,v) -> beta c.a (apply_levels c ctor us v) args
  | _ -> Recursor.app c ctor.name us args

(* During field inference, later fields with explicit types can already
   supply values. Their locals cannot escape into the inferred type. *)
let infer_field c ~synth ctx value body =
  let outer = c.a.locals in
  let rec forward ctx = function
    | Parser.Forall (_,_,Inferred _,next) -> forward ctx next
    | Parser.Forall (_,name,syntax,next) ->
        let ctx = match synth ctx syntax with
          | exception Failure _ when c.fuel>0 -> ctx
          | ty -> (name,fresh c.a ty)::ctx in
        forward ctx next
    | _ -> ctx in
  let ty = infer c true (synth (forward ctx body) value) in
  if ty.top>outer then fail "inferred field type depends on a later field";
  ty

(* Lean.Elab.Structure.elabStructFieldDefaults removes the field itself
   and its forward dependencies. Later fields with unresolved types are
   unavailable until their own defaults have been elaborated. *)
let default_context inferred locals field =
  let self = List.assoc field locals in
  let hidden = ref [] in
  List.filter (fun (name,x) ->
    if x==self || (x.top>self.top && (List.mem name inferred ||
        List.exists (fun h -> Matcher.occurs h (local_type x)) !hidden)) then
      (hidden := x :: !hidden; false)
    else true) locals

(* Preserve parameter and dependency names in the lambda telescope.
   The id wrapper separates it from a function-valued field's lambda. *)
let helpers ~fuel ~line ~elab a env (t:Parser.inductive) (ctor:decl) =
  if t.defaults=[] then [] else
  let c = {(checker ~fuel env {ctor with line}) with a} in
  let ps,ty = Inductive.bind c t.arity ctor.ty in
  let fields,_ = Inductive.bind c (List.length t.projections) ty in
  let pnames = List.take t.arity (Parser.labels t.signature) in
  let locals = List.combine t.projections fields in
  let rec inferred = function
    | Parser.Forall (_,name,Inferred _,next) -> name :: inferred next
    | Parser.Forall (_,_,_,next) -> inferred next
    | _ -> [] in
  let inferred = inferred (snd (List.hd t.constructors)) in
  let params = List.combine pnames ps in
  let candidates = List.map (fun (n,x) -> n,Explicit,x) locals in
  List.mapi (fun i (field,syntax) ->
    let name = default_name t.type_name field in
    let dom = local_type (List.assoc field locals) in
    let ctx = default_context inferred locals field @ params in
    let value = elab c ctx dom syntax in
    expect c value dom;
    let u = sort c (infer c true dom) in
    let deps = Section.select ~theorem:false ~included:[] ~omitted:[] candidates [dom;value] in
    let args = ps @ List.map (fun (_,_,x) -> x) deps in
    let labels = pnames @ List.map (fun (n,_,_) -> n) deps in
    let ty = close a ~lambda:false args dom in
    let body = close a ~lambda:true args (Recursor.app c "id" [u] [dom;value]) in
    (* Field defaults have their own dependency telescope. Constructor
       instance fields outside it must not annotate the helper. *)
    let binders = List.take t.arity ctor.binders in
    {ctor with name;labels;binders;ty;line=line+i;kind=Definition (1,body)}) t.defaults
