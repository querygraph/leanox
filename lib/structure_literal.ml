(* Imported structures store a parent either as a constructor field or
   as a projection reconstructed from shared fields. Only stored parents
   contribute another record to construct, even in a diamond. *)
open Env
open Type_checker

let metadata c owner =
  match Env.record_info c.env owner with
  | Some info -> info
  | None -> fail "no structure metadata for %s" owner

(* Use the flat constructor for field order and dependency types. Walk
   stored parents only to project a source or locate a field method. *)
let inherited c ~check expected base seen =
  let rec visit path explicit ty source =
    let d,us,ps = Inductive.ind_head c ty in
    if List.mem d.name path then fail "cyclic structure inheritance at %s" d.name;
    let info = metadata c d.name in
    List.concat_map (fun name ->
      let projection = d.name ^ "." ^ name in
      let prior = Option.map (fun x -> Recursor.app c projection us (ps @ [x])) source in
      let supplied = Hashtbl.find_opt seen name in
      if explicit && supplied<>None then fail "field %s conflicts with an explicit parent" name;
      if List.exists (fun p -> p.subobject && p.projection=projection) info.parents then begin
        let proj = lookup c projection in
        let self = Term.fresh c.a ty in
        let dom = Recursor.specialize_params c proj us (ps @ [self]) in
        if Matcher.occurs self dom then fail "dependent parent %s" projection;
        let value = match supplied with
          | None -> prior
          | Some v -> Hashtbl.remove seen name; Some (check dom v) in
        visit (d.name::path) (explicit || supplied<>None) dom value
      end else [name,(projection,List.length ps,prior)]) info.fields in
  visit [] false expected base

let build ?finish c ctx ~field_proof ~check:check_in ~global expected base fields =
  let check = check_in ctx [] in
  let d,us,params = Inductive.ind_head c expected in
  let info = metadata c d.name in
  let seen = Hashtbl.create 8 in
  List.iter (fun (name,v) ->
    if Hashtbl.mem seen name then fail "duplicate field %s" name;
    Hashtbl.add seen name v) fields;
  let ctor = lookup c (d.name ^ ".mk") in
  (* Keep a parent instance intact when its fields were not supplied.
     Flattening it would lose the constructor's instance binder. *)
  let direct () =
    let rec complete kinds = function
      | [] -> true
      | name::rest ->
          let k,ks = next_binder kinds in
          (k<>Explicit || Hashtbl.mem seen name ||
           Env.find c.env (Structure_fields.default_name d.name name)<>None)
          && complete ks rest in
    List.for_all (fun (n,_) -> List.mem n info.fields) fields &&
    (base<>None || complete (List.drop (List.length params) ctor.binders) info.fields) in
  let flat,names,leaves =
    if info.parents=[] || direct () then None,info.fields,[]
    else
        let ctor = lookup c (d.name ^ ".mk._flat_ctor") in
        let leaves = inherited c ~check expected base seen in
        let names = List.drop (List.length params) ctor.labels in
        if List.length names<>List.length leaves || not (List.for_all (fun n -> List.mem_assoc n leaves) names)
        then fail "inconsistent flat constructor fields for %s" d.name;
        Some ctor,names,leaves in
  Hashtbl.iter (fun name _ ->
    if not (List.mem name names) then fail "unknown field %s of %s" name d.name) seen;
  let field name = match flat with
    | Some _ -> List.assoc name leaves
    | None ->
        let projection = d.name ^ "." ^ name in
        projection,List.length params,Option.map (fun x -> Recursor.app c projection us (params @ [x])) base in
  (* A method implementation with bare parameters lists only its
     explicit arguments. Recover the other binders from its projection. *)
  let method_body name v = match v with
    | Parser.Lambda (false,_,None,_) | Parser.Apply _ | Parser.Ref _ ->
        let rec insert kinds (v:Parser.term) : Parser.term = match kinds,v with
          | (Implicit|Strict)::ks,(Apply _|Ref _) ->
              Lambda (false,"$implicit",None,insert ks v)
          | (Implicit|Strict|Instance as k)::ks,Lambda (false,_,None,_) ->
              Lambda (k=Instance,"$implicit",None,insert ks v)
          | Explicit::ks,Lambda (false,id,None,b) ->
              Lambda (false,id,None,insert ks b)
          | _ -> v in
        let projection,arity,_ = field name in
        (match Env.find c.env projection with
         | Some proj ->
             List.drop (arity+1) proj.domains,insert (List.drop (arity+1) proj.binders) v
         | None -> [],v)
    | _ -> [],v in
  let given _ name dom = match Hashtbl.find_opt seen name with
    | Some v ->
        let domains,body = method_body name v in
        Some (check_in ctx domains dom body)
    | None -> let _,_,prior = field name in prior in
  let ctor = Option.value ~default:ctor flat in
  let kinds = List.drop (List.length params) ctor.binders in
  let kind i = Option.value ~default:Explicit (List.nth_opt kinds i) in
  let missing name dom =
    let i = Option.get (List.find_index ((=) name) names) in
    if kind i = Instance then Application.instance c ctx dom
    else match Term.spine dom with
      | {node=Const ("autoParam",_);_},[ty;{node=Const (id,_);_}] ->
          field_proof name ty (Field_tactic.run c ctx ~check:(fun ctx -> check_in ctx []) id ty)
      | _ -> fail "missing field %s of %s" name d.name in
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
  if flat=None && base=None && List.length fields < List.length names && infer_fields false kinds names then
    let args = List.filter_map (fun name ->
      Option.map (fun v -> Parser.Named (name,snd (method_body name v)))
        (Hashtbl.find_opt seen name)) names in
    global (Some expected) ctor.name us args
  else Structure_fields.fill ?finish ?flat ?proof:(Option.map (fun _ -> field_proof) flat) c d.name us params names ~given ~missing
