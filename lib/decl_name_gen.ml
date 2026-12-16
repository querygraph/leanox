(* Lean.Elab.DeclNameGen and slean-elab/src/decl_name_gen.rs.
   The name depends on the elaborated signature and on which project
   supplied its constants. The shared index is frozen before any worker
   looks at it. Builds without anonymous instances skip the index. *)
open Env
open Term
open Type_checker

let origins (base:Imports.t) sources offset ends =
  let projects = Iarray.map (fun (s:Project.source) -> Project.package s.module_name) sources in
  let modules = ref base.module_names in
  let needed = not (Names.is_empty base.by_path) && Iarray.exists (fun (s:Project.source) ->
    Iarray.exists (function Parser.Declaration cmd -> Parser.anonymous cmd | _ -> false) s.items) sources in
  let binary = Hashtbl.create 128 in
  if needed then begin
    Iarray.iter (fun (s:Project.source) ->
      let specs = List.filter (fun i -> i.Module_header.id<>"Init") s.header in
      List.iter2 (fun (spec:Module_header.import) -> function
        | Project.Binary p -> modules := Names.add p spec.id !modules
        | Local _ -> ()) specs s.dependencies) sources;
    Names.iter (fun path (b:Imports.block) ->
      let project = Project.package (Option.value ~default:"Init" (Names.find_opt path !modules)) in
      List.iter (fun d -> Hashtbl.replace binary d.name project) b.own) base.by_path
  end;
  let rec local line lo hi =
    if lo=hi then Iarray.get projects lo else
    let mid = lo+(hi-lo)/2 in
    if ends.(mid) >= line then local line lo mid else local line (mid+1) hi in
  fun d ->
    if d.line > offset then local d.line 0 (Array.length ends-1)
    else Option.value ~default:"Init" (Hashtbl.find_opt binary d.name)

type shape = Skip | Constant of string | SortName of string
           | Apply of shape * shape | Forall of shape * shape

let generate ~origin c (scope:Scope.t) ty =
  let project = Project.package scope.module_name in
  let same_project = ref false in
  let seen = Hashtbl.create 16 in
  let mention id =
    match Env.find c.env id with
    | Some d -> if origin d=project then same_project := true
    | None -> () in
  let rec prefix s = match String.rindex_opt s '.' with
    | None -> ()
    | Some i ->
        let ns = String.sub s 0 i in
        if Option.is_some (Env.find c.env ns) then begin
          Hashtbl.replace seen (Constant ns) (); mention ns
        end;
        prefix ns in
  prefix (Scope.prefix scope);
  let rec type_former ty = match (whnf c ty).node with
    | Sort _ -> true
    | Pi (dom,b) -> type_former (inst c.a b (fresh c.a dom))
    | _ -> false in
  let proof t = is_prop c (infer c false t) in
  let rec shape t =
    tick c;
    if proof t then Skip else
    match t.node with
    | Const (id,_) -> Constant id
    | Sort u -> SortName (match u with Zero -> "Prop" | Succ _ -> "Type" | _ -> "Sort")
    | Pi (dom,b) ->
        let dom' = if b.loose<>0 then Skip else shape dom in
        Forall (dom',shape (inst c.a b (fresh c.a dom)))
    | Lam (dom,b) ->
        let x = fresh c.a dom in
        (match (inst c.a b x).node with
         | App (f,y) when y==x && not (Matcher.occurs x f) -> shape f
         | _ -> shape (inst c.a b x))
    | Let (_,v,b,_) -> shape (inst c.a b v)
    | App _ ->
        let h,args = spine t in
        let kinds = match h.node with Const (id,_) -> (lookup c id).binders | _ -> [] in
        let rec apply f ks = function
          | [] -> f
          | x::rest ->
              let k,ks = Env.next_binder ks in
              let f = if (k=Explicit || (match x.node with
                | Sort _ -> false | _ -> type_former (infer c false x))) && not (proof x)
                then Apply (f,shape x) else f in
              apply f ks rest in
        apply (shape h) kinds args
    | _ -> Skip in
  let rec visit omit e =
    if Hashtbl.mem seen e then "" else begin
      Hashtbl.add seen e ();
      match e with
      | Skip -> ""
      | SortName s -> s
      | Constant id ->
          mention id;
          String.capitalize_ascii (List.hd (List.rev (String.split_on_char '.' id)))
      | Apply (f,x) -> let a = visit false f in a ^ visit false x
      | Forall (a,b) ->
          let s = visit false a in
          if omit && s="" then visit true b else "Forall" ^ s ^ visit false b
    end in
  let rec base = function
    | Forall (a,b) ->
        let result,requirements = base b in
        let s = visit true a in
        result,(if s="" then requirements else ("Of" ^ s)::requirements)
    | e -> visit false e,[] in
  let result,requirements = base (shape ty) in
  let suffix = if !same_project then "" else "_" ^ String.uncapitalize_ascii project in
  let id = Scope.qualify scope ("inst" ^ result ^ String.concat "" requirements ^ suffix) in
  let rec unused i =
    let s = if i=0 then id else id ^ "_" ^ string_of_int i in
    let p = Scope.private_name scope s in
    if Option.is_some (Env.find c.env s) || (s<>p && Option.is_some (Env.find c.env p))
    then (tick c; unused (i+1))
    else if scope.public then s else p in
  unused 0
