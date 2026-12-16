(* Each variable command creates a persistent local context. Later jobs
   extend its local numbering in their own arenas. No section locals may
   escape closing the type and value of a declaration. *)
open Env
open Term
open Type_checker

type t = (string * binder * Term.t) list

let context vs =
  List.concat_map (fun (name,k,x) ->
    if k = Instance then [name,x;"$instance",x] else [name,x]) vs

let remaining_levels params us names =
  let levels = List.combine params us in
  let replacement p = List.assoc p levels in
  if List.for_all (fun p -> replacement p = Level.Param p) names then
    fail "unable to specialize section universe";
  (* A successor keeps the parameter as its polymorphic predecessor. *)
  List.filter (fun p -> match replacement p with
    | Level.Param q | Level.Succ (Param q) -> p=q
    | _ -> false) names

(* Rebuild the telescope in dependency order in this job's arena.
   Other commands can still be using the original polymorphic locals. *)
let instantiate a params us vs =
  let subst = Ids.create 16 in
  List.fold_right (fun (name,k,x) acc ->
    let ty = specialize a params us (local_type x) in
    let ty = rewrite a ty ~skip:(fun _ e -> e.top=0)
      ~leaf:(fun _ e -> match e.node with Local _ -> Ids.find subst e.id | _ -> e) in
    let y = fresh a ty in
    Ids.add subst x.id y;
    (name,k,y)::acc) vs []

let add c elab vs (cmd:Parser.command) =
  let rec loop vs kinds syntax =
    match kinds,syntax with
    | [],Parser.Universe Level.Zero -> vs
    | k::ks,Parser.Forall (_,name,ty,next) ->
        if List.exists (fun (n,_,_) -> n = name) vs then fail "duplicate variable %s" name;
        let dom = elab (context vs) ty in
        ignore (sort c (infer c true dom));
        if k = Instance && not (Application.class_type c.env dom) then
          fail "expected a class for variable %s" name;
        loop ((name,k,fresh c.a dom)::vs) ks next
    | _ -> fail "invalid variable declaration"
  in loop vs cmd.binders (Option.get cmd.ty)

(* A theorem's parameters are determined before its proof is elaborated.
   Definitions can also acquire parameters from their implementations. *)
let select ~theorem ~included ~omitted vs terms =
  if vs = [] && included = [] then [] else
  let seen = Ids.create 32 in
  let rec visit x =
    if x.top > 0 && not (Ids.mem seen x.id) then begin
      Ids.add seen x.id ();
      match x.node with
      | Local _ -> visit (local_type x)
      | Proj (_,_,ty) -> visit ty
      | Pi (u,v) | Lam (u,v) | App (u,v) -> visit u; visit v
      | Let (t,u,v,_) -> visit t; visit u; visit v
      | _ -> ()
    end in
  List.iter visit terms;
  List.iter (fun name ->
    match List.find_opt (fun (n,_,_) -> n = name) vs with
    | Some (_,_,x) -> visit x
    | None -> fail "unknown section variable %s" name) included;
  if theorem then List.iter (fun (name,k,x) ->
    if k = Instance && not (List.mem name omitted) then begin
      let rec available t = t.top = 0 || Ids.mem seen t.id ||
        match t.node with
        | Pi (u,v) | Lam (u,v) | App (u,v) -> available u && available v
        | Let (t,u,v,_) -> available t && available u && available v
        | Proj (_,_,t) -> available t
        | _ -> false in
      if available (local_type x) then visit x
    end) (List.rev vs);
  List.filter (fun (name,_,x) ->
    let used = Ids.mem seen x.id in
    if used && List.mem name omitted then fail "cannot omit referenced section variable %s" name;
    used) vs

let close_decl a vs binders ty value =
  let xs = List.rev_map (fun (_,_,x) -> x) vs in
  let binders = List.fold_left (fun ks (_,k,_) -> Env.cons k ks) binders vs in
  let ty = close a ~lambda:false xs ty in
  let value = Option.map (close a ~lambda:true xs) value in
  if ty.top <> 0 || Option.fold ~none:false ~some:(fun x -> x.top <> 0) value then
    fail "unclosed local variable";
  binders,ty,value

let rec iter_params f = function
  | Level.Zero -> ()
  | Param p -> f p
  | Succ u -> iter_params f u
  | Max (u,v) | Imax (u,v) -> iter_params f u; iter_params f v

let universes scope explicit collect =
  if scope.Scope.universes = [] then explicit else
  let used = Hashtbl.create 4 in
  collect (iter_params (fun p -> Hashtbl.replace used p ()));
  explicit @ List.filter (Hashtbl.mem used) scope.universes

let iter_levels level =
  let seen = Ids.create 32 in
  let rec visit x =
    if x.poly && not (Ids.mem seen x.id) then begin
      Ids.add seen x.id ();
      match x.node with
      | Sort u -> level u
      | Const (_,us) -> List.iter level us
      | Proj (_,_,t) -> visit t
      | Pi (u,v) | Lam (u,v) | App (u,v) -> visit u; visit v
      | Let (t,u,v,_) -> visit t; visit u; visit v
      | _ -> ()
    end in
  visit

(* Lean generalizes the inferred universes of a theorem's open
   signature before adding the section telescope. Named universes
   stay in declaration order. *)
let theorem_levels declared scope ty =
  let fixed p = List.mem p declared && not (Constraints.flexible p) in
  let named,inferred = List.partition fixed scope.Scope.universes in
  match inferred with
  | [] | [_] -> scope
  | _ ->
      let seen = ref [] in
      let record p =
        if List.mem p inferred && not (List.mem p !seen) then seen := p::!seen in
      iter_levels (iter_params record) ty;
      let rest = List.filter (fun p -> not (List.mem p !seen)) inferred in
      {scope with universes=named @ List.rev_append !seen rest}

let parameters scope explicit ty value =
  universes scope explicit (fun level ->
    let visit = iter_levels level in
    visit ty; Option.iter visit value)

let inductive_params (cmd:Parser.command) =
  universes cmd.scope cmd.params (fun level ->
    let scan = Parser.reference_rank ~level (fun _ -> 0) in
    List.iter (fun (t:Parser.inductive) ->
      ignore (scan t.signature);
      List.iter (fun (_,ty) -> ignore (scan ty)) t.constructors) cmd.inductives)
