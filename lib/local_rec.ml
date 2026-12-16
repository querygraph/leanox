(* Lean.Elab.LetRec and slean-elab/src/let_rec.rs. Each command owns
   its placeholders. Recursive edges have already become eliminators.
   References between helpers are applications of a fresh local to its
   captures, so ordinary binder abstraction works unchanged. Resolve the
   local heads only after type inference, before any kernel check. *)
open Env
open Term
open Type_checker

type t = {
  root : string;
  abstract_proofs : bool;
  parent : string;
  replacements : Term.t Ids.t;
  calls : decl Ids.t;
  kinds : binder Ids.t;
  helpers : (Parser.term * string) list;
  mutable declarations : decl list;
  proof_offset : int;
  mutable field_proofs : (Parser.term * string * string) list;
}

let create ~abstract_proofs (cmd:Parser.command) vs =
  let kinds = Ids.create 8 in
  List.iter (fun (_,k,x) -> Ids.add kinds x.id k) vs;
  let helpers = List.filter_map (fun (h:Parser.auxiliary) ->
    Option.map (fun t -> t,h.suffix) h.site) cmd.auxiliaries in
  let proof_offset = List.fold_left (fun n (h:Parser.auxiliary) ->
    if String.starts_with ~prefix:"_proof_" h.suffix then n+1 else n) 0 cmd.auxiliaries in
  {helpers;proof_offset;field_proofs=[];root=cmd.name;abstract_proofs;parent=Parser.helper_parent cmd;kinds;
   replacements=Ids.create 4;calls=Ids.create 4;declarations=[]}

let helper state syntax =
  List.find_map (fun (t,id) -> if t==syntax then Some id else None) state.helpers

let parent state name = if state.root=name then state.parent else name

let resolve state a t =
  rewrite a t ~skip:(fun _ e -> e.top = 0) ~leaf:(fun _ e ->
    Option.value ~default:e (Ids.find_opt state.replacements e.id))

(* Include the dependency closure of the free variables' types. Pattern
   bindings can be projections or constructor applications, so the context
   alone does not enumerate all the variables that must be abstracted. *)
let captures state ctx ty v =
  let seen = Ids.create 16 and variables = ref [] in
  let rec visit x =
    if x.top>0 && not (Ids.mem seen x.id) then begin
      Ids.add seen x.id ();
      match x.node with
      | Local _ when not (Ids.mem state.replacements x.id) ->
          visit (local_type x);
          variables := x :: !variables
      | Proj (_,_,y) -> visit y
      | Lam (a,b) | Pi (a,b) | App (a,b) -> visit a; visit b
      | Let (a,b,c,_) -> visit a; visit b; visit c
      | _ -> ()
    end in
  visit ty; visit v;
  let xs = List.sort (fun x y -> Int.compare x.top y.top) !variables in
  let label x =
    match List.find_opt (fun (name,y) -> x==y && name<>"$instance") ctx with
    | Some (name,_) -> name
    | None -> "_" in
  let kind x = Option.value ~default:Explicit (Ids.find_opt state.kinds x.id) in
  xs,List.map label xs,List.map kind xs

let add state d v =
  (* Application inference can visit the same syntax more than once. *)
  (match List.find_opt (fun old -> old.name=d.name) state.declarations with
   | None -> state.declarations <- d::state.declarations
   | Some ({kind=(Definition (_,body) | Theorem body);_} as h) when
       h.params=d.params && h.binders=d.binders &&
       same h.ty d.ty && same body v -> ()
   | _ -> fail "inconsistent elaborations of %s" d.name)

let matcher state c d body level =
  add state d body;
  let ty = specialize c.a d.params [level] d.ty in
  let placeholder = fresh c.a ty in
  Ids.add state.replacements placeholder.id (mk c (Const (d.name,[level])));
  placeholder

let register state scope c ctx (local:decl) value =
  let a = c.a in
  let xs,labels,ks = captures state ctx local.ty value in
  let open_ty = close a ~lambda:false xs local.ty in
  let ty = resolve state a open_ty in
  let v = resolve state a (close a ~lambda:true xs value) in
  if ty.top <> 0 || v.top <> 0 then fail "unclosed variable in %s" local.name;
  let params = Section.parameters {scope with Scope.universes=c.decl.params} [] ty (Some v) in
  let binders = List.fold_right Env.cons ks local.binders in
  let kind = if is_prop c local.ty then Theorem v else Definition (1,v) in
  let d = {local with ty;params;labels=labels @ local.labels;binders;kind} in
  add state d v;
  let placeholder = fresh a open_ty in
  let actual = mk c (Const (d.name,List.map (fun p -> Level.Param p) params)) in
  Ids.add state.replacements placeholder.id actual;
  let fn = apps a placeholder xs in
  Ids.add state.calls fn.id local;
  fn

let proof state scope c ctx id ty p =
  expect c p ty;
  let name = state.root ^ "." ^ id in
  let header = {c.decl with name;ty;labels=[];binders=[]} in
  register state scope c ctx header p

(* Lean.Meta.abstractProof reduces lets in an inferred private type.
   Open binders first so every substitution argument is closed. *)
let zeta c ty =
  let cache = Ids.create 16 in
  let rec go t = memo_id cache t.id (fun () ->
    tick c;
    let binder ctor d b =
      let d = go d in
      let x = fresh c.a d in
      mk c (ctor d (abstract c.a x (go (inst c.a b x)))) in
    match t.node with
    | Let (_,v,b,_) -> go (inst c.a b v)
    | Pi (d,b) -> binder (fun d b -> Pi (d,b)) d b
    | Lam (d,b) -> binder (fun d b -> Lam (d,b)) d b
    | App _ ->
        let fn,args = spine t in
        beta c.a (go fn) (List.map go args)
    | Proj _ -> mk c (map_children go t.node)
    | _ -> t) in
  go ty

(* A single literal may be visited repeatedly while inferring arguments.
   Reuse each field's name and let add check that its proof is stable. *)
let field_proof state scope c ctx site field ty value =
  let id = match List.find_opt (fun (t,n,_) -> t==site && n=field) state.field_proofs with
    | Some (_,_,id) -> id
    | None ->
        let id = "_proof_" ^ string_of_int (state.proof_offset + List.length state.field_proofs + 1) in
        state.field_proofs <- (site,field,id)::state.field_proofs;
        id in
  proof state scope c ctx id ty value

(* Resolve forward references within a block before elaborating its users.
   A single recursive edge is handled by the ordinary structural matcher.
   A cycle between distinct functions needs mutual recursion. *)
let ordered helpers =
  let names = List.map (fun d -> d.Parser.short,d) helpers in
  let visited = Hashtbl.create 4 and result = ref [] in
  let rec visit (d:Parser.helper) =
    match Hashtbl.find_opt visited d.short with
    | Some true -> ()
    | Some false -> fail "unsupported mutual recursion involving %s" d.short
    | None ->
        Hashtbl.add visited d.short false;
        let ref_ id =
          let n = match String.index_opt id '.' with None -> id | Some i -> String.sub id 0 i in
          if n<>d.short then Option.iter visit (List.assoc_opt n names);
          0 in
        let scan t = ignore (Parser.reference_rank ~free:true ref_ t) in
        Option.iter scan d.signature_; scan d.implementation;
        Hashtbl.replace visited d.short true;
        result := d :: !result in
  List.iter visit helpers;
  List.rev !result

let finish state line =
  let n = List.length state.declarations in
  List.mapi (fun i (d:decl) -> {d with line=line-n+i}) (List.rev state.declarations)

(* Lean can infer an equation helper's signature from its use. Start
   with the result expected at a direct call. Each supplied argument
   gives a domain. For syntax that cannot synthesize a type on its own
   (notably []), look for an equation variable passed to a known local
   function. A method preserving its receiver type can transmit that
   constraint too. All inferred domains are rechecked at the call and
   in every branch. *)
let infer_equations c ctx ~synth (h:Parser.helper) body expected =
  let rec arguments args = function
    | Parser.Apply (f,x) -> arguments (x::args) f
    | DoAction t -> arguments args t
    | Ref (id,[]) when id=h.short -> Some args
    | _ -> None in
  let rec equations = function
    | Parser.Lambda (_,_,None,t) -> equations t
    | Match (_,_,alts) -> Some alts
    | _ -> None in
  match expected,arguments [] body,h.implementation with
  | Some result,Some args,(Parser.Lambda (_,_,None,_) as impl) ->
    let hint i =
      let found = ref None in
      let add ty = match !found with
        | None -> found := Some ty
        | Some prev when defeq c prev ty -> ()
        | _ -> fail "conflicting constraints on argument %d of %s" (i+1) h.short in
      let preserves ty field =
        match Constraints.head_name ty with
        | None -> false
        | Some owner ->
            match Env.find c.env (owner ^ "." ^ field) with
            | Some d when d.line<c.decl.line ->
                let xs,result = Recursor.binders c ~reduce:false d.ty in
                let rec explicit ks = function
                  | [] -> []
                  | x::xs ->
                      let k,ks = Env.next_binder ks in
                      if k=Explicit then x::explicit ks xs else explicit ks xs in
                (match explicit d.binders xs with
                 | [x] -> same (local_type x) result
                 | _ -> false)
            | _ -> false in
      let branch (patterns,rhs) =
        match List.nth_opt patterns i with
        | Some (Parser.Pattern (id,[])) when id<>"_" ->
            let argument f arg = match f,arg with
              | Parser.Ref (name,[]),Parser.Ref (s,[]) ->
                  (match List.assoc_opt name ctx with
                   | Some x when name<>h.short ->
                       (match (infer c true x).node with
                        | Pi (dom,_) ->
                            (match String.split_on_char '.' s with
                             | [v] when v=id -> add dom
                             | [v;field] when v=id && preserves dom field -> add dom
                             | _ -> ())
                        | _ -> ())
                   | _ -> ())
              | _ -> () in
            ignore (Parser.reference_rank ~argument (fun _ -> 0) rhs)
        | _ -> () in
      Option.iter (List.iter branch) (equations impl);
      match !found with
      | Some t -> t
      | None -> fail "cannot infer argument %d of %s" (i+1) h.short in
    let types = List.mapi (fun i arg ->
      match synth arg with
      | value -> infer c true value
      | exception Failure _ when c.fuel>0 -> hint i) args in
    Some (List.fold_right (fun ty body -> mk c (Pi (ty,body))) types result)
  | _ -> None
