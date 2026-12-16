(* First-order term and universe constraints shared by application
   elaboration, rewriting and instance search. *)
open Env
open Term
open Type_checker

let rec head ty = match ty.node with
  | App (f,_) -> head f
  | node -> node

let head_name ty = match head ty with
  | Const (name,_) -> Some name
  | _ -> None

(* Two different inductive heads cannot become definitionally equal.
   Leave variables, projections and reducible aliases unconstrained. *)
let inductive env name =
  match Env.find env name with Some {kind=Inductive _;_} -> true | _ -> false

let incompatible env a b =
  match head a,head b with
  | Const (x,_),Const (y,_) when x <> y -> inductive env x && inductive env y
  | _ -> false

type constraints = {
  c : checker;
  d : decl;
  mutable levels : (string * Level.t) list;
  mutable vars : Term.t list;
  mutable values : (Term.t * Term.t) list;
}

let start c d us =
  if List.length us > List.length d.params then
    fail "wrong universe arity for %s" d.name;
  (* A suffix of explicit universe arguments can be omitted, e.g.
     ULift.{v} α takes its second level from the type of α. *)
  let levels = List.combine (List.take (List.length us) d.params) us in
  {c;d;levels;vars=[];values=[]}

let variable s dom =
  let x = fresh s.c.a dom in
  s.vars <- x::s.vars; x

let rec collect_level s pattern actual = match pattern,actual with
  | Level.Param p,v when List.mem p s.d.params && not (List.mem_assoc p s.levels) ->
      s.levels <- (p,v)::s.levels
  | Level.Succ a,b -> Option.iter (collect_level s a) (Level.predecessor b)
  | _ -> ()

(* Corresponding homogeneous methods and specialized operations,
   e.g. HMod.hMod, Mod.mod and Nat.mod. *)
let binary_methods = [
  "HAppend.hAppend",".append"; "HAdd.hAdd",".add"; "HMul.hMul",".mul";
  "HSub.hSub",".sub"; "HDiv.hDiv",".div"; "HMod.hMod",".mod"; "HPow.hPow",".pow"
]

(* Dot notation must try every intermediate type namespace before full
   reduction, e.g. Weekday.Ordinal -> Bounded.LE -> Bounded -> Subtype.
   Keep a successful type application for learning hidden arguments. *)
let rec expose_head c accept t =
  match spine t with
  | {node=Const (id,us);_},args ->
      (match accept id with
       | Some x -> Some (x,t)
       | None ->
           match lookup c id with
           | {kind=Definition (_,body);_} as d ->
               tick c;
               expose_head c accept (beta c.a (apply_levels c d us body) args)
           | _ -> None)
  | _ -> None

(* Rigid disagreements are checked on the finished term. A constraint
   under a binder cannot assign an open expression to an outer hole. *)
let rec collect s pattern actual =
  match pattern.node,actual.node with
  | Local _,_ when actual.loose = 0 && List.exists ((==) pattern) s.vars ->
      if Option.is_none (Unify.find s.values pattern) then begin
        let dom = local_type pattern in
        let assign () = s.values <- (pattern,actual)::s.values in
        if dom.poly || dom.top > 0 then begin
          let ty = infer s.c true actual in
          (* A shared method can be applied at different types. A later
             occurrence may give the correct argument via a projection. *)
          if not (incompatible s.c.env dom ty) then (assign (); collect s dom ty)
        end else assign ()
      end
  | App ({node=App ({node=Const ("optParam",_);_},dom);_},_),_ -> collect s dom actual
  | App ({node=Const (("outParam"|"semiOutParam"),_);_},dom),_ ->
      (* These class parameter annotations are transparent to unification.
         Final application checking still uses the original domain. *)
      collect s dom actual
  | Sort u,Sort v -> collect_level s u v
  | Const (n,us),Const (m,vs) when n = m && List.length us = List.length vs ->
      List.iter2 (collect_level s) us vs
  | App (({node=Local _;_} as f),{node=Bound i;_}),App (fn,{node=Bound j;_})
      when i=j && List.exists ((==) f) s.vars ->
      collect s f fn
  | App (({node=Local _;_} as f),{node=Bound _;_}),_
      when List.exists ((==) f) s.vars ->
      (* f x against g (h x) cannot fix f to g. Wait for a direct
         occurrence of f elsewhere in this application. *)
      ()
  | App (p,q),App (x,y) ->
      (* Reduce a head beta redex before matching. Its last argument
         need not be the argument of the resulting application. *)
      (match spine pattern,spine actual with
       | (({node=Local _;_} as f),_),({node=Const (name,_);_},_)
           when actual.loose=0 && s.values<>[] ->
           (* Match operands at the supplied callback's head. The wrapper
              may project its input before forwarding it. *)
           (match Option.bind (Unify.find s.values f) head_name with
            | Some n when n<>name ->
                Option.iter (fun (_,t) -> collect s pattern t)
                  (expose_head s.c (fun id -> if id=n then Some () else None) actual)
            | _ -> collect s p x; collect s q y)
       | _,({node=Lam _;_} as f,args) when actual.loose=0 ->
           tick s.c; collect s pattern (beta s.c.a f args)
       | _,({node=Lam _;_},_) ->
           (* A partially applied family under a callback Pi can still
              mention the bound input. Use capture-avoiding open beta. *)
           collect s pattern (Equation.reduce_type s.c actual)
       | ({node=Const (rel,_);_},[a;i;l;r]),({node=Const (other,_);_},[b;j;u;v])
           when List.mem (rel,other) ["GT.gt","LT.lt";"LT.lt","GT.gt";"GE.ge","LE.le";"LE.le","GE.ge"] ->
           collect s a b; collect s i j; collect s l v; collect s r u
       | ({node=Const (a,_);_},args),(({node=Const (b,_);_} as f),xs)
           when a<>b && List.length args=6 && List.mem_assoc a binary_methods ->
           (* The target may be a projection from a just-constructed
              witness. Its final arguments are not the operands of the
              arithmetic expression stored in that field. *)
           (match if actual.loose=0 then Equation.projection s.c f xs else None with
            | Some field -> tick s.c; collect s pattern field
            | None ->
                let suffix = List.assoc a binary_methods in
                if List.length xs>=2 && String.ends_with ~suffix b then
                  List.iter2 (collect s) (List.drop 4 args) (List.drop (List.length xs-2) xs))
       | ({node=Const ((("LE.le"|"LT.lt") as rel),_);_},_),
         ({node=Const ((("LE.le"|"LT.lt") as other),_);_},_)
           when rel<>other && actual.loose=0 && pattern.loose=0 ->
           let p = whnf s.c pattern and t = whnf s.c actual in
           if head_name p = Some "Nat.le" && head_name t = Some "Nat.le" then collect s p t
       | ({node=Const ("Ne",_);_},[a;l;r]),({node=Const ("Not",_);_},[eq]) ->
           (match spine eq with
            | {node=Const ("Eq",_);_},[b;u;v] -> collect s a b; collect s l u; collect s r v
            | _ -> ())
       | ({node=Const ("Max.max",_);_},[_;_;l;r]),({node=Const ("Nat.max",_);_},[u;v]) ->
           collect s l u; collect s r v
       | ({node=Const (a,_);_},_),({node=Const (b,_);_},_) when a<>b ->
           (match (lookup s.c a).kind with
            | _ when a="Max.max" && actual.loose=0 ->
                (match lookup s.c b with
                 | {kind=Definition _;_} as d ->
                     (match Equation.head s.c d actual with
                      | Some v when head_name v=Some "Nat.max" -> collect s pattern v
                      | _ -> ())
                 | _ -> ())
            | Constructor _ when actual.loose=0 ->
                let v = whnf s.c actual in
                let v = match v.node with Nat n -> nat_view s.c n | _ -> v in
                if head_name v=Some a then collect s pattern v
            | _ when actual.loose=0 ->
                (* A wrapper can hide the only occurrence of a phantom
                   parameter, e.g. the comparison of a raw tree map.
                   Unfold just one layer, retaining the shared head. *)
                (match lookup s.c b with
                 | {kind=Definition (_,body);_} as d ->
                     let f,args = spine actual in
                     let us = match f.node with Const (_,us) -> us | _ -> assert false in
                     let rec result t = match t.node with
                       | Lam (_,b) -> result b
                       | _ -> head_name t in
                     (* A method can hide the matching head inside
                        the dictionary's implementation. *)
                     (match result body with
                      | None ->
                          (match Equation.projection ~reduce:true s.c f args with
                           | Some v when head_name v=Some a -> collect s pattern v
                           | _ -> ())
                      | Some n when n=a ->
                          tick s.c;
                          let v = beta s.c.a (apply_levels s.c d us body) args in
                          if head_name v=Some a then collect s pattern v
                      | _ -> ())
                 | _ -> ())
            | _ -> ())
       | _ -> collect s p x; collect s q y)
  | Lam (p,q),Lam (x,y) | Pi (p,q),Pi (x,y) ->
      collect s p x; collect s q y
  | _ -> ()

(* An unannotated type constructor in a section binder may leave its
   input universe open. Temporary slot numbers precede the new local,
   so later variable commands cannot reuse those names. *)
exception Declare_levels of string list
exception Fix_levels of string list * Level.t list * int
let flexible = String.starts_with ~prefix:"$section_"

let delayed_levels s x =
  let missing = ref [] in
  let us = List.mapi (fun i p ->
    match List.assoc_opt p s.levels with
    | Some u -> u
    | None when s.c.decl.name="$variable" ->
        let name = Printf.sprintf "$section_%d_%d" x.top i in
        if not (List.mem name s.c.decl.params) then missing := name::!missing;
        Level.Param name
    | None -> Level.Param ("$pending." ^ p)) s.d.params in
  if !missing<>[] then raise (Declare_levels !missing);
  us

(* A candidate has to match the entire goal after substitution. Only
   inferred section levels can change, and their solutions must be rigid.
   Re-elaboration then checks all earlier uses with that same choice. *)
let constrain_section c ty goal =
  if ty.poly && List.exists flexible c.decl.params && c.decl.name<>"$variable" then begin
    let params = List.filter flexible c.decl.params in
    let s = start c {c.decl with params} [] in
    collect s ty goal;
    let rigid = List.filter (fun p -> not (flexible p)) c.decl.params in
    let us = List.map (fun p -> match List.assoc_opt p s.levels with
      | Some u -> (try Level.validate rigid u; u with Failure _ -> Level.Param p)
      | None -> Level.Param p) c.decl.params in
    if List.exists2 (fun p u -> u<>Level.Param p) c.decl.params us &&
       defeq c (specialize c.a c.decl.params us ty) goal then
      raise (Fix_levels (c.decl.params,us,c.fuel))
  end

(* A section variable introduced as Sort ?u can later be used as
   Type ?v. Keep the predecessor polymorphic in this declaration. *)
let require_type s p assignments =
  let c = s.c in
  List.iter (fun (x,v) -> match (local_type x).node,v.node with
    | Sort (Succ (Param q)),Local _ when p=q ->
        (match (local_type v).node with
         | Sort (Param u) when String.starts_with ~prefix:"$section_auto_" u &&
                               List.mem u c.decl.params && c.decl.name<>"$variable" ->
             let us = List.map (fun r -> if r=u then Level.Succ (Param u)
                                          else Level.Param r) c.decl.params in
             raise (Fix_levels (c.decl.params,us,c.fuel))
         | _ -> ())
    | _ -> ()) assignments

let levels ?(arguments=[]) s =
  List.map (fun p -> match List.assoc_opt p s.levels with
    | Some u -> u
    | None ->
        require_type s p s.values;
        require_type s p arguments;
        fail "cannot infer universe %s of %s" p s.d.name) s.d.params

let value s x = match Unify.find s.values x with
  | Some v -> v
  | None -> fail "cannot infer implicit argument of %s" s.d.name
