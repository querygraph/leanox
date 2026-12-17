(* Lean.Elab.AutoBound and slean-elab/src/auto_bound.rs. Discover free
   parameters only in the signature. Open them like section variables,
   so neither the declaration body nor a proof can create assumptions. *)
open Term
open Env

let levels vs (cmd:Parser.command) =
  let scope = cmd.scope in
  if not scope.auto && vs=[] then scope else
  let used = ref [] in
  let rec level inherited = function
    | Level.Param p when inherited && List.mem p cmd.params -> failwith ("duplicate universe " ^ p)
    | Level.Param p ->
        if not (List.mem p cmd.params || List.mem p scope.universes || List.mem p !used)
        then used := p::!used
    | Succ u -> level inherited u
    | Max (u,v) | Imax (u,v) -> level inherited u; level inherited v
    | Zero -> () in
  (* A variable command may infer a universe used again only through
     its locals. Include these before new signature levels, in binder
     order. Section.parameters will prune unused levels after closing. *)
  if vs<>[] then begin
    let visit = Section.iter_levels (level true) in
    List.iter (fun (_,_,x) -> visit (local_type x)) (List.rev vs)
  end;
  if not scope.auto then begin
    (* The inferred levels can occur in existing locals, but cannot
       be named explicitly while autoImplicit is off. *)
    let level = Level.validate (cmd.params @ scope.universes) in
    let check t = ignore (Parser.reference_rank ~level (fun _ -> 0) t) in
    Option.iter check cmd.ty; Option.iter check cmd.value
  end else begin
    let scan t = ignore (Parser.reference_rank ~level:(level false) (fun _ -> 0) t) in
    Option.iter scan cmd.ty;
    let rec domains = function
      | Parser.Lambda (_,_,Some t,b) -> scan t; domains b
      | _ -> () in
    if cmd.ty=None then Option.iter domains cmd.value;
    List.iter (fun (t:Parser.inductive) ->
      scan t.signature; List.iter (fun (_,v) -> scan v) t.constructors) cmd.inductives
  end;
  if !used=[] then scope else {scope with universes=scope.universes @ List.rev !used}

(* Applications can share universe constraints through several arguments.
   E.g. Rii α : Type fixes both arguments of ToStream at level zero,
   including the result of Iter (α := Rxi.Iterator α) α. *)
type level_var = Unknown | Known of Level.t | Link of level_var ref
type constraint_ =
  | AnySort | Type of level_var ref | Family of string * level_var ref
  | TypeConstructor of level_var ref * level_var ref | Fixed of Term.t

let rec representative r = match !r with
  | Link parent ->
      let root = representative parent in r := Link root; root
  | _ -> r

let join r s =
  let a = representative r and b = representative s in
  if a!=b then match !a,!b with
    | Unknown,_ -> a := Link b
    | _,Unknown -> b := Link a
    | _ -> () (* Actual binder checking diagnoses incompatible uses. *)

let constrain r u = join r (ref (Known u))

(* Turn an inferred domain back into binder syntax. Under an arrow,
   indices below depth refer to the callback's own parameters. A
   dependent arrow cannot be expressed with an anonymous binder. *)
let binder_syntax ~bound ty =
  let rec syntax depth t = match t.node with
    | Bound j when j >= depth -> bound (j - depth)
    | Sort u -> Some (Parser.Universe u)
    | Const (s,us) -> Some (Parser.Ref ("_root_." ^ s,us))
    | Pi (a,b) -> Option.bind (syntax depth a) (fun a ->
        Option.map (fun b -> Parser.Forall (Explicit,"_",a,b)) (syntax (depth+1) b))
    | App (f,x) -> Option.bind (syntax depth f) (fun f ->
        Option.map (fun x -> Parser.Apply (f,x)) (syntax depth x))
    | _ -> None in
  syntax 0 ty

let parameters a env line (cmd:Parser.command) vs =
  let inferred = ref [] and omitted = ref [] and functions = ref [] in
  let exists n = match Env.find env n with Some d -> d.line < line | _ -> false in
  let resolve = Scope.resolve ~env cmd.scope exists in
  let ascription = ref false in
  let bind ctx id dom =
    if id<>"_" && not (String.contains id '.') && not (List.mem id ctx) &&
       (List.mem id !omitted || (cmd.scope.auto && resolve id=None)) then
      match List.assoc_opt id !inferred with
      | None when !ascription && not (List.mem id !omitted) -> ()
      | None -> inferred := (id,ref dom)::!inferred
      | Some current ->
          match !current,dom with
          | TypeConstructor (p,q),TypeConstructor (u,v) -> join p u; join q v
          | Type a,Type b | Family (_,a),Family (_,b) -> join a b
          | Type a,Fixed {node=Sort (Succ u);_}
          | Fixed {node=Sort (Succ u);_},Type a -> constrain a u
          | AnySort,_ | Type _,Fixed _ -> current := dom
          | _ -> () in
  let rec flatten args = function
    | Parser.Apply (f,x) -> flatten (x::args) f
    | f -> f,args in
  let domain ctx id t =
    match t with
    | Parser.Hole | Parser.Ref ("_",[]) ->
        if List.mem id ctx || List.mem id !omitted then failwith ("duplicate implicit binder " ^ id);
        omitted := id :: !omitted;
        ctx
    | _ -> functions := (id,t)::!functions; id::ctx in
  (* Method signatures may identify distinct universe parameters of
     the receiver. For example DTreeMap.keysIter takes a map over one
     universe even though DTreeMap itself accepts two. Only transfer
     equalities forced by the receiver's type. *)
  let method_decl owner part =
    match Env.find env (owner ^ "." ^ part) with
    | Some d when d.line < line -> Some d
    | _ -> None in
  let constrain_methods id body owner levels =
    let method_ refname =
      match String.split_on_char '.' refname with
      | x::part::_ when x=id ->
          (match method_decl owner part with
           | Some d ->
               let rec domains t = match t.node with
                 | Pi (ty,b) ->
                     (match spine ty with
                      | {node=Const (n,us);_},_ when n=owner && List.length levels=List.length us ->
                          let known = ref [] in
                          List.iter2 (fun u r ->
                            match List.assoc_opt u !known with
                            | Some s -> join r s
                            | None -> known := (u,r)::!known) us levels
                      | _ -> domains b)
                 | _ -> () in
               domains d.ty
           | _ -> ())
      | _ -> () in
    if List.length levels>1 then
      ignore (Parser.reference_rank (fun n -> method_ n; 0) body) in
  (* A later argument can determine implicit parameters used by earlier
     fields. For cons k v l with l : AssocList α β, recover α and β from
     the type of l, then instantiate the domains α and β k in order.
     A callback domain may also mention these parameters under arrows.
     The elaborator still checks the binders and the full application. *)
  let dependent = ref [] and equations = ref [] in
  let infer_domains (d:decl) args =
    let values = Array.of_list (List.rev args) in
    let rec collect i ty acc = match ty.node with
      | Pi (dom,rest) when i<Array.length values ->
          (match values.(i) with
           | Some (Parser.Ref (x,[])) ->
               (match List.assoc_opt x !functions with
                | Some t ->
                    (match spine dom,flatten [] t with
                     | ({node=Const (n,_);_},ps),(Parser.Ref (m,_),xs)
                         when resolve m=Some n && List.length ps=List.length xs ->
                         List.iter2 (fun p x -> match p.node,x with
                           | Bound j,Parser.Ref (_,[]) when j<i && values.(i-1-j)=None ->
                               values.(i-1-j) <- Some x
                           | _ -> ()) ps xs
                     | _ -> ())
                | None -> ())
           | _ -> ());
          collect (i+1) rest ((i,dom)::acc)
      | _ -> acc in
    List.iter (fun (i,dom) ->
      match values.(i) with
      | Some (Parser.Ref (x,[])) when List.mem x !omitted && not dom.poly ->
          (* Do not introduce level parameters from the callee. *)
          let bound j = if j<i then values.(i-1-j) else None in
          Option.iter (fun ty -> dependent := (x,ty)::!dependent) (binder_syntax ~bound dom)
      | _ -> ()) (collect 0 d.ty []) in
  (* Recognize a method on a local whose type constructor is known.
     The receiver can occur before or after the callback. *)
  let method_call id =
    if !omitted=[] then None else match String.split_on_char '.' id with
    | [x;part] ->
        (match List.assoc_opt x !functions with
         | Some ty ->
             (match fst (flatten [] ty) with
              | Parser.Ref (owner,_) ->
                  Option.bind (resolve owner) (fun n ->
                    Option.map (fun d -> d,Some (n,Parser.Ref (x,[]))) (method_decl n part))
              | _ -> None)
         | None -> None)
    | _ -> None in
  let rec result t = match t.node with Pi (_,b) -> result b | _ -> t in
  (* A computed receiver may be the only connection between two
     universes. Link the result levels of its producer to the levels
     of the method's receiver parameter when their heads agree. *)
  let applied_method x part =
    match fst (flatten [] x) with
    | Parser.Ref (id,_) ->
        Option.bind (Option.bind (resolve id) (Env.find env)) (fun d ->
          Option.bind (Constraints.head_name (result d.ty)) (fun owner ->
            Option.map (fun method_ -> method_,Some (owner,x)) (method_decl owner part)))
    | _ -> None in
  let rec scan ?receiver ?output ctx expected = function
    | Parser.Equality (x,y) as eq when !omitted<>[] || (cmd.scope.auto && not !ascription) ->
        (* A constructor argument can acquire its domain from the
           other side of an equality, e.g. xs.min? = some x. Delay
           these constraints until the preceding binders are known. *)
        if cmd.scope.auto && not !ascription then begin
          let record id =
            if id<>"_" && not (String.contains id '.') && not (List.mem id ctx)
               && Scope.alternatives ~env cmd.scope exists id=[] then
              equations := (id,!functions,eq)::!equations;
            0 in
          ignore (Parser.reference_rank ~free:true record eq)
        end;
        let rec inspect = function
          | Parser.Field (x,_) -> inspect x
          | Apply _ as t -> scan ctx AnySort t
          | _ -> () in
        if !omitted<>[] then (inspect x; inspect y)
    | Parser.Ref (id,[]) -> bind ctx id expected
    | Optional (ty,_) -> Option.iter (scan ctx AnySort) ty
    | Forall (_,id,t,b) ->
        scan ~receiver:(id,b) ctx AnySort t;
        let saved = !functions in
        scan (domain ctx id t) AnySort b;
        functions := saved
    | Apply _ as term ->
        let head,args = flatten [] term in
        (match head with
         | Ref (id,_) when List.mem id ctx ->
             (* A local m : Type u → Type v constrains the input sort
                of nested terms such as m (Option α). *)
             let rec walk t xs = match t,xs with
               | Parser.Forall (_,_,Parser.Universe l,rest),x::xs ->
                   scan ctx (Fixed (make a (Sort l))) x; walk rest xs
               | _ -> () in
             Option.iter (fun t -> walk t args) (List.assoc_opt id !functions)
         | Ref _ | Field _ ->
             let callee = match head with
               | Ref (id,_) ->
                   (match Option.bind (resolve id) (Env.find env) with
                    | Some d -> Some (d,None)
                    | None -> method_call id)
               | Field (x,part) when !omitted<>[] ->
                   let m = applied_method x part in
                   if m=None then scan ctx AnySort x;
                   m
               | _ -> None in
             (match callee with
              | None -> ()
              | Some (d,self) ->
                  (* Parameters at the same universe in one application
                     share a level, including outParam arguments. *)
                  let levels = Hashtbl.create 4 in
                  let level p = match Hashtbl.find_opt levels p with
                    | Some r -> r
                    | None -> let r = ref Unknown in Hashtbl.add levels p r; r in
                  let ret = result d.ty in
                  Option.iter (fun (target,parent) ->
                    match Constraints.head ret,Constraints.head target with
                    | Const (a,us),Const (b,vs) when a=b && List.length us=List.length vs ->
                        List.iter2 (fun u v -> match u,v with
                          | Level.Param p,Level.Param q -> join (level p) (parent q)
                          | _ -> ()) us vs
                    | _ -> ()) output;
                  (match ret.node,expected with
                   | Sort (Succ (Param p)),Fixed {node=Sort (Succ u);_} ->
                       constrain (level p) u
                   | Sort (Succ (Param p)),Type r -> join (level p) r
                   | Sort (Succ u),Type r when not d.ty.poly || u=Zero -> constrain r u
                   | _ -> ());
                  Option.iter (fun (id,body) ->
                    constrain_methods id body d.name (List.map level d.params)) receiver;
                  let named,args = Parser.arguments args in
                  let earlier = ref [] in
                  (* If an argument has a previously bound type, its
                     declared type shares that parameter's universe. *)
                  let endpoint index t =
                    let rec find k ty = match ty.node with
                      | Pi ({node=Sort (Succ (Param p));_},_) when k=0 ->
                          scan ctx (Type (level p)) t
                      | Pi (_,b) when k>0 -> find (k-1) b
                      | _ -> () in
                    find (List.length !earlier - index - 1) d.ty in
                  let rec visit self ks ty labels named args = match ty.node with
                    | Pi (dom,b) when args<>[] || named<>[] || self<>None ->
                        let k,ks = Env.next_binder ks in
                        let given,labels,named = Parser.next_argument labels named in
                        let next = visit self ks b labels named in
                        (match given,k,args,self with
                         | None,Explicit,_,Some (owner,x) when Constraints.head_name dom=Some owner ->
                             (match x with
                              | Parser.Apply _ -> scan ~output:(dom,level) ctx AnySort x
                              | _ -> ());
                             earlier := Some x::!earlier;
                             visit None ks b labels named args
                         | None,(Implicit|Strict|Instance),_,_ | None,_,[],_ ->
                             earlier := None::!earlier; next args
                         | Some arg,_,rest,_ | None,Explicit,arg::rest,_ ->
                          let dom = match dom.node with
                            | App ({node=Const (("outParam"|"semiOutParam"),_);_},t) -> t
                            | _ -> dom in
                          (match dom.node with
                           | Pi ({node=Sort (Succ (Param p));_},{node=Sort (Succ (Param q));_}) ->
                               (match arg with
                                | Parser.Ref (n,[]) when List.mem n ctx ->
                                    (match List.assoc_opt n !functions with
                                     | Some (Parser.Forall (_,_,Universe (Succ u),Universe (Succ v))) ->
                                         constrain (level p) u; constrain (level q) v
                                     | _ -> ())
                                | Parser.Ref (n,[]) ->
                                    bind ctx n (TypeConstructor (level p,level q));
                                    (match Option.bind (resolve n) (Env.find env) with
                                     | Some {ty={node=Pi ({node=Sort u;_},{node=Sort v;_});_};_}
                                         when Level.equal u v -> join (level q) (level p)
                                     | _ -> ())
                                | Parser.Apply _ -> scan ctx AnySort arg
                                | _ -> ())
                           | Pi ({node=Bound i;_},{node=Sort (Succ (Param q));_}) ->
                               (match List.nth_opt !earlier i,arg with
                                | Some (Some (Parser.Ref (input,[]))),Parser.Ref (n,[]) ->
                                    bind ctx n (Family (input,level q))
                                | _,Parser.Lambda (_,x,_,value) ->
                                    scan (x::ctx) (Type (level q)) value
                                | _ -> ())
                           | Bound i when !omitted<>[] ->
                               (match arg with
                                | Parser.Apply _ -> scan ctx AnySort arg
                                | Parser.Ref (n,[]) -> Option.iter (endpoint i) (List.assoc_opt n !functions)
                                | _ -> ())
                           | Pi ({node=Bound i;_},{node=Bound j;_}) when j>0 ->
                               (* A callback such as f in Option.map f can
                                  constrain both auto-bound endpoint sorts. *)
                               (match arg with
                                | Parser.Apply _ -> scan ctx AnySort arg
                                | Parser.Ref (n,[]) ->
                                    (match List.assoc_opt n !functions with
                                     | Some (Parser.Forall (_,_,input,output)) ->
                                         endpoint i input; endpoint (j-1) output
                                     | _ -> ())
                                | _ -> ())
                           | Pi _ when !omitted <> [] ->
                               (* Named arguments in a partial application can
                                  determine a binder omitted by the caller. *)
                               (match arg with Parser.Apply _ -> scan ctx AnySort arg | _ -> ())
                           | Sort (Succ (Param p)) -> scan ctx (Type (level p)) arg
                           | Sort (Param _) -> scan ctx AnySort arg
                           | Sort (Zero | Succ Zero) -> scan ctx (Fixed dom) arg
                           | _ when dom.loose=0 && not dom.poly -> scan ctx (Fixed dom) arg
                           | _ -> ());
                          earlier := Some arg::!earlier; next rest)
                    | _ -> () in
                  visit self d.binders d.ty d.labels named args;
                  if !omitted<>[] then infer_domains d !earlier)
         | _ -> ())
    | _ -> () in
  let ctx = List.map (fun (name,_,_) -> name) vs in
  (match cmd.ty,cmd.value with
   | Some ty,_ -> scan ctx AnySort ty
   | None,Some value ->
       let rec domains ctx = function
         | Parser.Lambda (_,id,Some ty,b) ->
             scan ctx AnySort ty; domains (domain ctx id ty) b
         | Typed (_,ty) ->
             (* A return ascription can constrain existing binders, e.g.
                IterM m α shares the input universe of m with α. Never
                introduce a new implicit parameter from the body. *)
             ascription := true; scan ctx AnySort ty; ascription := false
         | _ -> () in
       domains ctx value
   | _ -> ());
  (* Leave the remaining domains to Quantifier once earlier binders
     and local instances are available to full elaboration. *)
  List.iter (fun id -> if not (List.mem_assoc id !inferred || List.mem_assoc id !dependent) then
    dependent := (id,Parser.BinderType)::!dependent) !omitted;
  let equations = List.rev !equations in
  if !inferred=[] && !dependent=[] then cmd,vs,equations else
  let us = ref cmd.scope.universes and counter = ref 0 in
  let rec fresh_level () =
    incr counter;
    (* Each declaration can specialize an inferred section universe
       independently, e.g. a later AIG argument requires Type 0. *)
    let p = if cmd.kind="variable" then
        Printf.sprintf "$section_auto_%d_%d" line !counter
      else "u_" ^ string_of_int !counter in
    if List.mem p cmd.params || List.mem p !us then fresh_level ()
    else (us := !us @ [p]; Level.Param p) in
  let type_at r =
    let r = representative r in
    let u = match !r with
      | Known u -> u
      | Unknown -> let u = fresh_level () in r := Known u; u
      | Link _ -> assert false in
    make a (Sort (Succ u)) in
  let explicit = ref !dependent in
  let vs = List.fold_left (fun vs (id,k) ->
    let dom = match !k with
      | AnySort -> make a (Sort (fresh_level ()))
      | Type r -> type_at r
      | TypeConstructor (input,output) ->
          let dom = type_at input in
          make a (Pi (dom,type_at output))
      | Family (input,r) ->
          let v = match List.find_opt (fun (n,_,_) -> n=input) vs with
            | Some (_,_,v) -> v
            | None -> failwith ("cannot infer domain of family " ^ id) in
          make a (Pi (v,type_at r))
      | Fixed dom -> dom in
    if List.mem id !omitted then begin
      match binder_syntax ~bound:(fun _ -> None) dom with
      | Some ty -> explicit := (id,ty)::!explicit; vs
      | None -> failwith ("unsupported implicit binder type for " ^ id)
    end else (id,Implicit,fresh a dom)::vs) vs (List.rev !inferred) in
  let replace id = function
    | (Parser.Hole | Parser.Ref ("_",[])) as t -> Option.value ~default:t (List.assoc_opt id !explicit)
    | t -> t in
  let rec fill = function
    | Parser.Forall (k,id,t,b) -> Parser.Forall (k,id,replace id t,fill b)
    | Parser.Lambda (k,id,Some t,b) -> Parser.Lambda (k,id,Some (replace id t),fill b)
    | t -> t in
  let cmd = if !explicit=[] then cmd else
    {cmd with ty=Option.map fill cmd.ty;value=Option.map fill cmd.value} in
  {cmd with scope={cmd.scope with universes= !us}},vs,equations

(* A type constructor parameter such as m : Type u → Type v determines
   the domain of an undeclared α in m α. Generalize inside each field,
   so unrelated methods of the same class can instantiate α separately. *)
let fields env line (cmd:Parser.command) =
  let open Parser in
  if not cmd.scope.auto then cmd else
  let global id = Scope.resolve ~env cmd.scope (fun n ->
    match Env.find env n with Some d -> d.line < line | _ -> false) id <> None in
  let generalize ctx ty kinds =
    let found = ref [] in
    let rec scan ctx = function
      | Forall (_,id,dom,b) -> scan ctx dom; scan ((id,dom)::ctx) b
      | Apply _ as t ->
          let rec visit args = function
            | Apply (f,x) -> visit (x::args) f
            | Ref (id,[]) ->
                let rec check signature args = match signature,args with
                  | Forall (_,_,(Universe _ as dom),b),Ref (n,[])::xs ->
                      if n<>"_" && not (String.contains n '.') && not (List.mem_assoc n ctx)
                         && not (List.mem_assoc n !found) && not (global n)
                      then found := (n,dom)::!found;
                      check b xs
                  | Forall (_,_,_,b),_::xs -> check b xs
                  | _ -> () in
                Option.iter (fun signature -> check signature args) (List.assoc_opt id ctx)
            | _ -> () in
          visit [] t;
          let rec children = function
            | Apply (f,x) -> children f; scan ctx x
            | _ -> () in
          children t
      | _ -> () in
    scan ctx ty;
    List.fold_left (fun (ty,ks) (n,dom) -> Forall (Env.Explicit,n,dom,ty),Implicit::ks)
      (ty,kinds) !found in
  match cmd.inductives with
  | [{constructors=[ctor,signature];field_binders=_::_ as kinds;_} as t] ->
      let rec loop ctx n syntax kinds = match syntax,kinds with
        | Forall (k,id,dom,b),_ when n>0 ->
            let b,ks = loop ((id,dom)::ctx) (n-1) b kinds in
            Forall (k,id,dom,b),ks
        | Forall (k,id,dom,b),ks::rest ->
            let dom,ks = generalize ctx dom ks in
            let b,rest = loop ((id,dom)::ctx) 0 b rest in
            Forall (k,id,dom,b),ks::rest
        | _ -> syntax,kinds in
      let signature,field_binders = loop [] t.arity signature kinds in
      {cmd with inductives=[{t with constructors=[ctor,signature];field_binders}]}
  | _ -> cmd
