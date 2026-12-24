(* Lean src/kernel/{type_checker,environment,inductive,quot}.cpp.
   Like slean-kernel, check a frozen environment speculatively. Every
   declaration is restricted to its own prefix, even on parallel runs. *)
open Term
open Env

type checker = {
  env : Env.t;
  decl : decl;
  a : arena;
  mutable equation_defs : decl list;
  mutable local_defs : Term.t Ids.t option;
  mutable local_binders : (int * (string list * Env.calling)) list;
  types : Term.t Ids.t;
  checked : Term.t Ids.t;
  reduced : Term.t Ids.t;
  specialized : (string list * Level.t list * Term.t) Ids.t;
  equalities : bool Pairs.t;
  mutable list_prefix : (int * Term.t Dynarray.t * Term.t ref) option;
  mutable rules_visible : bool;
  mutable fuel : int;
  mutable depth_left : int;
  mutable speculation_limit : int;
  (* Executable code for opaque constants. Only the #eval renderer sets
     this. Declaration and proof checking must leave it empty. *)
  ir : (checker -> decl -> Level.t list -> Term.t list -> Term.t option) option;
}

let fail fmt = Printf.ksprintf failwith fmt
exception Defer
exception Recursion_limit

(* Unlike fuel, recursive calls borrow their level. Restore it even
   on a speculative comparison that unwinds and tries another path. *)
let[@inline always] descend c f =
  let left = c.depth_left in
  if left = max_int then f () else begin
    if left = 0 then raise Recursion_limit;
    c.depth_left <- left - 1;
    match f () with
    | result -> c.depth_left <- left; result
    | exception exn -> c.depth_left <- left; raise exn
  end

let tick c =
  c.fuel <- c.fuel - 1;
  if c.fuel < 0 then fail "kernel step budget exhausted";
  if c.fuel < c.speculation_limit then raise Defer

let lookup c name =
  match Env.find c.env name with
  | None -> fail "unknown constant %s" name
  | Some d when d.line < c.decl.line -> d
  | Some d when d.line = c.decl.line ->
      let open Block_visibility in
      if permits ~rules:c.rules_visible (of_decl c.decl.kind) (of_decl d.kind)
      then d else fail "recursive or unavailable constant %s" name
  | Some _ -> fail "forward reference to %s" name

let apply_levels c d us body =
  if List.length us <> List.length d.params then
    fail "incorrect number of universe levels parameters for '%s', #%d expected, #%d provided"
      d.name (List.length d.params) (List.length us);
  if not body.poly || us=[] ||
     List.for_all2 (fun p u -> match u with Level.Param q -> p=q | _ -> false) d.params us
  then body else
  (* Bodies can be shared between declarations with different universe
     binders. Keep just the last specialization per body in this job. *)
  match Ids.find_opt c.specialized body.id with
  | Some (ps,vs,t) when ps=d.params && vs=us -> t
  | _ ->
      let t = specialize c.a d.params us body in
      Ids.replace c.specialized body.id (d.params,us,t);
      t

let memo table k compute =
  match Hashtbl.find_opt table k with
  | Some v -> v
  | None -> let v = compute () in Hashtbl.add table k v; v

let memo_id table k compute =
  match Ids.find_opt table k with
  | Some v -> v
  | None -> let v = compute () in Ids.add table k v; v

let memo_pair table k compute =
  match Pairs.find table k with
  | This v -> v
  | Null -> let v = compute () in Pairs.add table k v; v

let mk c node = make c.a node
let const c name = mk c (Const (name,[]))
let nat c n = mk c (Nat n)
let nat_view c n =
  if Z.equal n Z.zero then const c "Nat.zero"
  else mk c (App (const c "Nat.succ",nat c (Z.pred n)))

(* A literal stands for constructors, which an axiom lacks. *)
let literal_type c name =
  match (lookup c name).kind with
  | Inductive _ -> const c name
  | _ -> fail "a literal needs the inductive type %s" name

let renovated c = c.env.edition = Edition.Lean_4_38
let level_equal c = Edition.level_equal c.env.edition

(* From 4.38 a constructor is checked with the types of its block as
   axioms. *)
let as_axiom c (d : decl) =
  renovated c && d.line = c.decl.line && match c.decl.kind with Constructor _ -> true | _ -> false

(* The constructor of an inductive type whose elements are that
   constructor applied to their projections. *)
let eta_constructor c name =
  let d = lookup c name in
  match d.kind with
  | Inductive {ctors=[ctor];indices;recursive;features;_}
    when Edition.eta features ~constructors:1 ~indices ~recursive && not (as_axiom c d) -> Some ctor
  | _ -> None

let eliminates c name = match (lookup c name).kind with
  | Inductive k -> Edition.eliminates k.features
  | _ -> false

(* The first field of a literal of Lean 4.38. The second field of a
   string, a proof, does not reduce. *)
let literal_field c s i = function
  | Str text when s = "String" && i = 0 -> Some (mk c (Bytes text))
  | Bytes b when s = "ByteArray" && i = 0 ->
      let byte = const c "UInt8" in
      let at name xs = apps c.a (mk c (Const (name,[Level.Zero]))) (byte::xs) in
      let of_nat ch = mk c (App (const c "UInt8.ofNat",nat c (Z.of_int (Char.code ch)))) in
      Some (at "Array.mk" [String.fold_right (fun ch xs -> at "List.cons" [of_nat ch;xs]) b (at "List.nil" [])])
  | _ -> None

let string_view c s =
  let ch = const c "Char" in
  let list op = mk c (Const ("List." ^ op,[Level.Zero])) in
  let rec chars i acc =
    if i = String.length s then acc else
    let u = String.get_utf_8_uchar s i in
    if not (Uchar.utf_decode_is_valid u) then fail "invalid UTF-8";
    let n = nat c (Z.of_int (Uchar.to_int (Uchar.utf_decode_uchar u))) in
    chars (i + Uchar.utf_decode_length u) (mk c (App (const c "Char.ofNat",n)) :: acc)
  in
  let nil = apps c.a (list "nil") [ch] in
  let cons = apps c.a (list "cons") [ch] in
  let xs = List.fold_left (fun xs x -> apps c.a cons [x;xs]) nil (chars 0 []) in
  mk c (App (const c "String.ofList",xs))

let rec has_args n t =
  n=0 || match t.node with App (f,_) -> has_args (n-1) f | _ -> false

(* Consecutive (fun x => body) arg nodes form a telescope even when
   applications alternate with binders. Leave the shared tail untouched
   until all binders have been collected. *)
let rec redex_count n t = match t.node with
  | App ({node=Lam (_,b);_},_) -> redex_count (n+1) b
  | _ -> n

let fold_redexes c e bind =
  let xs = Array.make (redex_count 0 e) e in
  let rec loop i t = match t.node with
    | App ({node=Lam (d,b);_},v) ->
        if i>0 then tick c;
        let open_term = instantiate_prefix c.a xs 0 i in
        xs.(i) <- bind open_term d v;
        loop (i+1) b
    | _ -> instantiate_prefix c.a xs 0 i t in
  loop 0 e

let reduce_beta c h args = match h.node,args with
  | Lam (_, {node=App ({node=Lam _;_},_);_}),v::rest ->
      let body = fold_redexes c (mk c (App (h,v)))
          (fun open_term _ x -> open_term x) in
      beta c.a body rest
  | _ -> beta c.a h args

(* Delay opening when the next layer enters another scope. Small
   bodies still benefit from the ordinary closed-expression cache. *)
let nested_scope e = match e.node with
  | Lam _ | Pi _ | Let _ | App (_, {node=(Lam _|Pi _|Let _);_}) -> true
  | _ -> false

(* Lean checks a run of binders of one kind as a single telescope. *)
let same_telescope outer inner = match outer.node,inner.node with
  | Lam _,Lam _ | Pi _,Pi _ | Let _,Let _ -> true
  | _ -> false

(* Cache a small domain per bound for one decision. The proof of i < n
   starts at i+1 ≤ i+1 and steps up to n. The caller bounds the quadratic
   proof construction and falls back to Lean for larger domains. *)
let finite_domain c n =
  Array.init n (fun i ->
    let num i = nat c (Z.of_int i) in
    let lo = num (i+1) in
    let proof = ref (apps c.a (const c "Nat.le.refl") [lo]) in
    for j = i+1 to n-1 do
      tick c;
      proof := apps c.a (const c "Nat.le.step") [lo;num j;!proof]
    done;
    apps c.a (const c "Fin.mk") [num n;num i;!proof])

(* Reducing the next head continues the same normalization. Only
   requests for a subterm, such as a recursor major, nest it. *)
let rec whnf c e = descend c (fun () -> whnf_here c e)

and whnf_here c e =
  match e.node with
  | Pi _ | Lam _ | Sort _ | Nat _ | Str _ | Bound _ -> e
  | Local _ when c.local_defs=None -> e
  | _ -> memo_id c.reduced e.id (fun () -> reduce_head c e (whnf_here c))

(* Recognize iteration by function squaring. A fresh variable lets us
   verify that the base function reduces to successors of its argument,
   without assuming anything about overloaded operations. *)
and squared_translation c args =
  match args with
  | [motive;base;step;count;arg] ->
      let is_nat t = match t.node with Const ("Nat",[]) -> true | _ -> false in
      let nat_function = match motive.node with
        | Lam (n,{node=Pi (a,b);_}) -> is_nat n && is_nat a && is_nat b
        | _ -> false in
      let square = match step.node with
        | Lam (_,{node=Lam (_,{node=Lam (_,body);_});_}) ->
            (match body.node with
             | App ({node=Bound 1;_},{node=App ({node=Bound 1;_},{node=Bound 0;_});_}) -> true
             | _ -> false)
        | _ -> false in
      if not (nat_function && square) then None else
      let x = fresh c.a (const c "Nat") in
      let rec distance k t =
        let v = whnf c t in
        if v == x then Some k else match v.node with
        | App ({node=Const ("Nat.succ",[]);_},prev) when k < 32 ->
            distance (k+1) prev
        | _ -> None
      in
      (match (whnf c count).node with
       | Nat n when Z.sign n >= 0 && Z.compare n (Z.of_int Natural.max_bits) < 0 ->
           (match distance 0 (beta c.a base [x]) with
            | None -> None
            | Some k ->
                (match (whnf c arg).node with
                 | Nat a -> Some (nat c (Kernel_nat.add a (Z.shift_left (Z.of_int k) (Z.to_int n))))
                 | _ -> None))
       | _ -> None)
  | _ -> None

(* Evaluate only the decision bit of a pinned chain of finite universal
   quantifiers ending in the standard Fin equality. Keep the actual
   decision lambdas, including all user operations, in the computation. *)
and finite_decision c decision =
  let rec supported d =
    match spine d with
    | {node=Const ("Nat.decidableForallFin",[]);_},[_;_;{node=Lam (_,body);_}] ->
        supported body
    | {node=Const ("instDecidableEqFin",[]);_},[_;_;_] -> true
    | _ -> false in
  match (fst (spine decision)).node with
  | Const ("Nat.decidableForallFin",[]) when supported decision ->
      List.iter (fun name -> ignore (lookup c name))
        ["Nat.decidableForallFin";"instDecidableEqFin";"Nat.le.refl";"Nat.le.step";"Fin.mk"];
      let domains = Hashtbl.create 4 in
      let domain n = memo domains n (fun () -> finite_domain c n) in
      let value x = (whnf c (mk c (Proj ("Fin",0,x)))).node in
      let rec evaluate d =
        tick c;
        match spine d with
        | {node=Const ("Nat.decidableForallFin",[]);_},[bound;_;pred] ->
            (match (whnf c bound).node with
             | Nat n when Z.sign n >= 0 && Z.compare n (Z.of_int 128) <= 0 ->
                 let xs = domain (Z.to_int n) in
                 let rec loop i =
                   if i = Array.length xs then Some true else
                   match evaluate (beta c.a pred [xs.(i)]) with
                   | Some true -> loop (i+1)
                   | result -> result
                 in loop 0
             | _ -> None)
        | {node=Const ("instDecidableEqFin",[]);_},[_;x;y] ->
            (match value x,value y with
             | Nat a,Nat b -> Some (Z.equal a b)
             | _ -> None)
        | _ -> None in
      evaluate decision
  | _ -> None

(* Conversion can stop immediately after a recursor selects a branch.
   Only full weak head reductions may populate c.reduced. *)
and reduce_head c e finish =
      tick c;
      let h,args = spine e in
      let resume head rest = finish (beta c.a head rest) in
      match h.node,args with
      | Local _,_ ->
          (match Option.bind c.local_defs (fun defs -> Ids.find_opt defs h.id) with
           | Some value -> resume value args
           | None -> e)
      | Let (_,v,b,_),_ -> resume (inst c.a b v) args
      | Lam _,_::_ -> finish (reduce_beta c h args)
      | Proj (s,i,x),_ ->
          let bit = if s = "Decidable" && i = 0 && args = [] then finite_decision c x else None in
          (match bit with
           | Some b -> const c (if b then "Bool.true" else "Bool.false")
           | None ->
               let v = whnf c x in
               let field = if renovated c then literal_field c s i v.node else None in
               if Option.is_some field then resume (Option.get field) args else
               let v = match v.node with
                 | Str s when not (renovated c) -> whnf c (string_view c s) | _ -> v in
               let ctor,fields = spine v in
               (match ctor.node with
                | Const (name,_) ->
                    (match (lookup c name).kind with
                     | Constructor k when k.parent = s && i < k.fields ->
                         resume (List.nth fields (k.params+i)) args
                     | _ -> e)
                | _ -> e))
      | Const (name,us),_ ->
          let d = lookup c name in
          let unfold () =
            let compiled = match c.ir,d.kind with
              | Some run,(Definition _ | Opaque _) when args<>[] -> run c d us args
              | _ -> None in
            match compiled,d.kind with
            | Some value,_ -> value
            | None,Definition (_,body) -> resume (apply_levels c d us body) args
            | None,_ -> e
          in
          (match d.kind with
           | Recursor {rules=[];_} when renovated c -> e
           | Recursor r when List.length args > r.prefix + r.indices ->
               (match (if name = "Nat.rec" then squared_translation c args else None) with
                | Some value -> finish value
                | None ->
               let major_pos = r.prefix + r.indices in
               let major = List.nth args major_pos in
               (* Lean 4.36 reduces a structure before eta expansion, so
                  queries see the actual fields of a reducible constructor.
                  Conversion can project directly from the original major.
                  K reduction has its own test before reduction below. *)
               let major = match c.a.syntax,r.rules with
                 | Some _,[_] when not r.k && r.indices = 0 -> whnf c major
                 | _ -> major in
               let constructor v =
                 let h,fields = spine v in
                 match h.node with
                 | Const (name,_) -> List.find_opt (fun r -> r.ctor = name) r.rules,fields
                 | _ -> None,fields
               in
               let rule,fields = constructor major in
               let rule,fields = match rule,r.rules with
                 | None,[rule] when r.indices = 0 ->
                     (match (lookup c rule.ctor).kind with
                      | Constructor k ->
                          let ind = lookup c k.parent in
                          (match eta_constructor c k.parent with
                           | Some _ ->
                               let ty = whnf c (infer c false major) in
                               let head,_ = spine ty in
                               (match head.node with
                                | Const (s,_) when s = k.parent &&
                                    (List.length us > List.length ind.params || not (is_prop c ty)) ->
                                    Some rule,List.init rule.fields (fun i -> mk c (Proj (s,i,major)))
                                | _ -> None,fields)
                           | _ -> None,fields)
                      | _ -> None,fields)
                 | _ -> rule,fields
               in
               let rule = match rule,r.rules with
                 | None,[rule] when r.k && rule.fields = 0 ->
                     (* K reduction needs the indices to match the unique
                        constructor's result, even when the proof is stuck. *)
                     let ty = whnf c (infer c false major) in
                     let th,ts = spine ty in
                     (match th.node with
                      | Const (_,levels) ->
                          let intro = apps c.a (mk c (Const (rule.ctor,levels)))
                                        (List.take r.params ts) in
                          if defeq c (infer c false intro) ty then Some rule else None
                      | _ -> None)
                 | _ -> rule
               in
               let rule,fields = match rule with
                 | Some _ -> rule,fields
                 | None ->
                     (* Lean 4.37's kernel does not reduce a proof here. *)
                     let proof = c.a.syntax = None && is_prop c (infer c false major) in
                     let v = if proof then major else whnf c major in
                     constructor (match v.node with
                       | Nat n -> nat_view c n
                       | Str s when not (renovated c) -> whnf c (string_view c s)
                       | _ -> v)
               in
               let rule = match rule with
                 | Some r when renovated c ->
                     (match (lookup c r.ctor).kind with
                      | Constructor k when eliminates c k.parent -> rule
                      | _ -> None)
                 | _ -> rule in
               (match rule with
                | None -> e
                | Some rule ->
                    let rhs = apply_levels c d us rule.rhs in
                    let data = List.drop (List.length fields - rule.fields) fields in
                    resume rhs (List.take r.prefix args @ data @ List.drop (major_pos+1) args)))
           | Quotient when name = "Quot.lift" || name = "Quot.ind" ->
               let pos = if name = "Quot.lift" then 5 else 4 in
               if List.length args <= pos then e else
               let ctor,xs = spine (whnf c (List.nth args pos)) in
               (match ctor.node,xs with
                | Const ("Quot.mk",_),[_;_;x] -> resume (List.nth args 3) (x::List.drop (pos+1) args)
                | _ -> e)
           | _ ->
               let index xs i found =
                 (* The pinned equations select a field only on a concrete
                    cons prefix. Leave panic and stuck cases to Lean. *)
                 let select n =
                   (* Index only the demanded prefix of the last table.
                      Detach while reducing tails, which can themselves
                      perform lookups. Never allocate from the index. *)
                   let cells,next = match c.list_prefix with
                     | Some (id,cells,next) when id = xs.id -> cells,next
                     | _ -> Dynarray.create (),ref xs
                   in
                   c.list_prefix <- None;
                   let rec extend () =
                     if Dynarray.length cells > n then Some (Dynarray.get cells n)
                     else match spine (whnf c !next) with
                       | {node=Const ("List.cons",_);_},[_;x;tail] ->
                           tick c;
                           Dynarray.add_last cells x;
                           next := tail;
                           extend ()
                       | _ -> None
                   in
                   let result = extend () in
                   c.list_prefix <- Some (xs.id,cells,next);
                   match result with Some x -> found x | None -> unfold ()
                 in
                 (match (whnf c i).node with
                  | Nat n when Z.fits_int n && Z.sign n >= 0 -> select (Z.to_int n)
                  | _ -> unfold ())
               in
               (match name,args with
                | "Ord.compare",[{node=Const ("Nat",[]);_};{node=Const ("instOrdNat",[]);_};x;y] ->
                    ignore (lookup c "instOrdNat");
                    (match (whnf c x).node with
                     | Nat a ->
                         (match (whnf c y).node with
                          | Nat b ->
                              let k = Z.compare a b in
                              const c (if k < 0 then "Ordering.lt" else if k > 0 then "Ordering.gt" else "Ordering.eq")
                          | _ -> unfold ())
                     | _ -> unfold ())
                | "Ordering.then",[x;y] ->
                    let v = whnf c x in
                    (match v.node with
                     | Const ("Ordering.eq",[]) -> finish y
                     | Const (("Ordering.lt"|"Ordering.gt"),[]) -> v
                     | _ -> unfold ())
                | "cond",_::guard::yes::no::rest ->
                    (match (whnf c guard).node with
                     | Const ("Bool.true",[]) -> resume yes rest
                     | Const ("Bool.false",[]) -> resume no rest
                     | _ -> unfold ())
                | "ite",_::_::decision::yes::no::rest ->
                    (match (whnf c (mk c (Proj ("Decidable",0,decision)))).node with
                     | Const ("Bool.true",[]) -> resume yes rest
                     | Const ("Bool.false",[]) -> resume no rest
                     | _ -> unfold ())
                | "List.getD",_::xs::i::_::rest -> index xs i (fun x -> resume x rest)
                | "List.get!Internal",_::_::xs::i::rest -> index xs i (fun x -> resume x rest)
                | "List.get?Internal",[ty;xs;i] ->
                    index xs i (fun x -> resume (mk c (Const ("Option.some",us))) [ty;x])
                | "List.get",_::xs::fin::rest ->
                    (match spine (whnf c fin) with
                     | {node=Const ("Fin.mk",_);_},[_;i;_] -> index xs i (fun x -> resume x rest)
                     | _ -> unfold ())
                (* Count only an exposed, complete spine. Preserve the
                   original equations when a tail or index is stuck. *)
                | "List.length",[_;xs] ->
                    let rec count n xs =
                      match spine (whnf c xs) with
                      | {node=Const ("List.nil",_);_},[_] -> nat c (Z.of_int n)
                      | {node=Const ("List.cons",_);_},[_;_;tail] ->
                          tick c;
                          count (n+1) tail
                      | _ -> unfold ()
                    in count 0 xs
                | "List.set",[ty;xs;i;value] ->
                    (match spine (whnf c xs) with
                     | {node=Const ("List.nil",_);_},[_] -> finish xs
                     | ({node=Const ("List.cons",_);_} as cons),[_;x;tail] ->
                         (match (whnf c i).node with
                          | Nat n when Z.equal n Z.zero -> resume cons [ty;value;tail]
                          | Nat n when Z.sign n > 0 ->
                              let rest = apps c.a h [ty;tail;nat c (Z.pred n);value] in
                              resume cons [ty;x;rest]
                          | _ -> unfold ())
                     | _ -> unfold ())
                | "List.concat",[ty;xs;last] ->
                    let cons x tail = resume (mk c (Const ("List.cons",us))) [ty;x;tail] in
                    (match spine (whnf c xs) with
                     | {node=Const ("List.nil",_);_},[_] -> cons last xs
                     | {node=Const ("List.cons",_);_},[_;x;tail] ->
                         cons x (apps c.a h [ty;tail;last])
                     | _ -> unfold ())
                | "Nat.zero",[] -> nat c Z.zero
                | "Nat.succ",[x] ->
                    (match (whnf c x).node with Nat n -> nat c (Kernel_nat.succ n) | _ -> e)
                | "ByteArray.size",[x] when renovated c ->
                    (match (whnf c x).node with
                     | Bytes b -> nat c (Z.of_int (String.length b))
                     | _ -> unfold ())
                | "ByteArray.getAsNat!",[x;y] when renovated c ->
                    (match (whnf c x).node with
                     | Bytes b ->
                         (match (whnf c y).node with
                          | Nat i when Z.lt i (Z.of_int (String.length b)) ->
                              nat c (Z.of_int (Char.code b.[Z.to_int i]))
                          | Nat _ -> nat c Z.zero
                          | _ -> unfold ())
                     | _ -> unfold ())
                | _,[x;y] when String.starts_with ~prefix:"Nat." name ->
                    (match Primitive.binary name with
                     | None -> unfold ()
                     | Some (_,op) ->
                         match (whnf c x).node with
                         | Nat m ->
                             (match (whnf c y).node with
                              | Nat n ->
                                  (match op with
                                   | Primitive.Number f -> nat c (f m n)
                                   | Predicate f -> const c (if f m n then "Bool.true" else "Bool.false"))
                              | _ -> unfold ())
                         | _ when name = "Nat.add" ->
                             (* Expose one constructor of a symbolic sum.
                                Unfolding the recursor behind every successor
                                forces the entire offset just to see its head. *)
                             (match (whnf c y).node with
                              | Nat n when Z.equal n Z.zero -> whnf c x
                              | Nat n when Z.sign n > 0 ->
                                  let tail = apps c.a h [x;nat c (Z.pred n)] in
                                  mk c (App (const c "Nat.succ",tail))
                              | _ -> unfold ())
                         | _ -> unfold ())
                | _ -> unfold ()))
      | _ -> e

and sort c ty =
  match (whnf c ty).node with
  | Sort u -> u
  | _ -> fail "expected a sort, found %s" (show ty)

and pi c ty =
  match (whnf c ty).node with
  | Pi (d,b) -> d,b
  | _ -> fail "expected a function type, found %s" (show ty)

and infer c check e = descend c (fun () -> infer_here c check e)

and infer_here c check e =
  memo_id (if check then c.checked else c.types) e.id (fun () ->
    tick c;
    let visit = infer c check in
    let validate u = if check then Level.validate c.decl.params u in
    match e.node with
    | Bound i -> fail "loose bound variable %d" i
    | Local _ -> local_type e
    | Sort u -> validate u; mk c (Sort (Succ u))
    | Const (name,us) ->
        List.iter validate us;
        let d = lookup c name in
        apply_levels c d us d.ty
    | Nat n -> ignore (Kernel_nat.literal n); literal_type c "Nat"
    | Str s ->
        if check && not (String.is_valid_utf_8 s) then fail "invalid UTF-8 in string literal";
        literal_type c "String"
    | Bytes _ -> literal_type c "ByteArray"
    | App ({node=Lam (_, {node=App ({node=Lam _;_},_);_});_},_) ->
        (* A lambda must type-check for an arbitrary input. Open with
           fresh locals, never the actual arguments, then discharge
           dependencies in the inferred result from inside out. *)
        let bindings = ref [] in
        let body = fold_redexes c e (fun open_term d v ->
          tick c;
          let d = open_term d and v = open_term v in
          if check then (ignore (sort c (visit d)); expect c v d);
          let x = fresh c.a d in
          bindings := (x,v)::!bindings;
          x) in
        List.fold_left (fun ty (x,v) ->
          if ty.top < x.top then ty else inst c.a (abstract c.a x ty) v)
          (visit body) !bindings
    | App (f,x) when has_args 3 f && not (Ids.mem (if check then c.checked else c.types) f.id) ->
        (* A large recursor can have hundreds of minor premises.
           Check arguments in order but instantiate only the next
           domain. Resume at a cached prefix or an exposed definition. *)
        let cache = if check then c.checked else c.types in
        let rec collect args f = match f.node with
          | App (g,y) when not (Ids.mem cache f.id) ->
              tick c; collect (y::args) g
          | _ -> visit f,Array.of_list args in
        let ty,args = collect [x] f in
        let rec apply base i ty =
          if i=Array.length args then instantiate_prefix c.a args base i ty else
          let base,d,b = match ty.node with
            | Pi (dom,b) ->
                let dom = if check then instantiate_prefix c.a args base i dom else dom in
                base,dom,b
            | _ ->
                let dom,b = pi c (instantiate_prefix c.a args base i ty) in
                i,dom,b in
          if check then expect c args.(i) d;
          apply base (i+1) b in
        apply 0 0 ty
    | App (f,x) ->
        let d,b = pi c (visit f) in
        if check then expect c x d;
        inst c.a b x
    | Pi (d,b) ->
        let u = sort c (visit d) in
        let v = sort c (infer_body c check e (fresh c.a d) b) in
        mk c (Sort (Level.imax u v))
    | Lam (d,b) ->
        if check then ignore (sort c (visit d));
        let x = fresh c.a d in
        let result = infer_body c check e x b in
        rebind c.a e (Pi (d,abstract c.a x result))
    | Let (d,v,b,_) ->
        if check then (ignore (sort c (visit d)); expect c v d);
        infer_body c check e v b
    | Proj (s,i,x) ->
        let ty = whnf c (visit x) in
        let h,args = spine ty in
        (* The structure name in a projection is a constraint on the
           major's type. A mismatch is an invalid projection even when
           there is no constant with the requested name. *)
        let us = match h.node with
          | Const (name,us) when name = s -> us
          | _ -> fail "invalid projection %s.%d" s i in
        let ind = lookup c s in
        (match ind.kind with
         | Inductive {ctors=[ctor]; params; indices; features; _}
           when List.length args = params + indices && not (as_axiom c ind) &&
                (match features with Declared f -> f.projections | Reflexive _ -> true) ->
             let d = lookup c ctor in
             (match d.kind with
              | Constructor k when i >= 0 && i < k.fields -> ()
              | _ -> fail "invalid projection %s.%d" s i);
             (* From 4.38 the type's declaration has settled this. *)
             let prop = not (renovated c) && Level.zero (sort c (infer c false ty)) in
             let rec field j ty =
               let dom,b = pi c ty in
               (* An independent preceding field needs no projection.
                  A dependent one must itself be legal to extract. *)
               if j < i && b.loose = 0 then field (j+1) b else begin
                 if prop && not (is_prop c dom) then fail "data projection out of Prop";
                 if j = i then dom
                 else field (j+1) (inst c.a b (mk c (Proj (s,j,x))))
               end
             in
             let ty = List.fold_left (fun ty arg ->
               let _,b = pi c ty in inst c.a b arg) (apply_levels c d us d.ty) (List.take params args) in
             field 0 ty
         | _ -> fail "invalid projection %s.%d" s i))

(* Infer under a stack of closed substitutions. An application whose
   codomain ignores its operand only needs the operand's type. Avoid
   constructing that operand with all enclosing substitutions applied.
   Each cache belongs to exactly one scope, even for sibling binders at
   the same depth. Neither open syntax nor its ids enter c.checked. *)
and infer_body c check binder x body =
  let closed binder body =
    if same_telescope binder body then infer_here c check body else infer c check body in
  if body.loose=0 || not (nested_scope body) then closed binder (inst c.a body x)
  else
  let stack = ref (Array.make 8 x) in
  let rec scope depth binder value body =
    if depth = Array.length !stack then stack := Array.append !stack !stack;
    (!stack).(depth) <- value;
    let n = depth+1 in
    let cache = Ids.create 8 in
    let close e = instantiate_prefix c.a !stack 0 n e in
    let rec visit e =
      if e.loose=0 then infer c check e else descend c (fun () -> visit_open e)
    and visit_open e =
      memo_id cache e.id (fun () ->
        tick c;
        match e.node with
        | Bound i when i<n -> infer_here c check (!stack).(n-1-i)
        | App (f,arg) ->
            let dom,b = pi c (visit f) in
            if b.loose<>0 then begin
              (* A dependent result needs the closed operand anyway.
                 Check it through the ordinary shared cache as well. *)
              let arg = close arg in
              if check then expect c arg dom;
              inst c.a b arg
            end else begin
              if check then begin
                let actual = visit arg in
                if not (defeq c actual dom) then
                  report_mismatch (close arg) actual dom
              end;
              b
            end
        | Lam (d,b) ->
            let d = close d in
            if check then ignore (sort c (infer c true d));
            let local = fresh c.a d in
            let result = scope n e local b in
            rebind c.a e (Pi (d,abstract c.a local result))
        | Pi (d,b) ->
            let d = close d in
            let u = sort c (infer c check d) in
            let v = sort c (scope n e (fresh c.a d) b) in
            mk c (Sort (Level.imax u v))
        | Let (d,v,b,_) ->
            let v = close v in
            if check then begin
              let d = close d in
              ignore (sort c (infer c true d)); expect c v d
            end;
            scope n e v b
        | _ -> infer_here c check (close e))
    in
    (* Once the binder chain ends, close the remaining term once. This
       restores sharing with the rest of the declaration, including
       proof types that refer back to a previously visited program. *)
    if body.loose=0 || not (nested_scope body) then closed binder (close body)
    else if same_telescope binder body then visit_open body else visit body
  in scope 0 binder x body

and mismatch c e target =
  let actual = infer c true e in
  if defeq c actual target then None else Some actual

and expect c e target =
  match mismatch c e target with
  | None -> ()
  | Some actual -> report_mismatch e actual target

and report_mismatch e actual target =
  fail "type mismatch for %s\n  inferred %s\n  expected %s"
    (show e) (show actual) (show target)

and is_prop c ty =
  match (whnf c (infer c false ty)).node with
  | Sort u -> level_equal c u Zero
  | _ -> false

and defeq c a b = descend c (fun () -> defeq_here c a b)

and defeq_here c a b =
  a == b ||
  memo_pair c.equalities #(a.id,b.id) (fun () ->
    tick c;
    let eq = defeq c in
    let congruent a b =
      let f,xs = spine a and g,ys = spine b in
      let heads = f.node == g.node || match f.node,g.node with
        | Const (s,us),Const (t,vs) -> s = t && List.equal (level_equal c) us vs
        | Proj (s,i,x),Proj (t,j,y) -> s = t && i = j && eq x y
        | _ -> false
      in
      (* The final argument selects the branch. A mismatch there can
         spare us comparing two entire suspended loop bodies. *)
      heads && (match f.node,xs,ys with
        | Const ("Bool.rec",_),[m;a;b;x],[n;d;e;y] ->
            eq x y && eq m n && eq a d && eq b e
        | _ -> List.equal eq xs ys)
    in
    (* Lean 4.37 also applies eta to a constructor short of arguments:
       both sides take fresh locals for the rest of its type, which is
       syntactically a telescope ending in the structure. *)
    let eta_struct a b =
      let h,args = spine a in
      match h.node with
      | Const (name,_) ->
          (match (lookup c name).kind with
           | Constructor k when List.length args <= k.params + k.fields ->
               (match eta_constructor c k.parent with
                | Some _ ->
                    let ta = infer c false a in
                    eq ta (infer c false b) &&
                    let rec saturate a b ty = match ty.node with
                      | Pi (d,body) ->
                          let x = fresh c.a d in
                          saturate (mk c (App (a,x))) (mk c (App (b,x))) (inst c.a body x)
                      | _ -> a,b in
                    let a,b = saturate a b ta in
                    let _,args = spine a in
                    List.length args = k.params + k.fields &&
                    List.for_all Fun.id (List.mapi (fun i arg ->
                      eq arg (mk c (Proj (k.parent,i,b)))) (List.drop k.params args))
                | _ -> false)
           | _ -> false)
      | _ -> false
    in
    (* Stop unfolding as soon as the heads agree. In particular comparing
       an abstraction with its definition should not compute either side
       of an expensive arithmetic certificate. *)
    let rec step t =
      let h,args = spine t in
      match h.node with
      | Lam _ when args <> [] -> Some (max_int,fun () -> reduce_beta c h args)
      | Let (_,x,b,_) -> Some (max_int,fun () -> beta c.a (inst c.a b x) args)
      | Proj (s,i,x) ->
          let ctor,fields = spine x in
          let expose () = Option.map (fun (_,f) ->
            max_int,fun () -> apps c.a (mk c (Proj (s,i,f ()))) args) (step x)
          in
          (match ctor.node with
           | Const (name,_) ->
               (match (lookup c name).kind with
                | Constructor k when k.parent = s && i < k.fields ->
                    Some (max_int,fun () -> beta c.a (List.nth fields (k.params+i)) args)
                | _ -> expose ())
           | _ -> expose ())
      (* Keep primitive arithmetic intact for congruence. Ordinary
         definitions in Nat can expose the same operation on both sides. *)
      | Const (name,us) when not (String.starts_with ~prefix:"Nat." name)
                             || Option.is_none (Primitive.binary name) ->
          let d = lookup c name in
          (match d.kind with
           | Definition (rank,body) ->
               let rank = match name with "ite" | "dite" -> max_int | _ -> rank in
               Some (rank,fun () -> beta c.a (apply_levels c d us body) args)
           | Recursor r when List.length args > r.prefix + r.indices ->
               (* An arbitrary major may itself be a large recursive
                  program. Only inspect exposed constructors or decide
                  a conditional here. Normal reduction handles the rest. *)
               let major = List.nth args (r.prefix + r.indices) in
               let ready = match (fst (spine major)).node with
                 | Const (s,_) -> List.exists (fun rule -> rule.ctor = s) r.rules
                 | _ -> false in
               if ready || name = "Bool.rec" then
                 let result = descend c (fun () -> reduce_head c t Fun.id) in
                 if result == t then None else Some (max_int,fun () -> result)
               else None
           | _ -> None)
      | _ -> None
    in
    (* If unfolding one definition exposes the other head, compare its
       arguments before reducing both sides (e.g. Int.bmod versus ite).
       The body scan only selects a strategy. Check the actual instantiated
       application, including dictionaries and the branches of the ite. *)
    let rec zeta n t = match t.node with
      | Let (_,v,b,_) when n > 0 -> zeta (n-1) (inst c.a b v)
      | _ -> t in
    let expose t target =
      match (fst (spine t)).node,(fst (spine target)).node with
      | Const (name,_),Const (goal,_) when name <> goal ->
          (match (lookup c name).kind with
           | Definition (_,body) ->
               let rec head t = match t.node with
                 | Lam (_,b) | Let (_,_,b,_) -> head b
                 | App (f,_) -> head f
                 | Const (n,_) -> n = goal
                 | _ -> false in
               head body && (match step t with
                 | Some (_,f) -> congruent (zeta 8 (f ())) target
                 | None -> false)
           | _ -> false)
      | _ -> false in
    let rec align n x y =
      if n = 0 then false else
      (* Recursor steps already charge reduce_head. The local depth
         limit also bounds chains of plain delta/projection steps. *)
      let continue x y = congruent x y || align (n-1) x y in
      match step x,step y with
      | None,None -> false
      | Some (_,f),None -> continue (f ()) y
      | None,Some (_,g) -> continue x (g ())
      | Some (i,f),Some (j,g) ->
          if i > j then continue (f ()) y
          else if i < j then continue x (g ())
          else continue (f ()) (g ())
    in
    (* A speculative congruence can expose an argument ignored by both
       functions. Bound its cost, then fall back to normal reduction. *)
    let attempt fallback f =
      if c.speculation_limit >= 0 then f () else begin
        c.speculation_limit <- max 0 (c.fuel - 2048);
        match f () with
        | result -> c.speculation_limit <- -1; result
        | exception Defer -> c.speculation_limit <- -1; fallback
        | exception exn -> c.speculation_limit <- -1; raise exn
      end
    in
    let rec projects t = match t.node with
      | Lam (_,b) -> projects b
      | Proj _ -> true
      | _ -> false in
    let eliminator t = match (fst (spine t)).node with
      | Proj _ | Const (("Bool.and"|"Bool.or"),_) -> true
      | Const (name,_) ->
          (match (lookup c name).kind with
           | Definition (_,body) -> projects body
           | _ -> false)
      | _ -> false in
    (* Nat.add recurses on its right operand. Thus (x + n) + m
       reduces to n+m successors of x for literal n,m, even when x
       would be expensive to normalize. Unfold overloaded methods
       through their actual dictionaries before using this rule. *)
    let arithmetic t = match (fst (spine t)).node with
      | Const (("Nat.add"|"Add.add"|"HAdd.hAdd"|"Nat.succ"),_) -> true
      | _ -> false in
    let rec offset depth base t total =
      if depth=0 then base,total else
      let next x n =
        let n = Natural.add total n in
        if arithmetic x then offset (depth-1) x x n else x,n in
      match t.node with
      | App ({node=App ({node=Const ("Nat.add",[]);_},x);_},y) ->
          ignore (lookup c "Nat.add");
          (* With a literal on the left, ordinary congruence can
             compare the tails without evaluating either one. *)
          (match (fst (spine x)).node with
           | Nat _ | Const (("OfNat.ofNat"|"Nat.zero"),_) -> base,total
           | _ -> match (whnf c y).node with Nat n -> next x n | _ -> base,total)
      | App ({node=Const ("Nat.succ",[]);_},x) ->
          ignore (lookup c "Nat.succ"); next x Z.one
      | _ ->
          match step t with
          | None -> base,total
          | Some (_,unfold) -> offset (depth-1) base (unfold ()) total in
    let offsets () =
      let x,n = offset 32 a a Z.zero in
      let y,m = offset 32 b b Z.zero in
      if x != a && y != b && (x == y || same x y) then Some (Z.equal n m)
      else None in
    (* Compare symbolic sums and products before offset extraction can
       force a large Nat.rec. No instance laws are assumed. *)
    let methods_match = match (fst (spine a)).node,(fst (spine b)).node with
      | Const (("HAdd.hAdd"|"HSub.hSub"|"HMul.hMul") as x,_),Const (y,_) -> x = y
      | _ -> false in
    methods_match && congruent a b ||
    (match a.node,b.node with
     | Let _,_ | _,Let _ -> eq (zeta 8 a) (zeta 8 b)
     | _ -> expose a b || expose b a) ||
    let result = match a.node,b.node with
      | (App _|Proj _),(App _|Proj _) when arithmetic a || arithmetic b -> attempt None offsets
      | _ -> None in
    match result with
    | Some answer -> answer
    | None ->
    (if eliminator a || eliminator b then attempt false (fun () -> congruent a b)
     else congruent a b) || attempt false (fun () -> align 32 a b) ||
    (* Proof irrelevance decides, as in Lean's is_def_eq_proof_irrel:
       two proofs are equal exactly when their propositions are. Other
       rules must not continue with proofs of different propositions:
       eta could apply one to the binders of the other, an ill-typed
       term. A lambda can be a proof; a sort, a Pi or a literal cannot. *)
    match (match a.node with
      | Sort _ | Pi _ | Nat _ | Str _ | Bytes _ -> None
      | _ ->
          let ty = infer c false a in
          if is_prop c ty then Some (eq ty (infer c false b)) else None) with
    | Some answer -> answer
    | None ->
    let a' = whnf c a and b' = whnf c b in
    a' == b' || ((a != a' || b != b') && congruent a' b') ||
    match a'.node,b'.node with
    | Sort u,Sort v -> level_equal c u v
    | Nat m,Nat n -> Z.equal m n
    | Str s,Str t | Bytes s,Bytes t -> String.equal s t
    | Str s,_ when not (renovated c) -> eq (string_view c s) b'
    | _,Str s when not (renovated c) -> eq a' (string_view c s)
    | Pi (d,p),Pi (e,q) | Lam (d,p),Lam (e,q) ->
        eq d e && (let x = fresh c.a d in eq (inst c.a p x) (inst c.a q x))
    | Lam (d,p),_ ->
        let x = fresh c.a d in eq (inst c.a p x) (mk c (App (b',x)))
    | _,Lam (d,q) ->
        let x = fresh c.a d in eq (mk c (App (a',x))) (inst c.a q x)
    | _ ->
        let ta = infer c false a in
        eta_struct a' b' || eta_struct b' a' ||
        (renovated c && (eta_recursor c a' b' || eta_recursor c b' a')) ||
        if renovated c then unit_type c ta && eq ta (infer c false b) else
        let th,_ = spine (whnf c ta) in
        match th.node with
        | Const (name,_) ->
            (match Option.map (fun ctor -> (lookup c ctor).kind) (eta_constructor c name) with
             | Some (Constructor {fields=0; _}) -> eq ta (infer c false b)
             | _ -> false)
        | _ -> false)

(* From 4.38 a recursor short of its major premise is applied to
   variables when it computes on any: by K, or by the eta of the major
   premise's type (lean4#12520). *)
and eta_recursor c t s =
  let h,args = spine s in
  match h.node with
  | Const (name,_) ->
      (match (lookup c name).kind with
       | Recursor ({rules=rule::_;_} as r) when List.length args <= r.prefix + r.indices &&
           (r.k || match (lookup c rule.ctor).kind with
             | Constructor k -> Option.is_some (eta_constructor c k.parent)
             | _ -> false) ->
           let ty = infer c false s in
           defeq c (infer c false t) ty &&
           let rec saturate t s ty n =
             if n = 0 then begin
               let reduct = descend c (fun () -> reduce_head c s Fun.id) in
               reduct != s && defeq c t reduct
             end else
               let d,b = pi c ty in
               let x = fresh c.a d in
               saturate (mk c (App (t,x))) (mk c (App (s,x))) (inst c.a b x) (n-1) in
           saturate t s ty (r.prefix + r.indices + 1 - List.length args)
       | _ -> false)
  | _ -> false

(* Whether a type has one element up to conversion (4.38): functions
   into such a type, or a structure with eta whose fields are proofs or
   of such types themselves. *)
and unit_type c ty = descend c (fun () ->
  tick c;
  let ty = whnf c ty in
  match ty.node with
  | Pi (d,b) -> unit_type c (inst c.a b (fresh c.a d))
  | _ ->
      let h,args = spine ty in
      match h.node with
      | Const (name,us) ->
          (match eta_constructor c name with
           | None -> false
           | Some ctor ->
               let d = lookup c ctor in
               let ty = List.fold_left (fun ty x -> let _,b = pi c ty in inst c.a b x)
                 (apply_levels c d us d.ty) args in
               let rec fields ty = match (whnf c ty).node with
                 | Pi (dom,b) ->
                     (is_prop c dom || unit_type c dom) && fields (inst c.a b (fresh c.a dom))
                 | _ -> true in
               fields ty)
      | _ -> false)

let checker ?(depth=max_int) ~fuel env decl =
  { env; decl; list_prefix=None; equation_defs=[]; local_defs=None; local_binders=[]; a = arena ~shared:false;
    fuel; depth_left=depth; rules_visible = false; speculation_limit = -1; ir = None;
    types = Ids.create 32; checked = Ids.create 32; reduced = Ids.create 32;
    specialized = Ids.create 8; equalities = Pairs.create () }
