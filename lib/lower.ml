(* Lower checked terms to a pure, untyped expression IR. The pass
   follows the separation of erasure, dead bindings and application
   lowering in Lean.Compiler.LCNF and slean-compiler. Variables are
   local ids, never source names or de Bruijn indices. *)
open Env
open Term
open Type_checker

module Dependencies = Set.Make(String)

type expr =
  | Erased
  | Var of int
  | Global of string
  | Number of Z.t
  | Text of string
  | Lambda of int * expr
  | Bind of int * expr * expr
  | Call of expr * expr list
  | Field of string * int * expr
  | Branch of expr * expr * expr

type body =
  | Code of expr
  | Build of int * int
  | Eliminate of { prefix : int; indices : int; cases : (string * int * expr) list;
                   proof : int option list option }
  | Primitive of string * int

type func = { decl : decl; body : body; deps : Dependencies.t }

(* The code generator selects fixed runtime identifiers from this table.
   Opaque externs execute only in compiled code, never in conversion. *)
let compiled_only d = match d.kind,d.name with
  | Opaque _,"String.Internal.length" -> Some ("internal_length",1)
  | Opaque _,"String.Internal.append" | Definition _,"String.append" -> Some ("internal_append",2)
  | Definition _,"Lean.Name.hash" -> Some ("name_hash",1)
  | Definition _,"Lean.Name.beq" -> Some ("name_beq",2)
  | Definition _,("instDecidableEqString"|"String.decEq") -> Some ("string_dec_eq",2)
  | Definition _,"instDecidableEqChar" -> Some ("char_dec_eq",2)
  | Definition _,"Char.toNat" -> Some ("char_to_nat",1)
  | Definition _,"Char.ofNat" -> Some ("char_of_nat",1)
  | Definition _,"Nat.repr" -> Some ("repr_nat",1)
  | Definition _,"Std.Format.pretty" -> Some ("pretty",4)
  | Opaque _,"mixHash" -> Some ("mix_hash",2)
  | Opaque _,"String.hash" -> Some ("string_hash",1)
  | Constructor _,"Array.mk"
  | Definition _,"List.toArray" -> Some ("list_to_array",2)
  | Definition _,"Array.size" -> Some ("array_size",2)
  | Definition _,"Array.getInternal" -> Some ("array_get",4)
  | Definition _,"Array.get!Internal" -> Some ("array_get_bang",4)
  | Definition _,"Array.push" -> Some ("array_push",3)
  | Definition _,"Array.pop" -> Some ("array_pop",2)
  | Definition _,"Array.replicate" -> Some ("array_replicate",3)
  | Definition _,"Array.append" -> Some ("array_append",3)
  | Definition _,"Array.set" -> Some ("array_set",5)
  | Definition _,"Array.setIfInBounds" -> Some ("array_set_if",4)
  | Definition _,"Array.extract" -> Some ("array_extract",4)
  | Definition _,"Array.map" -> Some ("array_map",4)
  | Definition _,"Array.filter" -> Some ("array_filter",5)
  | Definition _,"Array.foldl" -> Some ("array_foldl",7)
  | Definition _,"Array.foldr" -> Some ("array_foldr",7)
  | Definition _,"Array.any" -> Some ("array_any",5)
  | Definition _,"Array.all" -> Some ("array_all",5)
  | Definition _,"Array.reverse" -> Some ("array_reverse",2)
  | Definition _,"Array.range" -> Some ("array_range",1)
  | _ -> None

let primitive d = match d.kind,d.name with
  | Constructor _,"Nat.zero" -> Some ("zero",0)
  | Constructor _,"Nat.succ" -> Some ("succ",1)
  | Recursor _,"Nat.rec" -> Some ("nat_rec",4)
  | Quotient,"Quot.mk" -> Some ("quot_mk",3)
  | Quotient,"Quot.lift" -> Some ("quot_lift",6)
  | Definition _,"panicWithPosWithDecl" -> Some ("panic_at",7)
  | Definition _,("panic"|"panicCore") -> Some ("panic",3)
  | Definition _,(("Nat.decEq"|"Nat.decLe"|"Nat.decLt"|"instDecidableEqNat") as name) ->
      let op = match name with "Nat.decLe" -> "leq" | "Nat.decLt" -> "lt" | _ -> "equal" in
      Some (Printf.sprintf "(fun a b -> C (\"Decidable.intro\",[: bool (Z.%s (nat a) (nat b)); E :]))" op,2)
  | Definition _,name ->
      (match compiled_only d with
       | Some _ as p -> p
       | None -> Option.map (fun (fn,op) ->
        let wrap = match op with Primitive.Number _ -> "N" | Predicate _ -> "bool" in
        Printf.sprintf "(fun a b -> %s (Natural.%s (nat a) (nat b)))" wrap fn,2)
        (Primitive.binary name))
  | _ -> compiled_only d

let rec uses i = function
  | Var j -> i = j
  | Lambda (_,b) | Field (_,_,b) -> uses i b
  | Branch (p,t,f) -> uses i p || uses i t || uses i f
  | Bind (_,v,b) -> uses i v || uses i b
  | Call (f,args) -> uses i f || List.exists (uses i) args
  | _ -> false

let bind x value body = if uses x body then Bind (x,value,body) else body

let rec apply f args =
  match f,args with
  | _,[] -> f
  | Lambda (x,b),a::rest -> bind x a (apply b rest)
  (* In 4.36 Decidable is a structure with the Boolean at offset zero.
     Lower saturated eliminations before evaluating their arguments. *)
  | Global (("ite"|"dite") as name),_::_::decision::yes::no::rest ->
      let branch x = if name="dite" then apply x [Erased] else x in
      apply (Branch (Field ("Decidable",0,decision),branch yes,branch no)) rest
  | Global "Bool.rec",_::no::yes::test::rest ->
      apply (Branch (test,yes,no)) rest
  | Global "Bool.and",[x;y] -> Branch (x,y,Global "Bool.false")
  | Global "Bool.or",[x;y] -> Branch (x,Global "Bool.true",y)
  | Global "Bool.not",[x] -> Branch (x,Global "Bool.false",Global "Bool.true")
  | _ -> Call (f,args)

let rec peel acc = function
  | Lambda (x,body) -> peel (x::acc) body
  | body -> List.rev acc,body

let rec dependencies acc = function
  | Global name -> Dependencies.add name acc
  | Lambda (_,b) | Field (_,_,b) -> dependencies acc b
  | Branch (p,t,f) -> dependencies (dependencies (dependencies acc p) t) f
  | Bind (_,v,b) -> dependencies (dependencies acc v) b
  | Call (f,args) -> List.fold_left dependencies (dependencies acc f) args
  | _ -> acc

let lookup_decl env name =
  match Names.find_opt name env.names with
  | Some d -> d
  | None -> fail "unknown compiled declaration %s" name

let lower ~fuel env name =
  let d = lookup_decl env name in
  let c = checker ~fuel env {d with line=max_int} in
  let rec type_family ty =
    match (whnf c ty).node with
    | Sort _ -> true
    | Pi (dom,b) -> type_family (inst c.a b (fresh c.a dom))
    | _ -> false
  in
  let erased ty = type_family ty || is_prop c ty in
  let proof_major d pos =
    let _,ty = Inductive.bind c pos d.ty in
    is_prop c (fst (pi c ty))
  in
  (* As in Lean.Compiler.LCNF.ToLCNF.constantReplacer, macro_inline
     substitutes arguments before evaluation. Ordinary inline calls bind
     computations once, but specialize higher-order arguments at the call.
     All new locals and the expansion budget belong to this worker. *)
  let remaining = ref 64 in
  let rec saturated term args = match term.node,args with
    | Lam (_,b),_::rest -> saturated b rest
    | Lam _,[] -> false
    | _ -> true in
  (* Check the two equations under fresh locals, before transforming a
     selected Option bind into the checked eliminator. The continuation
     must be a lambda so moving it under a branch cannot delay an effect.
     Custom dictionaries keep the ordinary call path. *)
  let option_bind f args = match spine f,args with
    | ({node=Const ("Option.bind",[u;v]);_},[a;b]),[action;({node=Lam _;_} as k)]
      when Names.mem "Option.rec" env.names ->
        let app = Recursor.app c in
        let x = fresh c.a a in
        let g = fresh c.a (mk c (Pi (a,app "Option" [v] [b]))) in
        let none = app "Option.none" [v] [b] in
        let agrees input output =
          let call = apps c.a f [input;g] in
          Unify.compatible c call output in
        if agrees (app "Option.none" [u] [a]) none &&
           agrees (app "Option.some" [u] [a;x]) (mk c (App (g,x)))
        then Some (none,k,action) else None
    | _ -> None in
  let rec expand head args = match head.node with
    (* Keep dedicated lazy lowering and the primitive runtime ABI. *)
    | Const (("ite"|"dite"|"Bool.and"|"Bool.or"|"Bool.not"),_) -> None
    (* Matcher auxiliaries pass expressions for nullary branches. Expose
       the checked casesOn body at saturated calls so a strict backend
       can select a branch before evaluating its expression. *)
    | Const (name,us) when String.ends_with ~suffix:".casesOn" name ->
        let d = lookup c name in
        (match d.kind with
         | Definition (_,body) when saturated body args ->
             let body = beta c.a (apply_levels c d us body) args in
             (match (fst (spine body)).node with
              | Const (elim,_) when String.ends_with ~suffix:".rec" elim ->
                  Some (visit body)
              | _ -> None)
         | _ -> None)
    | Const ("OfNat.ofNat",_) ->
        (* Specialize a closed natural literal only after checking the
           selected dictionary and conversion. Custom instances survive. *)
        (match args with
         | [{node=Const ("Nat",_);_};({node=Nat _;_} as n);dict] when dict.top=0 &&
             defeq c (apps c.a head args) n -> Some (visit n)
         | _ -> None)
    | Const ("Option.getD",_) ->
        (* Lean marks getD macro_inline. Return a thunk from each branch
           so strict backends never evaluate an unused default. *)
        (match args with
         | ty::opt::dflt::rest ->
             let binder () = (fresh c.a ty).top in
             let x = binder () in
             let miss = Lambda (binder (),visit dflt) in
             let hit = Lambda (x,Lambda (binder (),Var x)) in
             let fields = [Erased;Erased;miss;hit;visit opt;Erased] in
             Some (Call (Global "Option.rec",fields @ List.map visit rest))
         | _ -> None)
    | Const ((("Bind.bind"|"Functor.map"|"Seq.seq"|"SeqLeft.seqLeft"|"SeqRight.seqRight"
              |"Pure.pure"|"BEq.beq"|"ToString.toString"|"Append.append") as name),us) ->
        (* Project a known method before discovering dependencies, so
           a bind need not compile the entire Monad dictionary. Only
           specialize the erased types here. Never beta-reduce the
           action or its continuation into the method body. *)
        let erased = match name with
          | "Bind.bind" | "Functor.map" | "Seq.seq" | "SeqLeft.seqLeft" | "SeqRight.seqRight" -> 2
          | "Pure.pure" -> 1 | _ -> 0 in
        (match args,(lookup c name).kind with
         | m::inst::xs,Definition (_,body) when inst.top=0 && List.length xs>=erased ->
             let proj = beta c.a (apply_levels c (lookup c name) us body) [m;inst] in
             (match proj.node with
              | Proj (parent,i,x) ->
                  let ctor,fields = spine (whnf c x) in
                  (match ctor.node with
                   | Const (id,_) ->
                       (match (lookup c id).kind with
                        | Constructor k when k.parent=parent && i<k.fields ->
                            let fn = List.nth fields (k.params+i) in
                            let f = beta c.a fn (List.take erased xs) in
                            let rest = List.drop erased xs in
                            (match option_bind f rest with
                             | Some (miss,hit,action) ->
                                 Some (Call (Global "Option.rec",
                                   [Erased;Erased;visit miss;visit hit;visit action]))
                             | None ->
                                 (* Saturated calls to known functions need
                                    no intermediate partial application. *)
                                 match (fst (spine f)).node with
                                 | Const (id,_) when id<>name -> Some (visit (apps c.a f rest))
                                 | _ when name="BEq.beq" -> None
                                 | _ when name="Append.append" || name="ToString.toString" ->
                                     (* Eliminate only exact eta wrappers or the identity.
                                        A user method may duplicate an argument or ignore it. *)
                                     let rec eta n t = match t.node with
                                       | Lam (_,body) -> eta (n+1) body
                                       | Bound 0 when n=1 && List.length rest=1 ->
                                           Some (visit (List.hd rest))
                                       | App _ when n=List.length rest ->
                                           let head,args = spine t in
                                           (match head.node with
                                            | Const (id,_) when id<>name && List.length args=n &&
                                                List.for_all2 (fun x i -> x.node=Bound i)
                                                  args (List.init n (fun i -> n-1-i)) ->
                                                Some (visit (apps c.a head rest))
                                            | _ -> None)
                                       | _ -> None in
                                     eta 0 f
                                 | _ -> Some (apply (visit f) (List.map visit rest)))
                        | _ -> None)
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | Const (name,us) ->
        (match Names.find_opt name env.inline_attrs with
         | None | Some NoInline -> None
         | Some (Inline | InlineIfReduce) when !remaining=0 -> None
         | Some attr ->
             let target = lookup c name in
             match target.kind with
             | Definition (_,body) when primitive target=None ->
                 if attr=MacroInline then
                   Some (visit (beta c.a (apply_levels c target us body) args))
                 else if not (saturated body args) then None else begin
                   let bound = ref [] in
                   let actuals = List.map (fun arg -> match arg.node with
                     | Local _ | Nat _ | Str _ | Const _ | Lam _ | Pi _ | Sort _ -> arg
                     | _ ->
                         let ty = infer c false arg in
                         if erased ty then arg else
                         let x = fresh c.a ty in
                         bound := (x.top,arg)::!bound; x) args in
                   let v = beta c.a (apply_levels c target us body) actuals in
                   let value = if attr<>InlineIfReduce then Some v else
                     match spine v with
                     | {node=Const (s,us);_},xs ->
                         (match (lookup c s).kind with
                          | Recursor _ -> Equation.constructor_step c s us xs
                          | _ -> Some v)
                     | _ -> Some v in
                   Option.map (fun term ->
                     remaining := max 0 (!remaining-1);
                     List.fold_left (fun e (i,arg) -> bind i (visit arg) e)
                       (visit term) !bound) value
                 end
             | _ -> None)
    | _ -> None
  and visit t =
    tick c;
    match t.node with
    | Sort _ | Pi _ -> Erased
    | Nat n -> Number n
    | Str s -> Text s
    | Bound _ -> fail "open term during compilation"
    | _ when erased (infer c false t) -> Erased
    | Local (i,_) -> Var i
    | Const (s,_) ->
        (match expand t [] with Some e -> e | None -> Global s)
    | Lam (dom,b) ->
        let x = fresh c.a dom in
        Lambda (x.top,visit (inst c.a b x))
    | Let (ty,v,b) ->
        if erased ty then visit (inst c.a b v)
        else
          let x = fresh c.a ty in
          let body = visit (inst c.a b x) in
          if uses x.top body then Bind (x.top,visit v,body) else body
    | Proj (s,i,x) -> Field (s,i,visit x)
    | App _ ->
        let h,args = spine t in
        match expand h args with
        | Some e -> e
        | None ->
        let ignore_arg = match h.node with
          | Const (s,_) ->
              let target = lookup c s in
              (match target.kind with
               | Recursor r ->
                   let keep_indices = r.indices > 0 && proof_major target (r.prefix+r.indices) in
                   (fun i -> i < r.params + r.motives ||
                     (not keep_indices && i >= r.prefix && i < r.prefix + r.indices))
               | Constructor k -> (fun i -> i < k.params)
               | _ -> (fun _ -> false))
          | _ -> (fun _ -> false)
        in
        let f = match h.node with Const (s,_) -> Global s | _ -> visit h in
        apply f (List.mapi (fun i x -> if ignore_arg i then Erased else visit x) args)
  in
  let body = match d.kind,primitive d with
    | (Definition _ | Opaque _ | Constructor _ | Recursor _ | Quotient),Some (s,n) -> Primitive (s,n)
    | (Definition (_,v) | Opaque v),_ -> Code (visit v)
    | Constructor k,_ -> Build (k.params,k.fields)
    | Recursor r,_ ->
        (* Singleton elimination out of Prop. A computational field
           must occur verbatim as an index. Recover it from that index,
           never by inspecting the erased proof (notably Acc.rec). *)
        let proof =
          if not (proof_major d (r.prefix+r.indices)) then None else
          match r.rules with
          | [] -> Some []
          | [rule] ->
              let ctor = lookup c rule.ctor in
              let xs,result = Inductive.bind c (r.params+rule.fields) ctor.ty in
              let _,args = spine result in
              let indices = List.drop r.params args in
              Some (List.map (fun x ->
                if erased (local_type x) then None
                else match List.find_index ((==) x) indices with
                  | Some i -> Some (r.prefix+i)
                  | None -> fail "cannot reconstruct field of %s" rule.ctor)
                (List.drop r.params xs))
          | _ -> fail "invalid data elimination from Prop"
        in
        let cases = List.map (fun (rule:rule) ->
          rule.ctor,rule.fields,visit rule.rhs) r.rules in
        Eliminate {prefix=r.prefix;indices=r.indices;cases;proof}
    | Axiom,_ -> fail "executable dependency on axiom %s" name
    | (Theorem _ | Inductive _ | Quotient),_ ->
        fail "%s has no executable body" name
  in
  let deps = match body with
    | Code e -> dependencies Dependencies.empty e
    | Eliminate r -> List.fold_left (fun acc (_,_,e) -> dependencies acc e)
                       Dependencies.empty r.cases
    | Build _ | Primitive _ -> Dependencies.empty
  in
  {decl=d;body;deps}

(* Every frontier reads the same frozen environment. Recursive rules can
   refer to other eliminators in their own block, so mark the whole
   frontier discovered before following any outgoing edge. *)
let program ~jobs ~fuel env roots =
  let rec loop pool seen todo done_ =
    if Dependencies.is_empty todo then done_ else
    let seen = Dependencies.union seen todo in
    let names = Iarray.of_list (Dependencies.elements todo) in
    let batch = Parallel.init ~pool ~jobs ~grain:1 (Iarray.length names) (fun i ->
      let name = Iarray.get names i in
      try lower ~fuel env name with
      | Failure s -> fail "compiling %s: %s" name s
      | Stack_overflow -> fail "compiling %s: stack exhausted" name)
    in
    let next = Iarray.fold_left (fun acc f -> Dependencies.union acc f.deps)
      Dependencies.empty batch in
    loop pool seen (Dependencies.diff next seen) (List.rev_append (Iarray.to_list batch) done_)
  in
  (* All eliminators in a block must form one contiguous recursive
     group. A constructor name can sort between two recursor names. *)
  let eliminator f = match f.body with Eliminate _ -> true | _ -> false in
  let order a b =
    let i = Int.compare a.decl.line b.decl.line in
    if i <> 0 then i else
    let j = Bool.compare (eliminator a) (eliminator b) in
    if j = 0 then String.compare a.decl.name b.decl.name else j
  in
  let functions = Parallel.with_pool (fun pool ->
    loop pool Dependencies.empty (Dependencies.of_list roots) []) in
  (* These native implementations are for execution only. Check
     each reachable implementation against Init before emitting code,
     without imposing any additional reductions on the kernel. *)
  let externs = List.filter_map (fun f -> match f.body with
    | Primitive _ when Option.is_some (compiled_only f.decl) -> Some f.decl.name
    | _ -> None) functions in
  let required = Primitive.required_from externs env in
  Names.iter (fun name _ -> Primitive.check required (lookup_decl env name)) required;
  List.sort order functions |> Iarray.of_list

type input = Natural | Boolean | StringArg | CharArg | NameArg | ListArg of input | ArrayArg of input | Pair of input * input
           | OptionArg of input
           | Enum of string list
           | VariantArg of string * (string * input list) list
           | RecordArg of string * string * (string * input) list

(* Programs can print arbitrary constructors. A typed OCaml function
   also needs a first-order result type. *)
type _ target = Program : unit target | Library : input target

let entry (type a) (target : a target) ~fuel env name =
  let d = lookup_decl env name in
  if d.params <> [] then fail "entry %s needs a monomorphic wrapper" name;
  let c = checker ~fuel env {d with line=max_int} in
  let library = match target with Library -> true | Program -> false in
  let rec schema role ty =
    let input = schema role in
    let h,args = spine (whnf c ty) in
    match h.node,args with
    | Const ("Nat",[]),[] -> Natural
    | Const ("Bool",[]),[] -> Boolean
    | Const ("String",[]),[] -> StringArg
    | Const ("Char",[]),[] -> CharArg
    | Const ("Lean.Name",[]),[] -> NameArg
    | Const ("Option",_),[x] when library -> OptionArg (input x)
    | Const ("List",_),[x] -> ListArg (input x)
    | Const ("Array",_),[x] -> ArrayArg (input x)
    | Const ("Prod",_),[x;y] -> Pair (input x,input y)
    | Const (id,_),_ when not (is_prop c ty) ->
        let nullary ctor = match (lookup c ctor).kind with
          | Constructor {fields=0;_} -> true | _ -> false in
        (match (lookup c id).kind with
         | Inductive {params=0; indices=0; ctors; recursive=false; all=[_]; _}
           when library && args=[] && ctors<>[] ->
             let fields ctor =
               let xs,_ = Recursor.binders c ~reduce:true (lookup c ctor).ty in
               List.map (fun x -> input (local_type x)) xs in
             (match record_info env id,ctors with
              | Some {fields=labels;parents=[]},[ctor] when labels<>[] ->
                  let types = fields ctor in
                  if List.length types <> List.length labels then
                    fail "inconsistent fields for %s" id;
                  RecordArg (id,ctor,List.combine labels types)
              | None,_ -> VariantArg (id,List.map (fun ctor -> ctor,fields ctor) ctors)
              | _ -> fail "unsupported structure %s" id)
         | Inductive {indices=0;ctors;_} when not library && ctors<>[] && List.for_all nullary ctors ->
             Enum ctors
         | _ -> fail "unsupported %s of %s: %s" role name (show ty))
    | _ -> fail "unsupported %s of %s: %s" role name (show ty)
  in
  let xs,ty = Recursor.binders c ~reduce:true d.ty in
  if is_prop c ty || (match ty.node with Sort _ -> true | _ -> false)
  then fail "%s returns a proof or type" name;
  let args = List.map (fun x -> schema "argument" (local_type x)) xs in
  let result : a = match target with Program -> () | Library -> schema "result" ty in
  name,args,result
