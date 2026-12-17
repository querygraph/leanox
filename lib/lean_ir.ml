(* Lower Leanox's erased expressions into the boxed fragment of Lean.IR.
   Keep the Lean interpreter ABI separate from the OxCaml native backend.
   All generated parameters are owned, including closure captures. *)
open Env
open Lower
let fail = Compact.fail

open Lean_layout
type op =
  | Num of Z.t | Str of string
  | Apply of int * int list
  | Direct of string * int list * int list (* borrowed argument positions *)
  | Partial of string * int list
  | Make of ctor * int list
  | Project of int * int
  | Test of int * int

type body =
  | Let of int * op * body
  | Refcount of int * int * body
  | Case of string * int * bool * (ctor * body) list
  | Return of int

type fn = { id : string; arity : int; max_var : int; code : body }

let sequence n = List.init n ((+) 1)
let zero = Num Z.zero
let one = Num Z.one
let nat_call name a b = Direct (name,[a;b],[0;1])

(* Pinned signatures from Lean.Compiler.LCNF.impureSigExt. No guessing
   arity, borrowing or boxing from an imported definition's source type. *)
let rec target abi name = match abi with
  | Some table -> Lean_abi.signature table name
  | None ->
      (* The @[csimp] replacements in Lean 4.37's prelude. *)
      let name = match name with
        | "List.map" | "List.sum" | "List.length" | "List.append" -> name ^ "TR"
        | _ -> name in
      Option.map (fun s -> name,s) (imported None name)
and imported abi name = match abi with
  | Some _ -> Option.map snd (target abi name)
  | None ->
      match name with
      | "Function.comp" -> Some (6,[])
      | "instBEqOfDecidableEq" -> Some (2,[])
      | "bne._boxed" -> Some (4,[])
      | "instMonadOption" | "instAlternativeOption" -> Some (0,[])
      | "Option.bind" -> Some (4,[])
      | "Except.bind" -> Some (5,[])
      | "Except.pure" -> Some (3,[])
      | "Id.run" -> Some (2,[1])
      | "Lean.Name.anonymous._override" | "Lean.Name.instBEq" | "Lean.instHashableName"
      | "Lean.instAppendName" | "Lean.instInhabitedName" -> Some (0,[])
      | "Lean.Name.mkStr" | "Lean.Name.mkNum" | "Lean.Name.append"
      | "Lean.Name.num._override" | "Lean.Name.str._override"
      | "Lean.Name.beq._boxed" | "String.decEq._boxed" | "instDecidableEqString._boxed"
      | "instDecidableEqChar._boxed" -> Some (2,[])
      | "Lean.Name.appendCore" -> Some (2,[0])
      | "Lean.Name.mkSimple" | "Nat.reprFast" | "Lean.Name.hash._override._boxed"
      | "UInt64.toNat._boxed" | "Char.toNat._boxed" | "Char.ofNat._boxed" -> Some (1,[])
      | "Lean.Name.mkStr1" -> Some (1,[])
      | "Lean.Name.mkStr2" -> Some (2,[])
      | "Lean.Name.mkStr3" -> Some (3,[])
      | "Lean.Name.mkStr4" -> Some (4,[])
      | "Lean.Name.mkStr5" -> Some (5,[])
      | "Lean.Name.mkStr6" -> Some (6,[])
      | "Lean.Name.mkStr7" -> Some (7,[])
      | "Lean.Name.mkStr8" -> Some (8,[])
      | "List.toArray" | "Array.mk" | "Array.toList" | "Array.pop" | "Array.reverse" -> Some (2,[])
      | "Array.empty" | "Array.range" -> Some (1,[])
      | "Array.push" | "Array.replicate" -> Some (3,[])
      | "Array.append" -> Some (3,[2])
      | "Array.map" -> Some (4,[])
      | "Array.foldl" | "Array.foldr" -> Some (7,[5;6])
      | "Array.filter" -> Some (5,[3;4])
      | "Array.size" | "Array.emptyWithCapacity" -> Some (2,[1])
      | "Array.extract" -> Some (4,[1])
      | "Array.setIfInBounds" -> Some (4,[2])
      | "Array.set" -> Some (5,[2])
      | "Array.getInternal" -> Some (4,[1;2])
      | "Array.get!Internal" | "Array.getD" -> Some (4,[1;2;3])
      | "Array.instGetElemNatLtSize" | "Array.instGetElem?NatLtSize"
      | "Array.instAppend" | "Array.instEmptyCollection" | "Array.instInhabited" -> Some (1,[])
      | "Array.instBEq" -> Some (2,[])
      | "Array.isEmpty._boxed" -> Some (2,[])
      | "Array.any._boxed" | "Array.all._boxed" -> Some (5,[])
      | "List.mapTR" -> Some (4,[])
      | "List.foldl" -> Some (5,[])
      | "List.sumTR" -> Some (4,[])
      | "instAddNat" -> Some (0,[])
      | "instOfNatNat" -> Some (1,[0])
      | "Zero.ofOfNat0" -> Some (2,[1])
      | "List.reverse" -> Some (2,[])
      | "List.lengthTR" -> Some (2,[1])
      | "List.instAppend" -> Some (1,[])
      | "List.appendTR" -> Some (3,[])
      | "String.append" -> Some (2,[1])
      | "panicWithPosWithDecl" -> Some (7,[1;2;3;6])
      | "panic" | "panicCore" -> Some (3,[1])
      | "instInhabitedNat" -> Some (0,[])
      | "instInhabitedList" -> Some (1,[])
      | "Nat.ble._boxed" | "Nat.beq._boxed" | "Nat.decEq._boxed" | "Nat.decLt._boxed"
      | "Nat.decLe._boxed" | "Bool.beq._boxed" | "instDecidableEqNat._boxed" -> Some (2,[])
      | _ -> match Primitive.binary name with
        | Some (_,Primitive.Number _) -> Some (2,[0;1])
        | _ -> None

(* Backwards liveness. The last consuming use takes the existing
   reference. Only earlier consuming uses need a copy. Borrowed last
   uses release after the operation, including projections, whose result
   must first acquire its own reference. Each case owns the same inputs. *)
module Live = Set.Make(Int)
let retain x b = if x=0 then b else Refcount (x,1,b)
let release x b = if x=0 then b else Refcount (x,-1,b)
let member x s = if x=0 then s else Live.add x s
let unused xs live b = List.fold_right (fun x b -> if Live.mem x live then b else release x b) xs b

let manage params code =
  let rec walk = function
    | Return x as b -> member x Live.empty,b
    | Case (name,x,scalar,alts) ->
        let branches = List.map (fun (c,b) -> c,walk b) alts in
        let live = List.fold_left (fun s (_, (l,_)) -> Live.union s l) Live.empty branches in
        let live = if scalar then live else member x live in
        let alts = List.map (fun (c,(s,b)) ->
          c,Live.fold release (Live.diff live s) b) branches in
        live,Case (name,x,scalar,alts)
    | Let (x,op,body) ->
        let live,body = walk body in
        let after = Live.remove x live in
        let body = match op with Test _ -> body | _ -> unused [x] live body in
        let args,borrow = match op with
          | Test (a,b) -> [a;b],[0;1]
          | Apply (f,args) -> f::args,[]
          | Direct (_,args,borrow) -> args,borrow
          | Partial (_,args) | Make (_,args) -> args,[]
          | Project (_,y) -> [y],[0]
          | Num _ | Str _ -> [],[] in
        let borrowed,consumed = List.mapi (fun i a -> i,a) args
          |> List.partition_map (fun (i,a) ->
            if List.mem i borrow then Either.Left a else Either.Right a) in
        (* A value used in both modes must stay alive for the entire
           call, even if the consuming argument is released immediately. *)
        let held = List.fold_left (fun s y -> member y s) after borrowed in
        let body = Live.fold release (Live.diff held after) body in
        let body = match op with Project _ | Direct (_,[],_) -> retain x body | _ -> body in
        let all,body = List.fold_right (fun y (s,b) ->
          member y s,if Live.mem y s then retain y b else b)
          consumed (held,Let (x,op,body)) in
        all,body
    | Refcount _ -> fail "duplicate reference counting pass"
  in
  let live,body = walk code in
  if not (Live.subset live (Live.of_list params)) then fail "free variable in Lean IR";
  unused params live body

(* Independently check the emitted reference operations in execution
   order. A read must have an owner, each call transfers its owned
   arguments, and all paths relinquish every reference on return. *)
module Counts = Map.Make(Int)

let validate (fn:fn) =
  let error x = fail "invalid reference balance in %s at variable %d" fn.id x in
  let count s x = Option.value ~default:0 (Counts.find_opt x s) in
  let read s x = if x<>0 && count s x <= 0 then error x in
  let consume s x =
    if x=0 then s else begin
      read s x;
      match count s x with
      | 1 -> Counts.remove x s
      | n -> Counts.add x (n-1) s
    end in
  let consume_all = List.fold_left consume in
  let rec check s = function
    | Return x ->
        let s = consume s x in
        if not (Counts.is_empty s) then error (fst (Counts.min_binding s))
    | Refcount (x,-1,b) -> check (consume s x) b
    | Refcount (x,1,b) -> read s x; check (Counts.add x (count s x+1) s) b
    | Refcount (x,_,_) -> error x
    | Case (_,x,scalar,alts) ->
        if scalar then (if count s x <> -1 then error x) else read s x;
        let s = if scalar then Counts.remove x s else s in
        List.iter (fun (_,b) -> check s b) alts
    | Let (x,op,b) ->
        let s = match op with
          | Num _ | Str _ -> s
          | Project (_,y) -> read s y; s
          | Apply (y,xs) -> consume_all s (y::xs)
          | Partial (_,xs) | Make (_,xs) -> consume_all s xs
          | Test (a,b) -> read s a; read s b; s
          | Direct (_,args,borrow) ->
              let s = List.fold_left (fun s (i,y) ->
                if List.mem i borrow then s else consume s y)
                s (List.mapi (fun i y -> i,y) args) in
              List.iter (fun i -> read s (List.nth args i)) borrow;
              s in
        let b = match op,b with
          | (Project _ | Direct (_,[],_)),Refcount (y,1,b) when x=y -> b
          | (Project _ | Direct (_,[],_)),_ -> error x
          | _ -> b in
        if Counts.mem x s || x<=0 || x>fn.max_var then error x;
        check (Counts.add x (match op with Test _ -> -1 | _ -> 1) s) b in
  check (List.fold_left (fun s x -> Counts.add x 1 s) Counts.empty (sequence fn.arity)) fn.code

type builder = { mutable next : int }
let fresh b = b.next <- b.next+1; b.next
let emit b op k = let x = fresh b in Let (x,op,k x)
let finish id arity build =
  let b = {next=arity} in
  let code = build b in
  let fn = {id;arity;max_var=b.next;code=manage (sequence arity) code} in
  validate fn;
  fn

let boolean x no yes =
  Case ("Bool",x,true,[simple "Bool.false" 0 0,no;simple "Bool.true" 1 0,yes])
let ret x = Return x
let dynamic b f xs k = match xs with
  | [] -> k f
  | _ when f=0 -> fail "applying an erased function"
  | _ -> emit b (Apply (f,xs)) k

(* Count upwards to the limit. The step closure sees predecessor and
   accumulated value. No recursive stack of pending multiplications. *)
let nat_loop id =
  finish id 4 (fun b ->
    let limit,step,i,acc = 1,2,3,4 in
    emit b (Test (i,limit)) (fun test ->
      let next = dynamic b step [i;acc] (fun value ->
        emit b one (fun one ->
          emit b (nat_call "Nat.add" i one) (fun j ->
            emit b (Direct (id,[limit;step;j;value],[])) ret))) in
      boolean test next (Return acc)))

let nat_cases id =
  finish id 3 (fun b ->
    let n,base,step = 1,2,3 in
    emit b zero (fun z ->
      emit b (Test (n,z)) (fun test ->
        let succ = emit b one (fun one ->
          emit b (nat_call "Nat.sub" n one) (fun pred ->
            dynamic b step [pred;0] ret)) in
        boolean test succ (Return base))))

let pprod = simple "PProd.mk" 0 2
let below_loop id =
  finish id 4 (fun b ->
    let limit,step,i,below = 1,2,3,4 in
    dynamic b step [i;below] (fun value ->
      emit b (Test (i,limit)) (fun test ->
        let next = emit b (Make (pprod,[value;below])) (fun pair ->
          emit b one (fun one ->
            emit b (nat_call "Nat.add" i one) (fun j ->
              emit b (Direct (id,[limit;step;j;pair],[])) ret))) in
        boolean test next (Return value))))

(* Use the checked computation rules to find each minor premise and
   recursive field. An unused induction hypothesis needs no traversal.
   Fields of single-field structures are already unwrapped. *)
let eliminate ~env ~records ~fuel ~visit ~active recursor exprs =
  let lowered = lower ~fuel env recursor in
  let major,cases = match Specialize.plan lowered,lowered.body with
    | Some (major,cases),_ ->
        major,List.map (fun (c,n,i,xs) -> c,n,`Direct (i,xs)) cases
    | None,Eliminate {prefix;indices;cases=(_::_ as cases);proof=None} ->
        prefix+indices,List.map (fun (c,n,rhs) -> c,n,`Rule (prefix,rhs)) cases
    | _ -> fail "unsupported Lean IR recursor %s" recursor in
  let first,_,_ = List.hd cases in
  let parent = match (lookup_decl env first).kind with
    | Constructor c -> c.parent | _ -> fail "expected constructor %s" first in
  let trivial = match Names.find_opt parent records with
    | Some f -> f.trivial
    | None when List.mem parent ["List";"Prod";"PProd";"Bool";"Option";"Except";"Lean.Name"] -> false
    | _ -> fail "unsupported Lean IR layout for %s" parent in
  let build id = finish id (major+1) (fun b ->
    let x = major+1 in
    let branch (c,count,method_) =
      let index = match (lookup_decl env c).kind with
        | Constructor k when k.parent=parent -> k.index
        | _ -> fail "unexpected recursor constructor %s" c in
      let apply fields = match method_ with
        | `Rule (prefix,rhs) ->
            (* Higher-order recursion passes a closure to the minor
               premise. Keep it lazy by compiling the checked rule. *)
            let args = sequence prefix @ fields in
            (match Specialize.open_lambdas (List.length args) [] rhs with
             | vars,body -> visit b (List.combine vars args) body ret
             | exception Specialize.Generic -> fail "unexpected rule for %s" c)
        | `Direct (minor,calls) ->
            let used = match List.nth_opt exprs minor with
              | Some e ->
                  (match Specialize.open_lambdas (count+List.length calls) [] e with
                   | vars,body -> (fun i -> uses (List.nth vars (count+i)) body)
                   | exception Specialize.Generic -> fun _ -> true)
              | None -> fun _ -> true in
            let rec recurse i acc = function
              | [] -> dynamic b (minor+1) (fields @ List.rev acc) ret
              | field::rest ->
                  let next value = recurse (i+1) (value::acc) rest in
                  if used i then
                    emit b (Direct (id,sequence major @ [List.nth fields field],[])) next
                  else next 0 in
            recurse 0 [] calls in
      let rec project i acc =
        if i=count then apply (List.rev acc) else
        emit b (Project (i,x)) (fun y -> project (i+1) (y::acc)) in
      simple c index count,(if trivial then apply [x] else project 0 []) in
    Hashtbl.add active recursor (id,major+1);
    let branches = List.map branch cases in
    Hashtbl.remove active recursor;
    if trivial then snd (List.hd branches) else Case (parent,x,false,branches)) in
  major+1,build

type program = { functions : fn list Names.t; records : family Names.t }
let empty = {functions=Names.empty;records=Names.empty}

let lower_one ~fuel ~abi ~arities ~records ~env (name,(params,expression)) =
  let helpers = ref [] and counter = ref 0 in
  let active = Hashtbl.create 4 in
  let helper make =
    incr counter;
    let id = name ^ "._leanox." ^ string_of_int !counter in
    if Names.mem id env.names then fail "duplicate IR symbol %s" id;
    let fn = make id in
    helpers := fn :: !helpers; id in
  let call b id arity borrow xs k =
    if List.length xs < arity then begin
      let callee = if borrow=[] then id else
        helper (fun wrapper -> finish wrapper arity (fun f ->
          emit f (Direct (id,sequence arity,borrow)) ret)) in
      emit b (Partial (callee,xs)) k
    end else
      emit b (Direct (id,List.take arity xs,borrow)) (fun f ->
        dynamic b f (List.drop arity xs) k) in
  let make b params trivial ctor xs k =
    let build b xs k =
      let fields = List.drop params xs in
      if trivial then k (List.hd fields) else emit b (Make (ctor,fields)) k in
    let arity = params + ctor.size in
    if List.length xs = arity then build b xs k
    else if List.length xs < arity then
      let wrapper = helper (fun id -> finish id arity (fun f -> build f (sequence arity) ret)) in
      emit b (Partial (wrapper,xs)) k
    else fail "too many arguments for constructor %s" ctor.name in
  let project b s i x k =
    match Names.find_opt s records with
    | _ when s="Array" && i=0 ->
        (match imported abi "Array.toList" with
         | Some (2,borrow) -> call b "Array.toList" 2 borrow [0;x] k
         | _ -> fail "missing Array.toList signature")
    | _ when (s="Decidable" || s="GetElem" || s="Append" || s="Inhabited" || s="Hashable") && i=0 -> k x
    | _ when s="GetElem?" && i<3 -> emit b (Project (i,x)) k
    | Some info when info.trivial && i=0 -> k x
    | Some {ctors=[layout];_} when i < layout.ctor.size -> emit b (Project (i,x)) k
    (* In the pinned Init layouts Bind and Pure are unwrapped. Their
       parent dictionaries store all fields as ordinary object slots. *)
    | None when (s="Bind" || s="Pure" || s="BEq") && i=0 -> k x
    | None when (match s with
        | "Monad" | "Prod" | "PProd" -> i<2
        | "Applicative" -> i<5
        | "Alternative" -> i<3
        | _ -> false) -> emit b (Project (i,x)) k
    | _ -> fail "unsupported Lean IR projection %s.%d" s i in
  (* Lean often eliminates projections before emitting any IR for them.
     Match the checked projection body, never the spelling of its name. *)
  let imported_projection b id term xs k =
    let rec strip arity t = match t.Term.node with
      | Lam (_,body) -> strip (arity+1) body
      | Proj (s,i,{node=Bound 0;_}) when arity > 0 && List.length xs >= arity ->
          project b s i (List.nth xs (arity-1)) (fun field ->
            dynamic b field (List.drop arity xs) k)
      | _ -> fail "unsupported Lean IR reference %s in %s" id name in
    strip 0 term in
  let rec global b id exprs xs k =
    let recursive_arg n e = match Specialize.open_lambdas n [] e with
      | vars,body -> uses (List.hd (List.rev vars)) body
      | exception Specialize.Generic -> true in
    match id,xs with
    | "Bool.true",[] | "Decidable.isTrue",[_;_] -> emit b one k
    | "Bool.false",[] | "Decidable.isFalse",[_;_] | "Nat.zero",[] | "PUnit.unit",[] -> emit b zero k
    | "Nat.succ",[] ->
        let wrapper = helper (fun id -> finish id 1 (fun f ->
          emit f one (fun y -> emit f (nat_call "Nat.add" 1 y) ret))) in
        emit b (Partial (wrapper,[])) k
    | "Nat.succ",[x] -> emit b one (fun y -> emit b (nat_call "Nat.add" x y) k)
    | "Nat.rec",_::base::step::limit::rest ->
        let done_ f = dynamic b f rest k in
        if recursive_arg 2 (List.nth exprs 2) then
          let loop = helper nat_loop in
          emit b zero (fun z -> emit b (Direct (loop,[limit;step;z;base],[])) done_)
        else emit b (Direct (helper nat_cases,[limit;base;step],[])) done_
    | "Nat.brecOn",_::limit::step::rest ->
        let loop = helper below_loop in
        emit b zero (fun z -> emit b (Direct (loop,[limit;step;z;z],[])) (fun f -> dynamic b f rest k))
    | "Array.rec",_ ->
        (* Array.rec eliminates the logical Array.mk. Convert via Init
           before invoking the minor, including for partial applications. *)
        let borrow = match imported abi "Array.toList" with
          | Some (2,borrow) -> borrow
          | _ -> fail "missing Array.toList signature" in
        let id = helper (fun id -> finish id 4 (fun f ->
          emit f (Direct ("Array.toList",[0;4],borrow)) (fun ys -> dynamic f 3 [ys] ret))) in
        call b id 4 [] xs k
    | ("Lean.Name.anonymous"|"Lean.Name.str"|"Lean.Name.num"|"Lean.Name.hash"|"Nat.repr"),_ ->
        (* Lean's Name stores a computed hash beyond its object slots.
           Use the runtime constructors, including for partial applications. *)
        let target = match id with
          | "Nat.repr" -> "Nat.reprFast"
          | "Lean.Name.hash" -> id ^ "._override._boxed"
          | _ -> id ^ "._override" in
        (match imported abi target with
         | Some (n,borrow) -> call b target n borrow xs k
         | _ -> fail "missing runtime implementation %s" target)
    | ("Array.any"|"Array.all"|"Array.isEmpty"|"Lean.Name.beq"|"String.decEq"
      |"instDecidableEqChar"|"instDecidableEqString"|"Char.toNat"|"Char.ofNat"|"UInt64.toNat"),_ ->
        let target = id ^ "._boxed" in
        (match imported abi target with
         | Some (n,borrow) -> call b target n borrow xs k
         | _ -> fail "missing boxed operation %s" target)
    | "Unit.unit",[] -> emit b zero k
    | "GetElem.mk",_ -> make b 4 true (simple id 0 1) xs k
    | ("Append.mk"|"Inhabited.mk"),_ -> make b 1 true (simple id 0 1) xs k
    | "Option.none",_ -> make b 1 false (simple id 0 0) xs k
    | "Option.some",_ -> make b 1 false (simple id 1 1) xs k
    | "Except.error",_ -> make b 2 false (simple id 0 1) xs k
    | "Except.ok",_ -> make b 2 false (simple id 1 1) xs k
    | "List.nil",_ -> make b 1 false (simple id 0 0) xs k
    | "List.cons",_ -> make b 1 false (simple id 1 2) xs k
    | ("Prod.mk"|"PProd.mk"),_ -> make b 2 false (simple id 0 2) xs k
    | "bne",_ ->
        if imported abi "bne._boxed" <> Some (4,[]) then fail "missing boxed bne";
        call b "bne._boxed" 4 [] xs k
    | "Decidable.decide",[_;x] | "Decidable.intro",[_;x;_] -> k x
    | ("instDecidableEqBool"|"instDecidableEqNat"|"Nat.beq"|"Nat.ble"|"Nat.decLt"
       |"Nat.decLe"|"Nat.decEq"|"Bool.beq"),_ ->
        let target = (if id="instDecidableEqBool" then "Bool.beq" else id) ^ "._boxed" in
        if imported abi target <> Some (2,[]) then fail "missing boxed comparison %s" target;
        call b target 2 [] xs k
    | _ ->
        match Names.find_opt id arities with
        | Some n -> call b id n [] xs k
        | None ->
          match target abi id with
          | Some (target,(n,borrow)) -> call b target n borrow xs k
          | None ->
              match (lookup_decl env id).kind with
              | Definition (_,term) -> imported_projection b id term xs k
              | Recursor _ ->
                  (match Hashtbl.find_opt active id with
                   | Some (target,arity) -> call b target arity [] xs k
                   | None ->
                       let arity,build = eliminate ~env ~records ~fuel ~visit ~active id exprs in
                       call b (helper build) arity [] xs k)
              | Constructor c when Names.mem c.parent records ->
                  let info = Names.find c.parent records in
                  make b info.params info.trivial (List.nth info.ctors c.index).ctor xs k
              | _ -> fail "unsupported Lean IR reference %s in %s" id name
  and visit b locals e k = match e with
    | Erased -> k 0
    | Number z -> emit b (Num z) k
    | Text s -> emit b (Str s) k
    | Var i -> k (List.assoc i locals)
    | Bind (i,v,body) -> visit b locals v (fun x -> visit b ((i,x)::locals) body k)
    | Global id -> global b id [] [] k
    | Call (Global "instDecidableAnd",[_;_;p;q]) ->
        visit b locals (Branch (p,q,Global "Bool.false")) k
    | Call (Global "instDecidableOr",[_;_;p;q]) ->
        visit b locals (Branch (p,Global "Bool.true",q)) k
    | Call (Global "instDecidableNot",[_;p]) ->
        visit b locals (Branch (p,Global "Bool.false",Global "Bool.true")) k
    | Branch (p,t,f) ->
        (* A case is terminal in Lean IR. A private helper shares the
           continuation instead of copying it into both branches. *)
        let captures = List.filter (fun (i,_) -> uses i t || uses i f) locals in
        let n = List.length captures in
        let id = helper (fun id -> finish id (n+1) (fun branch ->
          let inner = List.combine (List.map fst captures) (sequence n) in
          let yes = visit branch inner t ret in
          let no = visit branch inner f ret in
          Case ("Bool",n+1,false,[simple "Bool.false" 0 0,no;simple "Bool.true" 1 0,yes]))) in
        visit b locals p (fun x -> emit b (Direct (id,List.map snd captures @ [x],[])) k)
    | Call (Global id,args) -> arguments b locals args (fun xs -> global b id args xs k)
    | Call (f,args) -> visit b locals f (fun f -> arguments b locals args (fun xs -> dynamic b f xs k))
    | Field (s,i,v) -> visit b locals v (fun x -> project b s i x k)
    | Lambda _ ->
        let captures = List.filter (fun (i,_) -> uses i e) locals in
        let ps,body = peel [] e in
        let id = helper (fun id -> build id (List.map fst captures @ ps) body) in
        emit b (Partial (id,List.map snd captures)) k
  and arguments b locals es k = match es with
    | [] -> k []
    | e::es -> visit b locals e (fun x -> arguments b locals es (fun xs -> k (x::xs)))
  and build id ps e =
    let n = List.length ps in
    finish id n (fun b -> visit b (List.combine ps (sequence n)) e ret) in
  let fn = build name params expression in
  fn :: List.rev !helpers

(* Discover local executable definitions only. Compiled imports need an
   independently known calling convention. Axioms and unsupported code
   fail the requested build before publication. *)
let compile ~jobs ~fuel ~abi env ~locals ~types ~records roots =
  if roots=[] then empty else begin
    List.iter (fun name ->
      if not (Names.mem name locals) then fail "expected local Lean IR entry %s" name) roots;
    let rec discover pool seen pending =
      if Dependencies.is_empty pending then seen else
      let batch = Iarray.of_list (Dependencies.elements pending) in
      let results = Parallel.init ~pool ~jobs ~grain:1 (Iarray.length batch) (fun i ->
        let name = Iarray.get batch i in
        if Names.find name locals then fail "noncomputable Lean IR entry %s" name;
        (* Even an identity function exposes its argument layout to callers. *)
        let d = lookup_decl env name in
        List.iter (fun id ->
          if Names.mem id types && not (Names.mem id records) then
            fail "unsupported Lean IR layout %s in signature of %s" id name)
          (Env.dependencies {d with kind=Axiom});
        match lower ~fuel env name with
        | {body=Code Erased;_} -> fail "erased Lean IR entry %s" name
        | {body=Code e;deps;_} -> name,peel [] e,deps
        | _ -> fail "expected executable definition for %s" name) in
      let seen = Iarray.fold_left (fun seen (name,f,_) -> Names.add name f seen) seen results in
      let pending = Iarray.fold_left (fun pending (_,_,deps) ->
        Dependencies.fold (fun n acc ->
          if Names.mem n locals && not (Names.mem n seen) then Dependencies.add n acc else acc)
          deps pending) Dependencies.empty results in
      discover pool seen pending in
    let code = Parallel.with_pool (fun pool ->
      discover pool Names.empty (Dependencies.of_list roots)) in
    let arities = Names.map (fun (xs,_) -> List.length xs) code in
    let batch = Iarray.of_list (Names.bindings code) in
    let out = Parallel.init ~jobs ~grain:1 (Iarray.length batch) (fun i ->
      let item = Iarray.get batch i in
      fst item,lower_one ~fuel ~abi ~arities ~records ~env item) in
    let functions = Iarray.fold_left (fun m (n,fs) -> Names.add n fs m) Names.empty out in
    {functions;records}
  end
