open Lexer

type pattern =
  | Pattern of string * pattern list
  | Literal of string
  | Alias of string * pattern
  | Rest
  | RecordPattern of (string * pattern) list * bool

(* RCases names always bind, even when they coincide with constructors. *)
type rpattern =
  | RName of string
  | RClear
  | RTuple of bool * rpattern list
  | RAlts of rpattern list
  | RTyped of rpattern * term

and term =
  | Ref of string * Level.t list
  | Explicit of string * Level.t list
  | RawNat of Z.t
  | Numeral of Z.t
  | Text of string
  | Character of int
  | NameLit of string | ResolvedName of string | DeclName
  | Panic of int * int * term
  | Field of term * string
  | Record of term option * (string * term) list
  | Typed of term * term
  | Inferred of term
  | BinderType
  | Universe of Level.t
  | Named of string * term
  | Optional of term option * term
  | Apply of term * term
  | Lambda of bool * string * term option * term
  | Forall of Env.binder * string * term * term
  | LetIn of string * term option * term * term
  | LetRec of helper list * term
  | Lift of string * term
  | DoBind of string option * term option * term * term
  | DoPure of term
  | DoAction of term
  | DoAssign of string * bool * term * term
  | DoFor of { item:string; proof:string option; source:term; ids:string list;
               step:term; exit:(string * term) option; rest:term }
  | DoStep of string list * bool * bool * term option
  | DoJoin of string * string list * term * term
  | DoJump of string * string list
  | Equality of term * term
  | Transport of term * term
  | Match of bool * term list * (pattern list * term) list
  | Dot of string
  | ListLit of term list
  | Cons of term * term
  | Cases of bool * term * string list * (pattern list * term) list
  | Contradiction | Trivial | UseDischarger
  | DischargeProp of term
  | Injection of string * string list * term option
  | Simp of bool * simp_arg list * (string * bool) option * term
  | Simpa of bool * simp_arg list * term option
  | SimpAll of bool * simp_arg list * term
  | Rcases of term option * rpattern list * goals
  | Change of term * term
  | Rewrite of (bool * term) list * term
  | Anonymous of term list
  | Conditional of string option * term * term * term
  | ProofBlock of string * term
  | Refine of term * goals
  | Intros of term
  | CaseGoals of (bool * term * string list) list * goals
  | SplitIf of (string * term) option * term * term
  | Unfold of string * term
  | Rename of string * term
  | Complete of term
  | Select of int
  | Bounds | Hole | Decide | Refl | TermRefl | Assumption

and simp_arg = Use of bool * term | Erase of string | AllHyps

and goals = Scripts of term list | Each of term

and helper = {
  short : string;
  signature_ : term option;
  implementation : term;
  kinds : Env.binder list;
}

(* Resolve names before consuming positional arguments. The same rule
   applies during auto-bound parameter discovery and elaboration. *)
let arguments args =
  if not (List.exists (function Named _ -> true | _ -> false) args) then [],args else
  let rec split named positional = function
    | [] -> List.rev named,List.rev positional
    | Named (id,t)::rest ->
        if id="_" || List.mem_assoc id named then failwith ("invalid or duplicate named argument " ^ id);
        split ((id,t)::named) positional rest
    | x::rest -> split named (x::positional) rest in
  split [] [] args

let next_argument labels named =
  match labels,named with
  | _,[] | [],_ -> None,[],named
  | id::rest,_ ->
      match List.assoc_opt id named with
      | None -> None,rest,named
      | Some t -> Some t,rest,List.remove_assoc id named

let rec labels = function
  | Forall (_,s,_,b) | Lambda (_,s,_,b) -> s :: labels b
  | _ -> []

let inductive_helpers (scope:Scope.t) =
  if scope.gen_ctor_idx then
    ["casesOn";"recOn";"ctorIdx";"ctorElimType";"ctorElim";"noConfusionType";"noConfusion"]
  else ["casesOn";"recOn";"noConfusionType";"noConfusion"]

let constructor_helpers (scope:Scope.t) =
  if scope.gen_ctor_idx then ["elim";"noConfusion"] else ["noConfusion"]

type inductive = {
  type_name : string;
  universes : string list;
  arity : int;
  parameters : Env.binder list;
  infer_result : bool;
  signature : term;
  constructors : (string * term) list;
  projections : string list;
  ctor_binders : Env.binder list list;
  field_binders : Env.binder list list;
  defaults : (string * term) list;
}

(* Site-bound helpers are requested during elaboration. Carry the
   originating syntax alongside the reserved name, including on retries. *)
type auxiliary = { suffix : string; site : term option }
let auxiliary ?site suffix = {suffix;site}

type command = {
  visibility : bool option;
  protected_ : bool;
  match_pattern : bool;
  documented : Lexer.doc option;
  expose : bool;
  abbrev : bool;
  simp_attr : int option;
  instance_priority : int;
  inline_attr : Env.inline_attr option;
  noncomputable : bool;
  scope : Scope.t;
  kind : string; name : string; line : int; params : string list;
  auxiliaries : auxiliary list; record_sites : int;
  binders : Env.binder list; ty : term option; value : term option; inductives : inductive list;
}

type stream = { tactics : string -> Tactic_syntax.form option; tokens : token iarray; mutable pos : int; stop : int; dots : int ref option; proofs : int ref }
let current st = Iarray.get st.tokens st.pos
let peek st = if st.pos >= st.stop then "" else (current st).text
let error st msg =
  let t = current st in
  failwith (Printf.sprintf "%d:%d: %s near %S" t.line t.column msg t.text)
let pop st =
  let s = peek st in
  if s = "" then error st "unexpected end of command";
  st.pos <- st.pos + 1; s
let eat st s = if peek st = s then (ignore (pop st); true) else false
let need st s = if not (eat st s) then error st ("expected " ^ s)
let number s = s <> "" && s.[0] >= '0' && s.[0] <= '9'
let ident s = s <> "" && (match s.[0] with
  | 'A'..'Z' | 'a'..'z' | '_' | '\128'..'\255' -> true | _ -> false)
(* Source escapes use guillemets literally. The environment quotes
   numeric and dotted string components to distinguish them from indices
   and namespace separators during serialization. *)
let identifier ?(escape=Env.name_part) s =
  if not (String.contains s '\194') then s else
  let n = String.length s in
  let rec loop i acc =
    let escaped = i+1<n && s.[i]='\194' && s.[i+1]='\171' in
    let j,part = if escaped then begin
      let rec stop j =
        if j+1>=n then failwith "unterminated escaped identifier";
        if s.[j]='\194' && s.[j+1]='\187' then j else stop (j+1) in
      let j = stop (i+2) in
      j+2,escape (String.sub s (i+2) (j-i-2))
    end else begin
      let j = Option.value ~default:n (String.index_from_opt s i '.') in
      j,String.sub s i (j-i)
    end in
    if j=n then String.concat "." (List.rev (part::acc))
    else if s.[j]='.' then loop (j+1) (part::acc)
    else failwith "invalid escaped identifier" in
  loop 0 []

let name st = if ident (peek st) then identifier (pop st) else error st "expected identifier"

let literal s = String.length s > 1 && (s.[0]='`' || s.[0]='\'' || s.[0]='"')
let quoted_name s =
  let k = if s.[1]='`' then 2 else 1 in
  let id = identifier (String.sub s k (String.length s-k)) in
  if k=2 then ResolvedName id else NameLit id

let character s =
  let n = String.length s in
  let code = if s.[1]<>'\\' then begin
      let d = String.get_utf_8_uchar s 1 in
      if not (Uchar.utf_decode_is_valid d) then failwith "invalid UTF-8 character";
      Uchar.to_int (Uchar.utf_decode_uchar d)
    end else match s.[2] with
    | 'x' | 'u' -> int_of_string ("0x" ^ String.sub s 3 (n-4))
    | 'r' -> 13 | 't' -> 9 | 'n' -> 10
    | c -> Char.code c in
  if not (Uchar.is_valid code) then failwith "invalid Unicode scalar in character";
  code

let successors st u s =
  if not (number s) then error st "expected a universe offset";
  let n = int_of_string s in
  if n < 0 || n > 10000 then error st "universe too large";
  let rec go n u = if n = 0 then u else go (n-1) (Level.Succ u) in go n u

let rec level st =
  let u = level_atom st in
  if eat st "+" then successors st u (pop st) else u
and level_atom st =
  let s = pop st in
  if number s then successors st Level.Zero s
  else if s = "max" || s = "imax" then
    let a = level_atom st in let b = level_atom st in
    if s = "max" then Level.Max (a,b) else Imax (a,b)
  else if s = "(" then begin
    let u = level st in need st ")"; u
  end else if ident s then Param s else error st "expected universe"

let levels st f =
  if not (eat st ".{") then [] else
  let rec go acc =
    let x = f st in
    if eat st "," then go (x::acc) else (need st "}"; List.rev (x::acc))
  in go []

let lambdas ?(kinds=[]) bs body =
  let rec loop kinds = function
    | [] -> body
    | (s,t)::rest ->
        let k,ks = match kinds with [] -> Env.Explicit,[] | k::ks -> k,ks in
        Lambda (k = Env.Instance,s,t,loop ks rest)
  in loop kinds bs
let pis ?(kinds=[]) bs body =
  let rec loop kinds = function
    | [] -> body
    | (s,t)::rest ->
        let k,ks = Env.next_binder kinds in
        Forall (k,s,Option.get t,loop ks rest)
  in loop kinds bs

let comma_sep st parse =
  let rec loop acc =
    let x = parse st in
    if eat st "," then loop (x::acc) else List.rev (x::acc)
  in loop []

let sequence_lit st parse =
  let rec loop acc =
    if eat st "]" then List.rev acc else
    let x = parse st in
    if eat st "," then loop (x::acc)
    else (need st "]"; List.rev (x::acc)) in
  loop []

let adjacent st =
  if st.pos=0 || st.pos>=st.stop then false else
  let prev = Iarray.get st.tokens (st.pos-1) and t = current st in
  prev.line=t.line && prev.column + String.length prev.text=t.column

let rec pattern st =
  let first = pattern_atom st in
  let rec args acc = match peek st with
    | "←" | "⟩" | "›" -> List.rev acc
    | ".." -> ignore (pop st); List.rev (Rest::acc)
    | "(" | "." | "[" | "#[" | "{" -> args (pattern_atom st::acc)
    | s when ident s || number s || literal s -> args (pattern_atom st::acc)
    | _ -> List.rev acc
  in
  let p = match first,args [] with
    | p,[] -> p
    | Pattern (s,[]),children -> Pattern (s,children)
    | _ -> error st "expected constructor head"
  in
  if eat st "::" then Pattern ("List.cons",[p;pattern st])
  else if eat st "+" then begin
    if not (number (peek st)) then error st "expected a natural offset";
    let n = int_of_string (pop st) in
    if n < 0 || n > 4096 then error st "pattern offset too large";
    let rec succ n p = if n = 0 then p else succ (n-1) (Pattern ("Nat.succ",[p])) in
    succ n p
  end
  else p
and pattern_atom st =
  if eat st "⟨" then begin
    let children = if peek st="⟩" then [] else comma_sep st pattern in
    need st "⟩"; Pattern ("⟨⟩",children)
  end else if eat st "{" then begin
    let rec fields acc =
      if eat st "}" then List.rev acc,false
      else if eat st ".." then (need st "}"; List.rev acc,true)
      else
        let id = name st in
        let p = if eat st ":=" then pattern st else Pattern (id,[]) in
        let acc = (id,p)::acc in
        if eat st "," then fields acc else (need st "}"; List.rev acc,false) in
    let fields,rest = fields [] in
    RecordPattern (fields,rest)
  end else if eat st "(" then begin
    let rec tuple () =
      let x = pattern st in
      if eat st "," then Pattern ("Prod.mk",[x;tuple ()]) else x in
    let p = tuple () in need st ")"; p
  end
  else if peek st="[" || peek st="#[" then begin
    let array = pop st="#[" in
    let xs = sequence_lit st pattern in
    let list = List.fold_right (fun x xs -> Pattern ("List.cons",[x;xs])) xs (Pattern ("List.nil",[])) in
    if array then Pattern ("Array.mk",[list]) else list
  end else if eat st "." then Pattern ("." ^ name st,[])
  else if literal (peek st) then Literal (pop st)
  else if number (peek st) then Pattern (pop st,[])
  else
    let id = name st in
    if adjacent st && eat st "@" then Alias (id,pattern_atom st)
    else Pattern (id,[])

(* Expand nested actions left to right within one statement. Keep
   lambda bodies and conditional branches under their own binders. *)
let with_lifts syntax finish =
  let rec visit t k =
    match t with
    | Lift (id,v) -> visit v (fun action -> DoBind (Some id,None,action,k (Ref (id,[]))))
    | Apply (f,x) -> visit f (fun f -> visit x (fun x -> k (Apply (f,x))))
    | Field (x,name) -> visit x (fun x -> k (Field (x,name)))
    | Named (name,x) -> visit x (fun x -> k (Named (name,x)))
    | Typed (x,ty) -> visit x (fun x -> k (Typed (x,ty)))
    | Transport (a,b) -> visit a (fun a -> visit b (fun b -> k (Transport (a,b))))
    | Equality (a,b) -> visit a (fun a -> visit b (fun b -> k (Equality (a,b))))
    | Cons (a,b) -> visit a (fun a -> visit b (fun b -> k (Cons (a,b))))
    | Record (source,fields) ->
        let rec fields' source acc = function
          | [] -> k (Record (source,List.rev acc))
          | (n,x)::xs -> visit x (fun x -> fields' source ((n,x)::acc) xs) in
        (match source with
         | None -> fields' None [] fields
         | Some x -> visit x (fun x -> fields' (Some x) [] fields))
    | ListLit xs -> many xs (fun xs -> k (ListLit xs))
    | Anonymous xs -> many xs (fun xs -> k (Anonymous xs))
    | Match (gen,xs,alts) -> many xs (fun xs -> k (Match (gen,xs,alts)))
    | Conditional (p,c,a,b) -> visit c (fun c -> k (Conditional (p,c,a,b)))
    | _ -> k t
  and many xs k = match xs with
    | [] -> k []
    | x::xs -> visit x (fun v -> many xs (fun vs -> k (v::vs))) in
  visit syntax finish

let unit_value = Ref ("_root_.Unit.unit",[])

(* Keep do elements structured until we know the scope of every exit.
   In particular a return in a nested for must leave the whole do block,
   whereas break and continue target only the innermost loop. *)
type statement =
  | Action of term
  | Return of term
  | Stop of bool
  | Assign of string * bool * term
  | Let of string * bool * pattern * term option * bool * term * statement list option
  | Rec of helper list
  | Guard of string * string option * term * statement list * statement list
  | Switch of string * bool * term list * (pattern list * statement list) list
  | Loop of string * string option * pattern * term * statement list

let rec effects select statements =
  List.exists (fun s -> select s || match s with
    | Loop (_,_,_,_,body) | Let (_,_,_,_,_,_,Some body) -> effects select body
    | Guard (_,_,_,a,b) -> effects select a || effects select b
    | Switch (_,_,_,alts) -> List.exists (fun (_,body) -> effects select body) alts
    | _ -> false) statements

let writes vars stmts =
  List.filter (fun id -> effects (function Assign (x,_,_) -> x=id | _ -> false) stmts) vars

let rec falls_through = function
  | [] -> true
  | (Return _ | Stop _)::_ -> false
  | Guard (_,_,_,a,b)::rest -> (falls_through a || falls_through b) && falls_through rest
  | Switch (_,_,_,alts)::rest ->
      List.exists (fun (_,xs) -> falls_through xs) alts && falls_through rest
  | _::rest -> falls_through rest

(* Join points keep the continuation outside the branch's local scope.
   Only mutable variables written by the branch cross the join. *)
let expand_do statements =
  let rec sequence vars loop finish statements =
    let ret v = match loop with
      | None -> DoPure v
      | Some (ids,early) -> DoStep (ids,early,true,Some v) in
    let check id =
      if List.mem id vars then failwith ("cannot shadow mutable variable " ^ id) in
    let rec check_pattern = function
      | Literal _ | Rest -> ()
      | Alias (id,p) -> check id; check_pattern p
      | RecordPattern (fields,_) -> List.iter (fun (_,p) -> check_pattern p) fields
      | Pattern (id,[]) -> check id
      | Pattern (_,children) -> List.iter check_pattern children in
    let rec go = function
      | [] -> Option.value ~default:(DoPure unit_value) finish
      | stmt::rest ->
          let terminal () = if rest<>[] then failwith "unreachable do element" in
          let branch more xs = sequence vars loop more xs in
          let fork id flatten =
            if rest=[] then flatten finish
            else if not (falls_through [stmt]) then failwith "unreachable do element"
            else
              let ids = writes vars [stmt] in
              DoJoin (id,ids,flatten (Some (DoJump (id,ids))),go rest) in
          match stmt with
          | Action t -> with_lifts t (fun action ->
              if rest=[] && finish=None then DoAction action
              else DoBind (None,None,action,go rest))
          | Return t -> terminal (); with_lifts t ret
          | Stop done_ ->
              terminal ();
              (match loop with
               | None -> failwith "break or continue outside a loop"
               | Some (ids,early) -> DoStep (ids,early,done_,None))
          | Assign (id,bind,v) ->
              if not (List.mem id vars) then failwith ("not a mutable variable: " ^ id);
              with_lifts v (fun rhs -> DoAssign (id,bind,rhs,go rest))
          | Rec ds ->
              List.iter (fun d -> check d.short) ds;
              if rest=[] then failwith "expected another do element";
              LetRec (ds,go rest)
          | Let (key,mut,pat,ty,bind,v,fallback) ->
              check_pattern pat;
              if rest=[] && finish=None then failwith "expected another do element";
              let x,body = match pat,fallback with
                | Pattern (x,[]),None when ident x && not (String.contains x '.') ->
                    if mut && x="_" then failwith "expected mutable variable";
                    x,(if mut then sequence (vars @ [x]) loop finish rest else go rest)
                | _ when mut -> failwith "expected a single mutable variable"
                | _ ->
                    let tail = match fallback with
                      | Some f -> [[Pattern ("_",[])],branch finish f]
                      | None -> [] in
                    key,Match (true,[Ref (key,[])],([pat],go rest)::tail) in
              with_lifts v (fun v ->
                match bind,ty,body with
                | false,None,Match (gen,[Ref (source,[])],alts) when source=key -> Match (gen,[v],alts)
                | true,_,_ -> DoBind (Some x,ty,v,body)
                | _ -> LetIn (x,ty,v,body))
          | Guard (key,proof,cond,yes,no) ->
              Option.iter check proof;
              with_lifts cond (fun cond ->
                let choose a b = Conditional (proof,cond,a,b) in
                if no=[] && rest<>[] && not (falls_through yes) && proof=None then
                  choose (branch finish yes) (go rest)
                else if yes=[] && rest<>[] && not (falls_through no) && proof=None then
                  choose (go rest) (branch finish no)
                else if rest<>[] && writes vars [stmt]=[] &&
                        not (effects (function Return _ | Stop _ -> true | _ -> false) [stmt]) then
                  DoBind (None,None,choose (branch None yes) (branch None no),go rest)
                else fork key (fun more -> choose (branch more yes) (branch more no)))
          | Switch (key,gen,xs,alts) ->
              let rec lift acc = function
                | [] -> fork key (fun more -> Match (gen,List.rev acc,List.map (fun (ps,body) ->
                    List.iter check_pattern ps;
                    ps,branch more body) alts))
                | x::xs -> with_lifts x (fun x -> lift (x::acc) xs) in
              lift [] xs
          | Loop (key,proof,pat,source,body) ->
              check_pattern pat;
              Option.iter check proof;
              let ids = writes vars body in
              let early = effects (function Return _ -> true | _ -> false) body in
              let exit = if early then Some (key,ret (Ref (key,[]))) else None in
              let yield = DoStep (ids,early,false,None) in
              let step = sequence vars (Some (ids,early)) (Some yield) body in
              let item,step = match pat with
                | Pattern (id,[]) when ident id && not (String.contains id '.') -> id,step
                | _ -> key,Match (true,[Ref (key,[])],[[pat],step]) in
              with_lifts source (fun source -> DoFor {item;proof;source;ids;step;exit;rest=go rest})
    in go statements
  in sequence [] None None statements

let parse_alts st arity rhs =
  if peek st <> "|" then error st "expected a pattern alternative";
  let column = (current st).column in
  let rec loop acc =
    if peek st <> "|" || (current st).column < column then List.rev acc else begin
      (* Lean expands grouped alternatives to separate rows. Their
         bodies share syntax, but each row binds its own variables. *)
      let rec group acc =
        need st "|";
        let ps = comma_sep st pattern in
        if arity > 0 && List.length ps <> arity then error st "wrong number of patterns";
        if peek st="|" then group (ps::acc) else List.rev (ps::acc) in
      let rows = group [] in
      need st "=>";
      let body = rhs st in
      loop (List.fold_left (fun acc ps -> (ps,body)::acc) acc rows)
    end
  in loop []

(* Init.Notation.termIfLet expands to an ordered match. In a do
   block the same rows carry statements until expand_do has assigned
   their continuations, loop exits and mutable variables. *)
let if_let_rows p yes no = [[p],yes; [Pattern ("_",[])],no]

(* Commit only after recognizing the non-reserved option name. *)
let named_option st key default parse =
  if peek st="(" && st.pos+1<st.stop && (Iarray.get st.tokens (st.pos+1)).text=key then begin
    st.pos <- st.pos+2;
    need st ":=";
    let value = parse st in
    need st ")"; value
  end else default

let match_flag st key default =
  named_option st key default (fun st ->
    if eat st "true" then true else (need st "false"; false))

let default_priority = 1000

(* Init.Notation and Init.Meta. Offsets associate to the left and
   subtraction saturates at zero. Only the final extension entry needs
   to fit the small Nat representation supported by Compact.small. *)
let priority st =
  let rec atom () =
    match peek st with
    | "(" -> ignore (pop st); let n = expression () in need st ")"; n
    | "low" -> ignore (pop st); Z.of_int 100
    | "mid" -> ignore (pop st); Z.of_int 500
    | "default" -> ignore (pop st); Z.of_int default_priority
    | "high" -> ignore (pop st); Z.of_int 10000
    | n when number n ->
        (try Z.of_string (pop st) with Invalid_argument _ -> error st "invalid priority")
    | _ -> error st "expected priority"
  and expression () =
    let rec loop n =
      if eat st "+" then loop (Z.add n (atom ()))
      else if eat st "-" then loop (Z.max Z.zero (Z.sub n (atom ())))
      else n in
    loop (atom ()) in
  let n = expression () in
  if Z.gt n (Z.of_int 0xffffffff) then error st "priority exceeds compact reader range";
  Z.to_int n

(* Distinguish implicit dependent arrows from record literals without
   parsing the domain twice or consuming the following expression. *)
let implicit_arrow st =
  let rec scan i depth =
    if i+1 >= st.stop then false else
    match (Iarray.get st.tokens i).text with
    | "{" | "⦃" -> scan (i+1) (depth+1)
    | "}" | "⦄" when depth=1 ->
        List.mem (Iarray.get st.tokens (i+1)).text ["→";"->"]
    | "}" | "⦄" -> scan (i+1) (depth-1)
    | _ -> scan (i+1) depth in
  scan st.pos 0

let rec term st =
  match peek st with
  | ("{" | "⦃") when implicit_arrow st ->
      let kinds = ref [] in
      let bs = binders ~kinds st false in
      if not (eat st "→") then need st "->";
      pis ~kinds:(List.rev !kinds) bs (term st)
  | "show" ->
      ignore (pop st);
      let ty = term st in
      need st "from";
      Typed (term st,ty)
  | "return" -> ignore (pop st); do_return st
  | "nomatch" -> ignore (pop st); Match (true,[term st],[])
  | "do" -> ignore (pop st); expand_do (do_statements st)
  | "←" | "<-" ->
      let id = "$lift" ^ string_of_int st.pos in
      ignore (pop st); Lift (id,term st)
  | "fun" | "λ" ->
      ignore (pop st);
      if peek st="|" then equation_body st else fun_binders st
  | "if" when st.pos+1 < st.stop && (Iarray.get st.tokens (st.pos+1)).text="let" ->
      st.pos <- st.pos+2;
      let p = pattern st in need st ":=";
      let value = term st in need st "then";
      let yes = term st in need st "else";
      Match (true,[value],if_let_rows p yes (term st))
  | "if" ->
      ignore (pop st);
      let proof =
        if st.pos+1 < st.stop && (Iarray.get st.tokens (st.pos+1)).text = ":" then
          let x = name st in need st ":"; Some x
        else None in
      let condition = term st in need st "then";
      let yes = term st in need st "else"; Conditional (proof,condition,yes,term st)
  | "∃" | "∀" | "forall" ->
      let exists = pop st = "∃" in
      (* Init.BinderPredicates expands a restricted existential with
         conjunction and a restricted universal with implication. *)
      let kinds = ref [] in
      let bs,predicate =
        if peek st="(" || (not exists && List.mem (peek st) ["{";"⦃";"["]) then
          binders ~kinds ~quantified:true st false,None
        else if st.pos+1 < st.stop && List.mem (Iarray.get st.tokens (st.pos+1)).text
            ["<";"≤";"<=";">";"≥";">=";"≠";"∈";"∉"] then begin
          let id = name st in
          let id = if id="_" then "$quant" ^ string_of_int st.pos else id in
          let pred = binary ~first:(Ref (id,[])) st 50 in
          [id,Some BinderType],Some pred
        end else
          let xs,ty = typed_vars ~quantified:true st in
          List.map (fun x -> x,Some ty) xs,None in
      need st ",";
      let body = term st in
      let body = match predicate with
        | None -> body
        | Some pred when exists -> Apply (Apply (Ref ("_root_.And",[]),pred),body)
        | Some pred -> Forall (Env.Explicit,"_",pred,body) in
      if exists then List.fold_right (fun (x,ty) b ->
        Apply (Ref ("_root_.Exists",[]),Lambda (false,x,ty,b))) bs body
      else pis ~kinds:(List.rev !kinds) bs body
  | "let" | "have" ->
      let start = current st in
      ignore (pop st);
      if start.text="let" && eat st "rec" then let_rec st start term
      else begin
        let p = pattern st in
        let ty = annotation st in need st ":=";
        let v = before_next st start in
        let body = term st in
        match p with
        | Pattern (x,[]) when ident x && not (String.contains x '.') -> LetIn (x,ty,v,body)
        | _ ->
            let v = match ty with None -> v | Some ty -> Typed (v,ty) in
            Match (true,[v],[[p],body])
      end
  | "by" ->
      ignore (pop st);
      incr st.proofs;
      let id = "_proof_" ^ string_of_int !(st.proofs) in
      ProofBlock (id,tactic st)
  | "match" ->
      ignore (pop st);
      let gen = match_flag st "generalizing" true in
      let xs = comma_sep st term in
      need st "with";
      Match (gen,xs,alternatives st (List.length xs))
  | _ ->
      let x = binary st 0 in
      if eat st "→" || eat st "->" then begin
        let body = term st in
        (* Lean.Elab.Binders.elabDepArrow. In front of an arrow a
           bracketed group of identifiers introduces a telescope. *)
        let rec names acc = function
          | Apply (f,Ref (id,[])) when not (String.contains id '.') -> names (id::acc) f
          | Ref (id,[]) when not (String.contains id '.') -> id::acc
          | _ -> [] in
        match x with
        | Typed (ids,ty) when names [] ids <> [] ->
            List.fold_right (fun id b -> Forall (Env.Explicit,id,ty,b)) (names [] ids) body
        | _ -> Forall (Env.Explicit,"_",x,body)
      end else x

(* A newline at the original indentation can end a let value or
   change goal. Deeper continuations are part of the same expression. *)
and block st (start:token) =
  let rec ending i =
    if i = st.stop then i else
    let t = Iarray.get st.tokens i in
    if t.line > start.line && t.column <= start.column then i else ending (i+1) in
  {st with stop=ending st.pos}

(* Bound each do element by layout before parsing its expression.
   Branches have their own indentation and may end before an else. *)
and do_statements st =
  let boundary () = match peek st with
    | "" | ")" | "]" | "}" | "," | "|" | "else" -> true
    | _ -> false in
  if boundary () then error st "expected do element";
  let column = (current st).column in
  let rec sequence () =
    let start = current st in
    let rec extend sub =
      if sub.stop>=st.stop then sub else
      let t = Iarray.get st.tokens sub.stop in
      if t.column<>column then sub else
      match start.text,t.text with
      | "if","else" | "match","|" ->
          let tail = block {st with pos=sub.stop+1} t in
          extend {sub with stop=tail.stop}
      | _ -> sub in
    let sub = extend (block st start) in
    let more () =
      st.pos <- sub.pos;
      let sep = eat st ";" in
      if boundary () then false
      else if sep then true
      else (current st).line > start.line && (current st).column = column in
    let next stmt = if more () then stmt :: sequence () else [stmt] in
    let key = "$do" ^ string_of_int sub.pos in
    let ahead () = if sub.pos+1 < sub.stop then (Iarray.get sub.tokens (sub.pos+1)).text else "" in
    let proof () = if ahead ()=":" then (let id = name sub in need sub ":"; Some id) else None in
    let before delimiter parse =
      let rec boundary i depth =
        if i=sub.stop then error sub ("expected " ^ delimiter) else
        match (Iarray.get sub.tokens i).text with
        | s when s=delimiter && depth=0 -> i
        | "(" | "[" | "#[" | "{" | "⟨" -> boundary (i+1) (depth+1)
        | ")" | "]" | "}" | "⟩" -> boundary (i+1) (depth-1)
        | _ -> boundary (i+1) depth in
      let slice = {sub with stop=boundary sub.pos 0} in
      let v = parse slice in
      sub.pos <- slice.pos;
      need sub delimiter; v in
    match peek sub with
    | "for" ->
        ignore (pop sub);
        let h = proof () in
        let p = before "in" pattern in
        let xs = before "do" term in
        let body = do_statements sub in
        next (Loop (key,h,p,xs,body))
    | "break" | "continue" -> next (Stop (pop sub="break"))
    | "let" when ahead ()="rec" ->
        sub.pos <- sub.pos+2;
        next (Rec (comma_sep sub helper))
    | "let" | "have" ->
        let mut = pop sub="let" && eat sub "mut" in
        let pat = pattern sub in
        let ty = annotation sub in
        let bind = eat sub "←" || eat sub "<-" in
        if not bind then need sub ":=";
        let v = term sub in
        let fallback = if eat sub "|" then Some (do_statements sub) else None in
        next (Let (key,mut,pat,ty,bind,v,fallback))
    | "return" ->
        ignore (pop sub);
        next (Return (return_value sub))
    | "if" when ahead ()="let" ->
        sub.pos <- sub.pos+2;
        let p = pattern sub in
        let value =
          if eat sub ":=" then term sub
          else if peek sub="←" || peek sub="<-" then term sub
          else error sub "expected := or ←" in
        need sub "then";
        let yes = do_statements sub in
        let no = if eat sub "else" then do_statements sub else [] in
        next (Switch (key,false,[value],if_let_rows p yes no))
    | "if" | "unless" ->
        let unless = pop sub = "unless" in
        let h = proof () in
        let cond = if unless then before "do" term else
          let t = term sub in need sub "then"; t in
        let yes = do_statements sub in
        let no = if not unless && eat sub "else" then do_statements sub else [] in
        next (if unless then Guard (key,h,cond,no,yes) else Guard (key,h,cond,yes,no))
    | "match" ->
        ignore (pop sub);
        let dep = match_flag sub "dependent" false in
        let gen = dep && match_flag sub "generalizing" true in
        let xs = comma_sep sub term in
        need sub "with";
        next (Switch (key,gen,xs,parse_alts sub (List.length xs) do_statements))
    | id when ident id && List.mem (ahead ()) [":=";"←";"<-"] ->
        let id = name sub in
        let bind = pop sub<>":=" in
        next (Assign (id,bind,term sub))
    | _ -> next (Action (term sub))
  in sequence ()

and return_value st =
  match peek st with
  | "" | ";" | ")" | "else" | "|" | "," -> unit_value
  | _ -> term st

and do_return st = with_lifts (return_value st) (fun v -> DoPure v)

and before_next st start =
  let sub = block st start in
  let value = term sub in
  st.pos <- sub.pos;
  if not (eat st ";") && (st.pos <> sub.stop || st.pos = st.stop) then
    error st "expected semicolon or next line";
  value

and alternatives st arity = parse_alts st arity term

and tactic_start st = function
  | "injection" | "trivial" | "contradiction" | "simp" | "simpa" | "simp_all" | "rcases" | "rintro" | "obtain" | "rw" | "change" | "show" | "cases" | "induction" | "exact" | "intro" | "intros" | "assumption"
  | "rfl" | "refine" | "apply" | "constructor" | "left" | "right"
  | "by_cases" | "split" | "unfold" | "rename_i"
  | "have" | "let" | "decide" | "exfalso" -> true
  | s -> Option.is_some (st.tactics s)

(* A bullet owns its indented block. Nested tactic calls can only
   consume goals in that block, even when the next bullet is empty. *)
and subgoals st start =
  if eat st "<;>" || eat st "all_goals" then begin
    (* A semicolon after the right tactic belongs to the outer script.
       Only an explicit group can put a sequence in every branch. *)
    let sub = block st start in
    let rec ending i depth =
      if i>=sub.stop then sub.stop else
      match (Iarray.get sub.tokens i).text with
      | ";" | ")" when depth=0 -> i
      | "(" | "[" | "#[" | "{" | "⟨" -> ending (i+1) (depth+1)
      | ")" | "]" | "}" | "⟩" -> ending (i+1) (depth-1)
      | _ -> ending (i+1) depth in
    let sub = {sub with stop=ending sub.pos 0} in
    let script = tactic sub in
    st.pos <- sub.pos;
    Each script
  end else
  let () = ignore (eat st ";") in
  let rec blocks acc =
    if peek st = "·" then begin
      let bullet = current st in
      ignore (pop st);
      let sub = block st bullet in
      let script = tactic sub in
      if peek sub <> "" then error sub "unexpected tactic in goal";
      st.pos <- sub.pos;
      blocks (script::acc)
    end else if tactic_start st (peek st) && (current st).column >= start.column then
      let script = tactic st in blocks (script::acc)
    else List.rev acc
  in Scripts (blocks [])

and tactic st =
  match peek st with
  | "(" ->
      ignore (pop st);
      let body = tactic st in
      need st ")"; body
  | "trivial" -> ignore (pop st); Trivial
  | "contradiction" -> ignore (pop st); Contradiction
  | "injection" ->
      ignore (pop st);
      let h = name st in
      let rec ids () =
        let id = name st in
        id :: (if ident (peek st) && not (tactic_start st (peek st)) then ids () else []) in
      let names = if eat st "with" then ids () else [] in
      ignore (eat st ";");
      Injection (h,names,if tactic_start st (peek st) then Some (tactic st) else None)
  | "rcases" | "rintro" | "obtain" ->
      let start = current st in
      (* Lexer columns count the two bytes of a bullet. Its script
         continues one byte to the left on the next indented line. *)
      let start = if st.pos>0 && (Iarray.get st.tokens (st.pos-1)).text="·"
        then {start with column=start.column-1} else start in
      let kind = pop st in
      let rec destruct st =
        let explicit = eat st "@" in
        if eat st "⟨" then begin
          let fields = if peek st="⟩" then [] else comma_sep st alternatives in
          need st "⟩"; RTuple (explicit,fields)
        end else if explicit then error st "expected tuple after @"
        else if eat st "(" then begin
          let p = alternatives st in
          let ty = annotation st in need st ")";
          (match ty with None -> p | Some t -> RTyped (p,t))
        end else if eat st "-" then RClear else RName (name st)
      and alternatives st =
        let rec loop acc =
          let p = destruct st in
          if eat st "|" then loop (p::acc) else
          if acc=[] then p else RAlts (List.rev (p::acc)) in
        loop [] in
      let finish v ps = Rcases (v,ps,subgoals st start) in
      (match kind with
        | "rintro" ->
            let sub = block st start in
            let rec args acc = match peek sub with
              | "" | ";" | "<;>" | "·" -> List.rev acc
              | s when s<>"rfl" && tactic_start st s -> List.rev acc
              | "(" ->
                  ignore (pop sub);
                  let rec group ps =
                    let p = alternatives sub in
                    match peek sub with
                    | ")" | ":" -> p::ps
                    | _ -> group (p::ps) in
                  let ps = group [] in
                  let ty = annotation sub in need sub ")";
                  let typed p = match ty with None -> p | Some t -> RTyped (p,t) in
                  args (List.map typed ps @ acc)
              | _ -> let p = destruct sub in args (p::acc) in
            let ps = args [] in
            if ps=[] then error st "expected introduction pattern";
            st.pos <- sub.pos; finish None ps
        | "obtain" ->
            let pat = if peek st=":" then RName "this" else alternatives st in
            let ty = annotation st in
            if eat st ":=" then begin
              let sub = block st start in
              let v = term sub in st.pos <- sub.pos;
              finish (Some (match ty with None -> v | Some t -> Typed (v,t))) [pat]
            end else begin
              let id = "$obtain" ^ string_of_int st.pos in
              match ty,subgoals st start with
              | Some t,Scripts (proof::rest) ->
                  LetIn (id,Some t,proof,Rcases (Some (Ref (id,[])),[pat],Scripts rest))
              | _ -> error st "obtain needs a value or a type and proof"
            end
        | _ ->
            let p = term st in need st "with";
            let pat = alternatives st in finish (Some p) [pat])
  | "simp" | "simpa" | "simp_all" ->
      let kind = pop st in
      let only = eat st "only" in
      let ids = if eat st "[" then begin
        let ids = comma_sep st (fun st ->
          if eat st "*" then AllHyps else
          if eat st "-" then Erase (name st) else
          let backward = eat st "←" || eat st "<-" in
          Use (backward,term st)) in need st "]"; ids
      end else [] in
      if kind="simpa" then
        Simpa (only,ids,if eat st "using" || eat st "using!" then Some (term st) else None)
      else
      let loc = if kind="simp" && eat st "at" then Some (name st) else None in
      ignore (eat st ";");
      let terminal = not (tactic_start st (peek st)) in
      let loc = Option.map (fun id -> id,terminal) loc in
      let next = if terminal then Refl else tactic st in
      if kind="simp_all" then SimpAll (only,ids,next) else Simp (only,ids,loc,next)
  | "decide" -> ignore (pop st); Decide
  | "unfold" | "rename_i" ->
      let kind = pop st in
      let id = name st in ignore (eat st ";");
      if kind="unfold" then Unfold (id,tactic st) else Rename (id,tactic st)
  | "by_cases" | "split" ->
      let start = current st in
      let cond = if pop st = "split" then None else
        let id = if st.pos+1 < st.stop && (Iarray.get st.tokens (st.pos+1)).text = ":"
          then (let id = name st in need st ":"; id) else "h" in
        let sub = block st start in
        let p = term sub in st.pos <- sub.pos; Some (id,p) in
      (match subgoals st start with
       | Each next -> SplitIf (cond,next,next)
       | Scripts [yes;no] -> SplitIf (cond,yes,no)
       | _ -> error st "expected two case proofs")
  | "have" | "let" ->
      let start = current st in
      ignore (pop st);
      if start.text="let" && eat st "rec" then let_rec st start tactic
      else
      let x = if peek st = ":" then "this" else name st in
      let ty = annotation st in need st ":=";
      let proof = before_next st start in
      LetIn (x,ty,proof,tactic st)
  | "constructor" | "left" | "right" | "exfalso" | "apply" | "refine" ->
      let start = current st in
      let kind = pop st in
      let skeleton = match kind with
        | "constructor" | "left" -> Select 0
        | "right" -> Select 1
        | "exfalso" -> Complete (Ref ("_root_.False.elim",[]))
        | _ ->
            let sub = block st start in
            let x = term sub in st.pos <- sub.pos;
            if kind="apply" then Complete x else x in
      Refine (skeleton,subgoals st start)
  | "rfl" -> ignore (pop st); Refl
  | "exact" -> ignore (pop st); term st
  | "assumption" -> ignore (pop st); Assumption
  | "change" | "show" ->
      (* Inside a focused goal both tactics require the same conversion. *)
      let start = current st in
      ignore (pop st);
      let goal = before_next st start in
      Change (goal,tactic st)
  | "cases" | "induction" ->
      let start = current st in
      let induction = pop st = "induction" in
      let sub = block st start in
      let major = term sub in
      st.pos <- sub.pos;
      let generalized =
        if induction && eat st "generalizing" then begin
          let rec names acc =
            if st.pos < sub.stop && peek st <> "with" && ident (peek st) then
              let id = name st in names (id::acc)
            else List.rev acc in
          let ids = names [] in
          if ids = [] then error st "expected a variable to generalize";
          ids
        end else [] in
      if not (eat st "with") then begin
        let first = induction,major,generalized in
        match subgoals st start with
        | Each (CaseGoals (rest,Scripts [])) ->
            CaseGoals (first::rest,subgoals st start)
        | goals -> CaseGoals ([first],goals)
      end else
      let column = (current st).column in
      let rec loop acc =
        if peek st <> "|" || (current st).column < column then List.rev acc
        else begin
          ignore (pop st);
          let rec group () =
            let p = pattern st in p :: (if eat st "|" then group () else []) in
          let ps = group () in
          need st "=>";
          let body = tactic st in
          loop (List.fold_left (fun acc p -> ([p],body)::acc) acc ps)
        end
      in
      let alts = loop [] in
      if alts = [] then error st "missing tactic alternatives";
      Cases (induction,major,generalized,alts)
  | "rw" ->
      ignore (pop st); need st "[";
      let rules = comma_sep st (fun st ->
        let rev = eat st "←" in
        rev,term st) in
      need st "]";
      ignore (eat st ";");
      let next = match peek st with
        | s when tactic_start st s -> tactic st
        | _ -> Refl
      in Rewrite (rules,next)
  | "intro" | "intros" ->
      let all = pop st = "intros" in
      let rec vars acc = match peek st with
        | s when s=";" || s="<;>" || tactic_start st s -> List.rev acc
        | _ -> vars ((name st,None)::acc)
      in
      let args = vars [] in
      ignore (eat st ";" || eat st "<;>");
      if all && args=[] then Intros (tactic st) else lambdas args (tactic st)
  | keyword ->
      match st.tactics keyword with
      | None -> error st "unsupported tactic"
      | Some (Witnesses discharge) ->
          let start = current st in
          ignore (pop st);
          let sub = block st start in
          let custom =
            if discharge = Use && peek sub = "(" && sub.pos + 2 < sub.stop &&
               (Iarray.get sub.tokens (sub.pos+1)).text = "discharger" &&
               (Iarray.get sub.tokens (sub.pos+2)).text = ":=" then begin
              ignore (pop sub); need sub "discharger"; need sub ":=";
              let script = if eat sub "skip" then None else Some (tactic sub) in
              need sub ")";
              Some script
            end else None in
          let witnesses = comma_sep sub term in
          st.pos <- sub.pos;
          let tail, scripts = match custom,subgoals st start with
            | Some (Some script),goals -> DischargeProp script,goals
            | Some None,goals -> Hole,goals
            | None,Scripts [] ->
                Hole,Scripts [begin match discharge with
                  | Trivial -> Trivial
                  | Use -> UseDischarger
                end]
            | None,goals -> Hole,goals in
          Refine (Anonymous (witnesses @ [tail]),scripts)

and binary ?first st min_prec =
  let rec more lhs =
    let op,prec,right = match peek st with
      (* Init.Notation and Init.Control.Basic use these binding powers.
         A lazy right operand is wrapped below, after parsing it. *)
      | "<|" -> "<|",0,true | "|>" -> "|>",0,false
      | "↔" -> "Iff",20,true | "<|>" -> "HOrElse.hOrElse",20,true
      | "∨" -> "Or",30,true | "∧" -> "And",35,true
      | "||" -> "Bool.or",30,false | "&&" -> "Bool.and",35,false
      | "<||>" -> "orM",30,true | "<&&>" -> "andM",35,true
      | "×" -> "Prod",35,true | "×'" -> "PProd",35,true
      | "⊕" -> "Sum",30,true | "⊕'" -> "PSum",30,true
      | "=" -> "=",50,false | "≠" -> "Ne",50,false
      | "==" -> "BEq.beq",50,false | "!=" -> "bne",50,false
      | "<" -> "LT.lt",50,false | ">" -> "GT.gt",50,false
      | "≤" | "<=" -> "LE.le",50,false | "≥" | ">=" -> "GE.ge",50,false
      | "∈" -> "∈",50,false | "∉" -> "∉",50,false | "∣" -> "Dvd.dvd",50,false
      | ">>=" -> "Bind.bind",55,false | "=<<" -> "Bind.bindLeft",55,true
      | ">=>" -> "Bind.kleisliRight",55,true | "<=<" -> "Bind.kleisliLeft",55,true
      | "|||" -> "HOr.hOr",55,false | "^^^" -> "HXor.hXor",58,false
      | "&&&" -> "HAnd.hAnd",60,false | ">>" -> "HAndThen.hAndThen",60,true
      | "<*>" -> "Seq.seq",60,false | "<*" -> "SeqLeft.seqLeft",60,false
      | "*>" -> "SeqRight.seqRight",60,false
      | "+" -> "Add.add",65,false | "-" -> "Sub.sub",65,false
      | "++" -> "HAppend.hAppend",65,false | "::" -> "::",67,true
      | "*" -> "Mul.mul",70,false | "/" -> "HDiv.hDiv",70,false | "%" -> "Mod.mod",70,false
      | "▸" -> "▸",75,true
      | "<<<" -> "HShiftLeft.hShiftLeft",75,false | ">>>" -> "HShiftRight.hShiftRight",75,false
      | "^" -> "HPow.hPow",80,true | "∘" -> "Function.comp",90,true
      | "<$>" -> "Functor.map",100,true
      | _ -> "",-1,false
    in
    if prec < min_prec then lhs else begin
      ignore (pop st);
      if op="|>" && peek st="." && adjacent st then begin
        ignore (pop st);
        if not (adjacent st) then error st "expected a field after |>.";
        let parts = if number (peek st) then [pop st] else String.split_on_char '.' (name st) in
        let x = List.fold_left (fun r p -> Field (r,p)) lhs parts in
        more (app (projections x))
      end else
      let rhs = if op="<|" then term st else match peek st with
        | "do" | "match" | "∀" | "forall" | "∃" | "if" | "fun" | "let" | "by" -> term st
        | _ -> binary st (if right then prec else prec+1) in
      let f s x y = Apply (Apply (Ref ("_root_." ^ s,[]),x),y) in
      more (match op with
        | "<|" -> Apply (lhs,rhs) | "|>" -> Apply (rhs,lhs)
        | "HOrElse.hOrElse" | "HAndThen.hAndThen" | "Seq.seq" | "SeqLeft.seqLeft" | "SeqRight.seqRight" ->
            f op lhs (Lambda (false,"_",Some (Ref ("_root_.Unit",[])),rhs))
        | "∈" -> f "Membership.mem" rhs lhs
        | "∉" -> Apply (Ref ("_root_.Not",[]),f "Membership.mem" rhs lhs)
        | "▸" -> Transport (lhs,rhs)
        | "=" -> Equality (lhs,rhs) | "::" -> Cons (lhs,rhs)
        | "Prod" ->
            (match lhs with
             | Typed (Ref (id,[]),ty) ->
                 Apply (Ref ("_root_.Sigma",[]),Lambda (false,id,Some ty,rhs))
             | _ -> f op lhs rhs)
        | "GT.gt" -> f "LT.lt" rhs lhs | "GE.ge" -> f "LE.le" rhs lhs
        | _ -> f op lhs rhs)
    end
  and projections f = match peek st with
    (* Init.GetElem macros. Whitespace distinguishes indexing from
       applying a function to a list literal. Resolve through the class
       so user instances and dependent validity predicates still work. *)
    | "[" when adjacent st ->
        ignore (pop st);
        let i = term st in
        need st "]";
        let call name = Apply (Apply (Ref ("_root_." ^ name,[]),f),i) in
        let v = match peek st with
          | ("?"|"!") as suffix when adjacent st ->
              ignore (pop st); call ("GetElem?.getElem" ^ suffix)
          | _ ->
              let h = if adjacent st && eat st "'" then atom st else Bounds in
              Apply (call "GetElem.getElem",h) in
        projections v
    | "." when adjacent st ->
        ignore (pop st);
        let parts = if number (peek st) then [pop st] else String.split_on_char '.' (name st) in
        projections (List.fold_left (fun r part -> Field (r,part)) f parts)
    | _ -> f
  and argument () = projections (atom st)
  and app f = match peek st with
    | "(" when st.pos+2 < st.stop && (Iarray.get st.tokens (st.pos+2)).text=":=" ->
        need st "(";
        let id = name st in need st ":=";
        let value = term st in need st ")";
        app (Apply (f,Named (id,value)))
    | "do" | "fun" | "λ" -> Apply (f,term st)
    | "·" when st.dots<>None -> app (Apply (f,argument ()))
    | "∈" | "∉" | "∣" | "∘" | "←" | "<-" | "×" | "×'" | "⊕" | "⊕'" | "→" | "->" | "with" | "generalizing" | "in" | "where" | "inductive" | "end"
    | "↔" | "∧" | "∨" | "≠" | "≤" | "≥" | "⟩" | "›" | "⦄" | "▸" | "·" | "then" | "else" | "from" -> f
    | s when s = "(" || s = "{" || s = "[" || s = "#[" || s = "." || s = "@" || s = "?_" || literal s || ident s || number s -> app (Apply (f,argument ()))
    | _ -> f
  in more (match first with Some lhs -> lhs | None -> app (argument ()))

(* Init.Meta.Defs.expandInterpolatedStrChunks applies the conversion
   to literals and terms alike, then left-folds the nonempty pieces. *)
and interpolate st ty fn =
  let parts = match (current st).interpolation with
    | Some xs -> ignore (pop st); xs
    | None -> error st "expected an interpolated string" in
  let global n = Ref ("_root_." ^ n,[]) in
  let convert = function
    | Lit s -> Apply (global fn,Text s)
    | Embedded tokens ->
        let sub = {st with tokens;pos=0;stop=Iarray.length tokens-1} in
        let arg = term sub in
        if peek sub<>"" then error sub "unexpected token in interpolation";
        Apply (global fn,arg) in
  match parts with
  | [] -> assert false
  | p::ps ->
      let body = List.fold_left (fun left p ->
        Apply (Apply (global "Append.append",left),convert p)) (convert p) ps in
      Typed (body,global ty)

and atom st = match pop st with
  | "s!" -> interpolate st "String" "ToString.toString"
  | "f!" -> interpolate st "Std.Format" "Std.ToFormat.format"
  | "m!" -> interpolate st "Lean.MessageData" "Lean.ToMessageData.toMessageData"
  | ("throwError" | "throwErrorAt") as op ->
      let fn = Ref ("_root_.Lean." ^ op,[]) in
      let fn = if op="throwErrorAt" then Apply (fn,atom st) else fn in
      let msg = if (current st).interpolation<>None then
          interpolate st "Lean.MessageData" "Lean.ToMessageData.toMessageData"
        else match term st with
          | Text _ as t -> Apply (Ref ("_root_.Lean.ToMessageData.toMessageData",[]),t)
          | t -> t in
      Apply (fn,msg)
  | ("panic!" | "unreachable!") as op ->
      let tok = Iarray.get st.tokens (st.pos-1) in
      let msg = if op="panic!" then term st else Text "unreachable code has been reached" in
      Panic (tok.line,tok.column-1,msg)
  | "?_" -> Hole
  | "⟨" ->
      let xs = if peek st = "⟩" then [] else comma_sep st term in
      need st "⟩"; Anonymous xs
  | "∅" -> Ref ("_root_.EmptyCollection.emptyCollection",[])
  | "~~~" -> Apply (Ref ("_root_.Complement.complement",[]),binary st 100)
  | "-" -> Apply (Ref ("_root_.Neg.neg",[]),binary st 75)
  | "¬" -> Apply (Ref ("_root_.Not",[]),binary st 40)
  | "!" -> Apply (Ref ("_root_.Bool.not",[]),binary st 40)
  | "decide" -> Ref ("_root_.Decidable.decide",[])
  | "(" when eat st ")" -> unit_value
  | "·" ->
      (match st.dots with
       | None -> error st "anonymous placeholder outside parentheses"
       | Some n -> incr n; Ref ("$dot" ^ string_of_int !n,[]))
  | "(" ->
      (* Lean.Elab.BuiltinNotation.expandCDot? and slean-elab's
         builtin_notation.rs. Parentheses, tuples and type ascriptions
         delimit the placeholders. Respect source order before macros
         such as > and |> reverse the operands. *)
      let outer = st and count = ref 0 in
      let st = {st with dots=Some count} in
      let rec tuple () =
        let x = term st in
        if eat st "," then Apply (Apply (Ref ("_root_.Prod.mk",[]),x),tuple ())
        else x in
      let x = tuple () in
      let x = if eat st ":" then Typed (x,term st) else x in
      need st ")";
      outer.pos <- st.pos;
      let rec wrap i body =
        if i=0 then body else
        wrap (i-1) (Lambda (false,"$dot" ^ string_of_int i,None,body)) in
      wrap !count x
  | "." -> Dot (name st)
  | "{" ->
      let source =
        if peek st = "(" || (st.pos+1 < st.stop && (Iarray.get st.tokens (st.pos+1)).text="with")
        then (let base = term st in need st "with"; Some base)
        else None in
      let rec fields acc =
        if peek st="}" || peek st=":" then List.rev acc else
        let start = current st in
        let x = name st in
        let v = if eat st ":=" then begin
          let sub = block st start in
          let value = term sub in
          st.pos <- sub.pos;
          value
        end else Ref (x,[]) in
        let acc = (x,v)::acc in
        if eat st "," || (current st).line > start.line then fields acc else List.rev acc in
      let record = Record (source,fields []) in
      let value = if eat st ":" then Typed (record,term st) else record in
      need st "}"; value
  | "[" ->
      if eat st "]" then ListLit [] else
      let first = if peek st=":" then None else Some (term st) in
      if eat st ":" then begin
        let start = Option.value ~default:(Numeral Z.zero) first in
        let stop = term st in
        let step,positive = if eat st ":" then term st,Decide
          else Numeral Z.one,Ref ("_root_.Nat.zero_lt_one",[]) in
        need st "]";
        List.fold_left (fun f x -> Apply (f,x)) (Ref ("_root_.Std.Legacy.Range.mk",[]))
          [start;stop;step;positive]
      end else
        let rest = if eat st "," then sequence_lit st term else (need st "]"; []) in
        ListLit (Option.get first :: rest)
  | "#[" ->
      (* Init.Data.Array.Basic expands #[a,b] to List.toArray [a,b]. *)
      Apply (Ref ("_root_.List.toArray",[]),ListLit (sequence_lit st term))
  | "@" -> let s = name st in Explicit (s,levels st level)
  | "Prop" -> Universe Zero
  | "Sort" -> Universe (level st)
  | "Type" ->
      let s = peek st in
      let u = match s with
        | "×" | "×'" | "⊕" | "⊕'" | "→" | "where" | "inductive" | "end" -> Level.Zero
        | _ when s="(" || number s || ident s -> level st
        | _ -> Level.Zero
      in
      Universe (Succ u)
  | "rfl" -> TermRefl
  | s when String.starts_with ~prefix:"\"" s -> Text (String.sub s 1 (String.length s-2))
  | "‹" -> let ty = term st in need st "›"; Typed (Assumption,ty)
  | "nat_lit" ->
      if not (number (peek st)) then error st "expected natural literal";
      RawNat (Z.of_string (pop st))
  | s when number s ->
      let n = Numeral (Z.of_string s) in
      if peek st<>"#" then n else begin
        let require_adjacent () =
          if not (adjacent st) then error st "unexpected space in bitvector literal" in
        require_adjacent (); ignore (pop st); require_adjacent ();
        let width = atom st in
        Apply (Apply (Ref ("_root_.BitVec.ofNat",[]),width),n)
      end
  | s when literal s && s.[0]='`' -> quoted_name s
  | s when literal s && s.[0]='\'' -> Character (character s)
  | "decl_name%" -> DeclName
  | s when ident s -> Ref (identifier s,levels st level)
  | _ -> error st "expected term"

and annotation st = if eat st ":" then Some (term st) else None

and typed_vars ?(defaults=false) ?(omitted=false) ?(quantified=false) st =
  let rec vars xs =
    if peek st = ":" || (defaults && peek st = ":=") || (omitted && peek st="}") ||
       (quantified && List.mem (peek st) [",";"}";"⦄";")"]) then List.rev xs
    else vars (name st::xs) in
  let xs = vars [name st] in
  let ty = annotation st in
  if defaults && eat st ":=" then begin
    if peek st = "by" then error st "unsupported tactic default";
    xs,Optional (ty,term st)
  end else match ty with
    | Some t -> xs,t
    | None when quantified -> xs,BinderType
    | None when omitted -> xs,Hole
    | None -> error st "expected binder type"

and binders ?kinds ?(defaults=false) ?(omitted=defaults) ?(quantified=false) st bare =
  let remember kind = Option.iter (fun ks -> ks := kind :: !ks) kinds in
  let rec loop acc =
    if peek st = "[" && Option.is_some kinds then begin
      ignore (pop st);
      let x = if st.pos+1 < st.stop && (Iarray.get st.tokens (st.pos+1)).text = ":"
        then (let x = name st in need st ":"; x)
        else "$instance" ^ string_of_int st.pos in
      let ty = term st in need st "]";
      remember Env.Instance;
      loop ((x,Some ty)::acc)
    end else if List.mem (peek st) ["(";"{";"⦃"] then begin
      let close,kind = match pop st with
        | "{" -> "}",Env.Implicit
        | "⦃" -> "⦄",Env.Strict
        | _ -> ")",Env.Explicit in
      let xs,ty = typed_vars ~quantified ~omitted:(omitted && close="}") ~defaults:(defaults && close=")") st in
      need st close;
      loop (List.fold_left (fun acc x ->
        remember kind;
        (x,Some ty)::acc) acc xs)
    end else if bare && ident (peek st) then begin
      let x = name st in let t = annotation st in
      remember Env.Explicit;
      loop ((x,t)::acc)
    end else List.rev acc
  in loop []

(* Lean.Elab.Binders.expandFunBinders and slean-elab/src/binders.rs.
   Put all lambda binders outside the matches, preserving the result
   type expected by applications with multiple pattern arguments. *)
and fun_binders st =
  let rec collect bs patterns =
    let add names ty inst =
      collect (List.fold_left (fun bs n -> (n,ty,inst)::bs) bs names) patterns in
    let pattern_binder () =
      let id = "$arg" ^ string_of_int st.pos in
      let p = pattern_atom st in
      match p with
      | Pattern (x,[]) when ident x && not (String.contains x '.') -> add [x] None false
      | _ -> collect ((id,None,false)::bs) ((id,p)::patterns) in
    match peek st with
    | ":" | "=>" ->
        if bs=[] then error st "expected lambda binder";
        let common = annotation st in
        need st "=>";
        let body = term st in
        let body = List.fold_left (fun b (id,p) ->
          Match (true,[Ref (id,[])],[[p],b])) body patterns in
        List.fold_left (fun b (id,ty,inst) ->
          let ty = if ty=None then common else ty in
          Lambda (inst,id,ty,b)) body bs
    | "(" ->
        let rec typed i = i<st.stop &&
          let s = (Iarray.get st.tokens i).text in
          s=":" || (ident s && s<>"⟨" && typed (i+1)) in
        if typed (st.pos+1) then begin
          ignore (pop st);
          let names,ty = typed_vars st in
          need st ")"; add names (Some ty) false
        end else pattern_binder ()
    | "⟨" -> pattern_binder ()
    | "{" ->
        ignore (pop st);
        let names,ty = typed_vars ~omitted:true st in
        need st "}"; add names (if ty=Hole then None else Some ty) false
    | "[" ->
        ignore (pop st);
        let id = if st.pos+1<st.stop && (Iarray.get st.tokens (st.pos+1)).text=":"
          then (let n = name st in need st ":"; n)
          else "$instance" ^ string_of_int st.pos in
        let ty = term st in need st "]"; add [id] (Some ty) true
    | _ -> add [name st] None false
  in collect [] []

and equation_body st =
  let alts = alternatives st 0 in
  let n = List.length (fst (List.hd alts)) in
  if List.exists (fun (ps,_) -> List.length ps <> n) alts then
    error st "inconsistent equation arity";
  let vs = List.init n (fun i -> "$eq" ^ string_of_int i) in
  lambdas (List.map (fun v -> v,None) vs)
    (Match (true,List.map (fun v -> Ref (v,[])) vs,alts))

and helper st =
  let short = name st in
  if short = "_" || String.contains short '.' then error st "expected a local function name";
  let ks = ref [] in
  let bs = binders ~kinds:ks ~defaults:true st false in
  let kinds = List.fold_left (fun acc k -> Env.cons k acc) [] !ks in
  let signature_ = Option.map (pis ~kinds bs) (annotation st) in
  let body = if peek st="|" then equation_body st else (need st ":="; term st) in
  {short;signature_;implementation=lambdas ~kinds bs body;kinds}

and let_rec st start parse =
  let sub = block st start in
  let helpers = comma_sep sub helper in
  st.pos <- sub.pos;
  if not (eat st ";") && (st.pos <> sub.stop || st.pos = st.stop) then
    error st "expected the body of let rec";
  LetRec (helpers,parse st)

(* Lean.Elab.Binders.expandWhereDecls. An equation may start at the
   same column as its name. Separate sibling helpers by layout. *)
let where_decls st body =
  if not (eat st "where") then body else
  let rec loop acc =
    if peek st="" then LetRec (List.rev acc,body) else
    let start = current st in
    let rec ending i =
      if i >= st.stop then st.stop else
      let t = Iarray.get st.tokens i in
      if t.line > start.line && t.column <= start.column && t.text<>"|" then i
      else ending (i+1) in
    let sub = {st with stop=ending (st.pos+1)} in
    let d = helper sub in
    st.pos <- sub.pos;
    if not (eat st ";") && st.pos <> sub.stop then error st "unexpected token in where";
    loop (d::acc)
  in loop []

(* A field ends at the next line at the same indentation, or at a
   semicolon. A deeper line continues its type or implementation. *)
let field_block ?field_kinds st parse =
  let rec fields acc =
    if peek st = "" then List.rev acc else
    let start = current st in
    let close = match field_kinds with
      | None -> None
      | Some ks ->
          let kind,close =
            if eat st "[" then Env.Instance,Some "]"
            else if eat st "{" then Env.Implicit,Some "}"
            else Env.Explicit,None in
          ks := kind :: !ks;
          close in
    let x = name st in
    let rec ending i =
      if i = st.stop then i else
      let t = Iarray.get st.tokens i in
      if t.text = ";" || (t.line > start.line && t.column <= start.column) then i
      else ending (i+1) in
    let stop = ending st.pos in
    let sub = {st with stop} in
    let v = parse sub in
    Option.iter (need sub) close;
    if sub.pos <> stop then error sub "unexpected token in field";
    st.pos <- stop;
    ignore (eat st ";");
    fields ((x,v)::acc)
  in fields []

let inductive st kind =
  need st kind;
  let type_name = name st in
  let universes = levels st name in
  let kinds = ref [] in
  let bs = binders ~kinds st false in
  let parameters = List.fold_left (fun ks k -> Env.cons k ks) [] !kinds in
  let arity = List.length bs in
  let infer_result = peek st <> ":" in
  let result = Option.value (annotation st) ~default:(Universe (Succ Zero)) in
  let signature = pis ~kinds:parameters bs result in
  let own_type =
    let us = List.map (fun u -> Level.Param u) universes in
    List.fold_left (fun t (p,_) -> Apply (t,Ref (p,[]))) (Explicit (type_name,us)) bs in
  (* Lean.Parser.Command.inductive makes the marker optional even
     before a constructor list. A structure needs it to start fields. *)
  let marked = eat st "where" || eat st ":=" in
  let rec constructors acc =
    if not (eat st "|") then List.split (List.rev acc) else
    let ctor = type_name ^ "." ^ name st in
    let kinds = ref [] in
    let args = binders ~kinds st false in
    let target = Option.value (annotation st) ~default:own_type in
    let kinds = List.fold_left (fun ks k -> Env.cons k ks) [] !kinds in
    constructors (((ctor,pis ~kinds:parameters bs (pis ~kinds args target)),kinds)::acc)
  in
  if kind = "inductive" then
    let constructors,ctor_binders = constructors [] in
    {type_name;universes;arity;parameters;infer_result;signature;constructors;ctor_binders;projections=[];field_binders=[];defaults=[]}
  else
    let field_kinds = ref [] in
    let fields = if not marked then [] else field_block ~field_kinds st (fun st ->
      let kinds = ref [] in
      let args = binders ~kinds st false in
      let kinds = List.fold_left (fun ks k -> Env.cons k ks) [] !kinds in
      let ty = Option.map (pis ~kinds args) (annotation st) in
      let value = if eat st ":=" then Some (lambdas ~kinds args (term st)) else None in
      let ty = match ty,value with
        | Some t,_ -> t
        | None,Some v -> Inferred v
        | _ -> error st "expected field type or default" in
      ty,value,kinds) in
    let field_binders = List.map (fun (_,(_,_,ks)) -> ks) fields in
    let projections = List.map fst fields in
    if List.length projections <> List.length (List.sort_uniq String.compare projections)
    then error st "duplicate structure field";
    let defaults = List.filter_map (fun (n,(_,v,_)) -> Option.map (fun x -> n,x) v) fields in
    let args = List.map (fun (n,(ty,_,_)) -> n,Some ty) fields in
    let kinds = List.fold_left (fun ks k -> Env.cons k ks) [] !field_kinds in
    let ctor = type_name ^ ".mk",pis ~kinds:parameters bs (pis ~kinds args own_type) in
    {type_name;universes;arity;parameters;infer_result;signature;constructors=[ctor];ctor_binders=[kinds];projections;field_binders;defaults}

(* Conservative for shadowed references. Sequence traversal explicitly
   since the level callback discovers universe parameters in source order. *)
let reference_rank ?(patterns=false) ?(free=false) ?(record=fun () -> ()) ?argument ?(helper=fun _ f -> f ()) ?(level=ignore) ?(simp=fun () -> ()) reference =
  (* Only the dependency graph inside a local block needs lexical
     shadowing. Module scheduling deliberately overestimates reads. *)
  let bound = ref [] in
  let lookup id =
    if not free then reference id else
    let head = match String.index_opt id '.' with None -> id | Some i -> String.sub id 0 i in
    if List.mem head !bound then 0 else reference id in
  let rec variables acc = function
    | Literal _ | Rest -> acc
    | Alias (id,p) -> variables (id::acc) p
    | RecordPattern (fields,_) -> List.fold_left (fun acc (_,p) -> variables acc p) acc fields
    | Pattern (s,[]) -> s::acc
    | Pattern (_,ps) -> List.fold_left variables acc ps in
  let rec pattern = function
    | Literal s when not free && String.starts_with ~prefix:"``" s ->
        (match quoted_name s with ResolvedName id -> reference id | _ -> assert false)
    | Literal _ | Rest -> 0
    | Alias (_,p) -> pattern p
    | RecordPattern (fields,_) -> List.fold_left (fun k (_,p) -> max k (pattern p)) 0 fields
    | Pattern (s,ps) ->
        let k = if patterns then reference s else 0 in
        List.fold_left (fun k p -> max k (pattern p)) k ps in
  let rec rank = function
    | Ref (name,us) | Explicit (name,us) -> List.iter level us; lookup name
    | Record (source,fields) -> record (); List.fold_left (fun n (_,v) -> max n (rank v)) (optional source) fields
    | Typed (x,t) -> let k = rank x in max k (rank t)
    | Panic (_,_,msg) -> max (reference "_root_.panicWithPosWithDecl") (rank msg)
    | DoAssign (id,_,v,b) -> max (lookup id) (max (rank v) (rank b))
    | DoStep (ids,_,_,v) ->
        List.fold_left (fun k id -> max k (lookup id)) (optional v) ids
    | DoJump (id,ids) -> List.fold_left (fun k n -> max k (lookup n)) (lookup id) ids
    | DoJoin (id,_,body,rest) -> max (under (Some id) body) (rank rest)
    | DoFor {item;proof;source;ids=_;step;exit;rest} ->
        let source = rank source in
        let saved = !bound in
        if free then bound := item :: Option.to_list proof @ !bound;
        let body = rank step in
        bound := saved;
        let early = match exit with None -> 0 | Some (n,e) -> under (Some n) e in
        let call = if proof=None then "_root_.ForIn.forIn" else "_root_.ForIn'.forIn'" in
        max (reference call) (max source (max body (max early (rank rest))))
    | DoBind (name,ty,x,b) ->
        let i = optional ty in let j = rank x in let k = under name b in
        max (reference "_root_.Bind.bind") (max i (max j k))
    | DoPure v -> max (reference "_root_.Pure.pure") (rank v)
    | Lift (_,v) | DoAction v -> max (reference "_root_.liftM") (rank v)
    | Named (_,v) | Inferred v -> rank v
    | Optional (ty,v) -> let k = optional ty in max (reference "_root_.optParam") (max k (rank v))
    | Field (x,part) -> max (rank x) (reference ("." ^ part))
    | Universe u -> level u; 0
    | ResolvedName id -> if free then 0 else reference id
    (* Lean.Meta.mkNoConfusion looks up a ctorIdx by receiver type.
       With genCtorIdx disabled this can be an ordinary definition in
       a later layer than the inductive. *)
    | Trivial | Contradiction -> reference ".ctorIdx"
    | TermRefl -> reference "_root_.rfl"
    | UseDischarger | BinderType | NameLit _ | DeclName | Character _ | Bounds | Text _ | RawNat _ | Numeral _ | Refl | Assumption | Dot _ | Hole | Select _ | Decide -> 0
    | Conditional (name,x,y,z) -> let k = rank x in let j = under name y in max k (max j (under name z))
    | SplitIf (p,x,y) ->
        max (Option.fold ~none:0 ~some:(fun (_,p) -> rank p) p) (if x==y then rank x else max (rank x) (rank y))
    | Unfold (id,x) -> max (reference id) (rank x)
    | DischargeProp x | Intros x | ProofBlock (_,x) | Rename (_,x) | Complete x -> rank x
    | CaseGoals (steps,goals) ->
        let k = List.fold_left (fun n (_,x,_) -> max n (rank x)) 0 steps in
        let xs = match goals with Each y -> [y] | Scripts xs -> xs in
        List.fold_left (fun n y -> max n (rank y)) k xs
    | Refine (x,goals) ->
        let xs = match goals with Each y -> [y] | Scripts xs -> xs in
        List.fold_left (fun n y -> max n (rank y)) (rank x) xs
    | (Simp (only,ids,_,_) | Simpa (only,ids,_) | SimpAll (only,ids,_)) as script ->
        if not only then simp ();
        let k = match script with
          | Simp (_,_,_,next) | SimpAll (_,_,next) -> rank next
          | Simpa (_,_,proof) -> optional proof
          | _ -> assert false in
        List.fold_left (fun k -> function
          | AllHyps -> k
          | Erase id -> max k (reference id)
          | Use (_,proof) -> max k (rank proof)) k ids
    | Injection (id,ids,next) ->
        let h = max (lookup id) (reference ".ctorIdx") in
        let saved = !bound in
        if free then bound := ids @ !bound;
        let k = optional next in bound := saved; max h k
    | Rcases (v,ps,goals) ->
        let k = optional v in
        let rec visit k = function
          | RName s -> if free then bound := s::!bound; k
          | RClear -> k
          | RTyped (p,ty) -> visit (max k (rank ty)) p
          | RTuple (_,ps) | RAlts ps -> List.fold_left visit k ps in
        let saved = !bound in
        let k = List.fold_left visit k ps in
        let xs = match goals with Each y -> [y] | Scripts xs -> xs in
        let result = List.fold_left (fun n y -> max n (rank y)) k xs in
        bound := saved; result
    | Rewrite (rules,next) ->
        List.fold_left (fun k (_,x) -> max k (rank x)) (rank next) rules
    | Anonymous xs | ListLit xs -> List.fold_left (fun k x -> max k (rank x)) 0 xs
    | Cases (_,x,_,alts) ->
        List.fold_left (fun k (ps,rhs) -> max k (branch ps rhs)) (rank x) alts
    | Match (_,xs,alts) ->
        let k = List.fold_left (fun k x -> max k (rank x)) 0 xs in
        List.fold_left (fun k (ps,rhs) ->
          List.fold_left (fun k p -> max k (pattern p)) (max k (branch ps rhs)) ps) k alts
    | Apply (x,y) ->
        (match argument with None -> () | Some f -> f x y);
        let k = rank x in max k (rank y)
    | Transport (x,y) | Change (x,y) | Cons (x,y) | Equality (x,y) ->
        let k = rank x in max k (rank y)
    | Forall (_,id,x,y) -> let k = rank x in max k (under (Some id) y)
    | Lambda (_,id,ty,b) -> let k = optional ty in max k (under (Some id) b)
    | LetRec (ds,b) ->
        let saved = !bound in
        if free then bound := List.fold_left (fun acc d -> d.short::acc) !bound ds;
        let k = List.fold_left (fun k d ->
          let l = helper d.short (fun () ->
            let t = optional d.signature_ in max t (rank d.implementation)) in
          max k l) 0 ds in
        let k = max k (rank b) in bound := saved; k
    | LetIn (id,ty,v,b) -> let k = optional ty in let j = rank v in max k (max j (under (Some id) b))
  and under name body =
    match name with
    | Some id when free ->
        let saved = !bound in bound := id::saved;
        let k = rank body in bound := saved; k
    | _ -> rank body
  and branch ps body =
    if not free then rank body else
    let saved = !bound in bound := List.fold_left variables saved ps;
    let k = rank body in bound := saved; k
  and optional = function None -> 0 | Some t -> rank t in
  rank

(* Instance fields can introduce a matcher or a proof hidden inside
   a synthesized dictionary. Reserve names in source order so repeated
   elaboration of a field reuses its slot. *)
let instance_helpers kind value proofs =
  let matches = ref 0 and proofs = ref proofs in
  let next counter prefix = incr counter; prefix ^ string_of_int !counter in
  let rec fields = function
    | Lambda (_,_,_,body) -> fields body
    | Record (_,fields_) -> List.concat_map (fun (_,t) -> fields t) fields_
    | Match (_,[_],(_::_ as rows)) as t when List.for_all (function
        | [Pattern (_,[])],_ -> true | _ -> false) rows -> [auxiliary ~site:t (next matches "match_")]
    | Apply (Ref (("inferInstanceAs" | "_root_.inferInstanceAs"),_),_) as t ->
        [auxiliary ~site:t (next proofs "_proof_")]
    | _ -> [] in
  match kind,value with
  | "instance",Some t -> fields t
  | _ -> []

(* Reserve the generated names and positions before any parallel
   elaboration starts. Nested helpers inherit their enclosing name. *)
let helper_names value =
  let names = ref [] and prefix = ref "" in
  let helper name visit =
    let saved = !prefix in
    let id = saved ^ name in
    names := auxiliary id :: !names;
    prefix := id ^ ".";
    let rank = visit () in
    prefix := saved;
    rank in
  let sites = ref 0 in
  Option.iter (fun v -> ignore (reference_rank ~record:(fun () -> incr sites) ~helper (fun _ -> 0) v)) value;
  !names,!sites

(* Lean keeps auxiliaries of non-exposed public declarations private.
   A private parent already carries the module's private prefix. *)
let helper_parent (cmd:command) =
  if cmd.scope.owner<>None && cmd.scope.public && not cmd.scope.expose && cmd.kind<>"instance" then
    Scope.private_name cmd.scope cmd.name
  else cmd.name

let anonymous (cmd:command) =
  cmd.kind="instance" && (cmd.name="" ||
    String.starts_with ~prefix:"$anon" (List.hd (List.rev (String.split_on_char '.' cmd.name))))

let command ~documented ~match_pattern ~protected_ ~visibility ~expose ~inline_attr ~simp_attr st =
  let scope = Scope.empty and instance_priority = default_priority in
  let line = (current st).line in
  let cmd = match peek st with
    | "#" ->
        ignore (pop st);
        if not (adjacent st) then error st "expected #eval";
        need st "eval";
        if visibility<>None || protected_ || expose || match_pattern ||
           simp_attr<>None || inline_attr<>None then error st "modifier on #eval";
        let value = Some (term st) in
        {scope;visibility=Some false;protected_;match_pattern;documented;expose;
         simp_attr;instance_priority;auxiliaries=fst (helper_names value);record_sites=0;abbrev=false;inline_attr;
         noncomputable=false;kind="#eval";name="$eval" ^ string_of_int st.pos;
         line;params=[];binders=[];ty=None;value;inductives=[]}
    | "structure" | "class" | "inductive" | "mutual" ->
        let mutual = eat st "mutual" in
        let kind = if mutual then "inductive" else peek st in
        let first = inductive st kind in
        let rec more acc =
          if eat st "end" then List.rev acc else
          let d = inductive st "inductive" in more (d::acc)
        in
        let inductives = if mutual then more [first] else [first] in
        {scope;visibility;protected_;match_pattern;documented;expose;simp_attr;instance_priority;auxiliaries=[];record_sites=0;abbrev=false;inline_attr;noncomputable=false;kind;name=first.type_name;params=first.universes;
         binders=[];ty=None;value=None;line;inductives}
    | "variable" ->
        ignore (pop st);
        let kinds = ref [] in
        let bs = binders ~kinds ~omitted:true st false in
        if bs = [] then error st "expected variable binders";
        {scope;visibility;protected_;match_pattern;documented;expose;simp_attr;instance_priority;auxiliaries=[];record_sites=0;abbrev=false;inline_attr;noncomputable=false;kind="variable";name="variable";line;params=[];binders=List.rev !kinds;
         ty=Some (pis bs (Universe Level.Zero));value=None;inductives=[]}
    | _ ->
        let noncomputable = eat st "noncomputable" in
        let kind = pop st in
        let instance_priority = if kind="instance" then
          named_option st "priority" default_priority priority else default_priority in
        let abbrev = kind="abbrev" in
        let kind,expose = if abbrev then "def",true else kind,expose in
        let visibility,decl_name =
          if kind="example" then begin
            if protected_ || expose || match_pattern || simp_attr<>None || inline_attr<>None then
              error st "unsupported modifier on example";
            Some (visibility=Some true),"$example" ^ string_of_int st.pos
          end else visibility,(if kind="instance" && not (ident (peek st)) then "" else name st) in
        let params = levels st name in
        let kinds = ref [] in
        let bs = binders ~kinds ~defaults:true st false in
        let metadata = List.fold_left (fun ks k -> Env.cons k ks) [] !kinds in
        let wrap = lambdas ~kinds:metadata in
        let ty = Option.map (pis ~kinds:metadata bs) (annotation st) in
        let value = if kind = "axiom" then None else if peek st = "|" then begin
          let body = equation_body st in Some (wrap bs (where_decls st body))
        end else if eat st "where" then begin
          let fields = field_block st (fun st ->
            let args = binders st true in
            if peek st="|" then lambdas args (equation_body st)
            else (need st ":="; lambdas args (term st))) in
          Some (wrap bs (Record (None,fields)))
        end else begin
          need st ":=";
          let body = term st in
          Some (wrap bs (where_decls st body))
        end in
        let helpers,record_sites = helper_names value in
        let auxiliaries = instance_helpers kind value !(st.proofs) @ helpers in
        (* Reserve one slot per proof block before parallel elaboration.
           The actual number depends on visibility and the inferred type. *)
        let auxiliaries = if kind="def" || kind="instance" || kind="example" then
            List.init !(st.proofs) (fun i -> auxiliary ("_proof_" ^ string_of_int (i+1))) @ auxiliaries
          else auxiliaries in
        {scope;visibility;protected_;match_pattern;documented;expose;simp_attr;instance_priority;auxiliaries;record_sites;abbrev;inline_attr;noncomputable;kind;name=decl_name;line;params;binders=metadata;ty;value;inductives=[]}
  in
  if peek st <> "" then error st "unexpected token";
  cmd

let boundaries tokens first =
  let mutual = ref false and starts = ref [] in
  Iarray.iteri (fun i t ->
    let at j = if j<first then "" else (Iarray.get tokens j).text in
    (* A comma-separated attribute list belongs to the declaration
       following it. Do not consume an ordinary list ending in ]. *)
    let rec attribute j =
      if at j="[" && at (j-1)="@" then Some (j-1)
      else if at j="," || number (at j) || ident (at j) then attribute (j-1)
      else None in
    let rec modifiers j =
      match at (j-1) with
      | "private" | "public" | "protected" -> modifiers (j-1)
      | "]" -> (match attribute (j-2) with Some k -> modifiers k | None -> j)
      | _ -> j in
    let start () = starts := (if t.text="" then i else modifiers i) :: !starts in
    if i >= first then match t.text with
    | "" -> start ()
    | "#" when not !mutual && i+1 < Iarray.length tokens && at (i+1)="eval" -> start ()
    | "mutual" when not !mutual -> start (); mutual := true
    | "end" when !mutual -> mutual := false
    | ("def"|"example") when i > 0 && (Iarray.get tokens (i-1)).text = "noncomputable" -> ()
    | "set_option" | "export" | "add_decl_doc" | "deriving" | "namespace" | "open" | "section" | "end" | "import" | "universe" | "variable" | "include" | "omit"
    | "structure" | "class" | "def" | "example" | "abbrev" | "instance" | "axiom" | "theorem" | "opaque" | "inductive" | "noncomputable"
      when not !mutual -> start ()
    | _ -> ()) tokens;
  Iarray.of_list (List.rev !starts)

(* Lean.Parser.Module and Lean.Elab.Import. Return the first tokens of
   the body in reverse order. In particular "public" and "meta" may
   introduce either an import or the first declaration. *)
let parse_header token buf =
  let current = ref (token buf) in
  let take () = let t = !current in current := token buf; t in
  let accept s = if !current.text=s then Some (take ()) else None in
  let error msg = failwith (Printf.sprintf "%d:%d: %s near %S"
      !current.line !current.column msg !current.text) in
  let modular = Option.is_some (accept "module") in
  let initial = Option.is_none (accept "prelude") in
  let rec imports acc =
    let public = accept "public" in
    let meta = accept "meta" in
    if Option.is_some (accept "import") then begin
      if not modular && (public<>None || meta<>None) then error "modified imports require module";
      let all = Option.is_some (accept "all") in
      if all && (public<>None || not modular) then error "import all requires a private module import";
      if not (ident !current.text) then error "expected module name";
      let t = take () in
      let spec = Module_header.{id=t.text;exported=public<>None || not modular;all;meta=meta<>None} in
      imports ((t.line,spec)::acc)
    end else
      let prefix = Option.to_list meta @ Option.to_list public in
      modular,initial,List.rev acc,prefix,!current in
  imports []

let header buf = parse_header (raw Header) buf

let read buf =
  let modular,initial,imports,prefix,first = parse_header (fun b -> next b) buf in
  let rec go acc t =
    if t.text="" then Iarray.of_list (List.rev (t::acc))
    else
      let t = match t.text with
        | "panic!" | "unreachable!" -> {t with column=1+scalar_column buf t}
        | _ -> t in
      let acc = push_token acc t in
      go acc (next ~history:acc buf) in
  let tokens = go prefix first in
  modular,initial,imports,{tactics=Tactic_syntax.core;tokens;pos=0;stop=Iarray.length tokens - 1;dots=None;proofs=ref 0}

(* Generated declarations travel through the same scheduling, visibility
   and module writer paths as explicit instances. *)
let deriving_classes = ["DecidableEq";"Inhabited";"BEq";"ReflBEq";"LawfulBEq";"Repr";"Hashable"]
let derived kind = String.starts_with ~prefix:"derive" kind
let instance_command kind = kind="instance" || derived kind
let derived_names kind owner name = match kind with
  | "deriveRepr" -> [name ^ ".repr"]
  | "deriveHashable" -> [name ^ ".hash"]
  | "deriveBEq" -> [name ^ ".beq"]
  | "deriveInhabited" -> [name ^ ".default"]
  | "deriveEnumDecidableEq" ->
      [owner ^ ".ofNat";owner ^ ".ofNat_ctorIdx";name ^ "._proof_1";name ^ "._proof_2"]
  | _ -> []

let derive_kind cls (t:inductive) =
  if cls="DecidableEq" && t.arity=0 && t.constructors<>[] &&
     List.for_all (function _,Forall _ -> false | _ -> true) t.constructors
  then "deriveEnumDecidableEq" else "derive" ^ cls

let derived_owner cmd = match cmd.ty with
  | Some (Ref (s,_)) -> Scope.strip s
  | _ -> assert false

type item =
  | Enter of string | Section of string * bool option * bool | End of string
  | Open of string list
  | Hiding of string * string list
  | Selective of string * (string * string) list * bool
  | Export of string * string list
  | AddDoc of string
  | Within of item
  | Universes of string list | Include of bool * string list
  | Setting of string * bool
  | LeanLimit of string * Z.t
  | Derive of int * string list
  | Declaration of command

(* Choose a standalone Init fragment from parsed references. Syntax in
   comments and strings must not change the imported axiom set. *)
type prelude = Core | Loops | Ranges

let prelude items =
  let level = ref Core in
  let mention = function
    | "_root_.Std.Legacy.Range.mk" -> level := Ranges; 0
    | "_root_.ForIn.forIn" | "_root_.ForIn'.forIn'" ->
        if !level=Core then level := Loops;
        0
    | _ -> 0 in
  let scan t = ignore (reference_rank mention t) in
  let rec visit = function
    | Within item -> visit item
    | Declaration d ->
        Option.iter scan d.ty;
        Option.iter scan d.value;
        List.iter (fun i -> scan i.signature; List.iter (fun (_,t) -> scan t) i.constructors) d.inductives
    | _ -> () in
  Iarray.iter visit items;
  !level

let body ?pool ~jobs source =
  let tokens = source.tokens in
  let starts = boundaries tokens source.pos in
  if Iarray.get starts 0 <> source.pos then error source "expected a native command";
  let spans = Iarray.init (Iarray.length starts-1) (fun i ->
    {tactics=source.tactics;tokens;pos=Iarray.get starts i;stop=Iarray.get starts (i+1);dots=None;proofs=ref 0}) in
  Parallel.init ?pool ~jobs ~grain:1 (Iarray.length spans) (fun i ->
    let st = Iarray.get spans i in
    let documented = (current st).documented in
    let optional () = if peek st = "" then "" else name st in
    let simp_attr = ref None and match_pattern = ref false in
    let rec modifiers visibility expose inline_attr =
      match peek st with
      | ("private" | "public") as id ->
          if visibility<>None then error st "duplicate visibility modifier";
          ignore (pop st); modifiers (Some (id="public")) expose inline_attr
      | "@" ->
          ignore (pop st); need st "[";
          let attributes = comma_sep st (fun st ->
            match peek st with
            | "simp" ->
                ignore (pop st);
                if !simp_attr<>None then error st "duplicate simp attribute";
                let priority = match peek st with
                  | "," | "]" -> default_priority
                  | _ -> priority st in
                simp_attr := Some priority; `Simp
            | "match_pattern" -> ignore (pop st); match_pattern := true; `MatchPattern
            | "expose" -> ignore (pop st); `Expose
            | "inline" -> ignore (pop st); `Inline Env.Inline
            | "noinline" -> ignore (pop st); `Inline Env.NoInline
            | "macro_inline" -> ignore (pop st); `Inline Env.MacroInline
            | "inline_if_reduce" -> ignore (pop st); `Inline Env.InlineIfReduce
            | "always_inline" -> ignore (pop st); `Inline Env.AlwaysInline
            | _ -> error st "unsupported declaration attribute") in
          need st "]";
          (* EnumAttributes.addEntry uses the last value supplied. *)
          let expose,inline_attr = List.fold_left (fun (e,a) -> function
            | `Expose -> true,a | `Inline k -> e,Some k | `Simp | `MatchPattern -> e,a) (expose,inline_attr) attributes in
          modifiers visibility expose inline_attr
      | _ -> visibility,expose,inline_attr in
    let visibility,expose,inline_attr = modifiers None false None in
    let protected_ = eat st "protected" in
    if protected_ && not (List.mem (peek st)
        ["def";"abbrev";"theorem";"opaque";"axiom";"noncomputable";"instance";"inductive";"structure";"class"])
      then error st "expected declaration after protected";
    let ids terminator =
      let rec loop acc =
        if peek st=terminator || (terminator="" && peek st="in") then
          (if acc=[] then error st "expected identifier"; List.rev acc)
        else let id = name st in loop (id::acc) in
      loop [] in
    let selected () =
      need st "("; let ns = ids ")" in need st ")"; ns in
    if !match_pattern && not (List.mem (peek st) ["def";"abbrev";"noncomputable";"instance"])
      then error st "match_pattern requires a definition";
    if !simp_attr<>None && not (List.mem (peek st) ["theorem";"def";"abbrev";"noncomputable"])
      then error st "simp attribute requires a theorem or definition";
    if inline_attr<>None && not (List.mem (peek st)
        ["def";"opaque";"abbrev";"instance";"noncomputable"]) then
      error st "inline attribute requires a definition";
    let item = match peek st with
      | "set_option" ->
          ignore (pop st);
          let key = name st in
          if key="maxRecDepth" || key="maxHeartbeats" then begin
            (* These limits refer to Lean's own elaborator. Preserve
               scoped command syntax without changing LeanOx fuel. *)
            if not (number (peek st)) then error st "expected a natural number";
            let n = try Z.of_string (pop st) with Invalid_argument _ ->
              error st "invalid resource limit" in
            LeanLimit (key,n)
          end else begin
            if key<>"autoImplicit" && key<>"genCtorIdx" && key<>"doc.verso" && not (String.starts_with ~prefix:"linter." key)
            then error st "unsupported option";
            let on = if eat st "true" then true else (need st "false"; false) in
            Setting (key,on)
          end
      | "deriving" ->
          let line = (current st).line in
          ignore (pop st);
          let classes = comma_sep st (fun st ->
            match peek st with
            | cls when List.mem cls deriving_classes -> pop st
            | _ -> error st "unsupported deriving class") in
          Derive (line,classes)
      | "namespace" -> ignore (pop st); Enter (name st)
      | "section" -> ignore (pop st); Section (optional (),visibility,expose)
      | "end" -> ignore (pop st); End (optional ())
      | "open" ->
          ignore (pop st);
          if peek st="scoped" then error st "unsupported scoped extensions";
          let ns = name st in
          (match peek st with
           | "(" -> Selective (ns,List.map (fun id -> id,id) (selected ()),false)
           | "hiding" -> ignore (pop st); Hiding (ns,ids "")
           | "renaming" ->
               ignore (pop st);
               let pairs = comma_sep st (fun st ->
                 let from = name st in
                 if not (eat st "->") then need st "→";
                 from,name st) in
               Selective (ns,pairs,true)
           | "" | "in" -> Open [ns]
           | _ -> Open (ns::ids ""))
      | "export" ->
          ignore (pop st); let ns = name st in Export (ns,selected ())
      | "add_decl_doc" ->
          if Option.is_none documented then error st "expected documentation comment";
          ignore (pop st); AddDoc (name st)
      | "universe" | "include" | "omit" ->
          let keyword = pop st in
          let names = ids "" in
          if keyword="universe" then Universes names else Include (keyword="include",names)
      | "import" -> error st "imports must precede declarations"
      | _ -> Declaration (command ~documented ~match_pattern:!match_pattern ~protected_ ~visibility ~expose ~inline_attr ~simp_attr:!simp_attr st) in
    let item = match item with
      | (Setting _ | LeanLimit _ | Open _ | Hiding _ | Selective _ | Include _ | Universes _) when eat st "in" ->
          Within item
      | _ -> item in
    if peek st <> "" then error st "unexpected token";
    item)

let scoped ?(env=Env.of_list ~last_id:0 []) ?(on_exports=ignore) ~module_name ~owner ~private_imports ~exists items =
  let scope = ref {Scope.empty with module_name;owner;private_imports;public=owner=None} and stack = ref [] in
  let declared = Hashtbl.create 16 in
  let namespaces = Hashtbl.create 16 in
  let known id = Hashtbl.mem namespaces id || exists id in
  let rec register name = match String.rindex_opt name '.' with
    | None -> ()
    | Some i ->
        let prefix = String.sub name 0 i in
        if not (Hashtbl.mem namespaces prefix) then begin
          Hashtbl.add namespaces prefix (); register prefix
        end in
  (* Resolve against the source prefix before jobs are scheduled. This
     also checks unused names in open and export commands. *)
  let available = Hashtbl.create 32 and exports = ref [] in
  let documented = Hashtbl.create 8 in
  let record name = Hashtbl.replace available name (); register name in
  let contains n = Hashtbl.mem available n || Env.Names.mem n env.names ||
    Env.Names.mem n env.quote_only in
  let namespaces ns =
    match Scope.namespaces !scope known ns with
    | [] -> failwith ("unknown namespace " ^ ns)
    | choices -> choices in
  let unique ns = match namespaces ns with
    | [n] -> n | _ -> failwith ("ambiguous namespace " ^ ns) in
  let member spaces id =
    let find ns =
      let key = ns ^ "." ^ id in
      if contains key then Some key else Scope.resolve ~env !scope contains key in
    match List.filter_map find spaces with
    | [name] -> name
    | [] -> failwith ("unknown declaration " ^ id ^ " in " ^ String.concat ", " spaces)
    | _ -> failwith ("ambiguous declaration " ^ id) in
  let open_ decl = scope := {!scope with opened=decl::!scope.opened} in
  let push id = stack := (id,!scope)::!stack in
  (* Only lexical settings expire. Exports persist across end and in. *)
  let restore (outer:Scope.t) = scope := {outer with aliases= !scope.aliases} in
  let pop id = match !stack with
    | (actual,outer)::rest when id = "" || actual = id ->
        stack := rest; restore outer
    | _ -> failwith ("unmatched end " ^ id) in
  let commands = Dynarray.create () in
  let before = ref None in
  Iarray.iter (fun item ->
    let temporary,item = match item with
      | Within inner ->
          if !before=None then before := Some !scope;
          true,inner
      | (Section _ | Enter _ | End _ | Derive _) when !before<>None ->
          failwith "expected declaration after in"
      | _ -> false,item in
    (match item with
    | Within _ -> assert false
    | Enter id ->
        List.iter (fun part -> push part; scope := Scope.enter !scope part;
          register (Scope.prefix !scope)) (String.split_on_char '.' id)
    | Section (id,visibility,expose) ->
        push id;
        scope := {!scope with public=Option.value ~default:!scope.public visibility;
                              expose=expose || !scope.expose}
    | End id -> List.iter pop (List.rev (String.split_on_char '.' id))
    | Open ids ->
        List.iter (fun id ->
          List.iter (fun n -> open_ (Simple (n ^ ".",[]))) (namespaces id)) ids
    | Hiding (ns,ids) ->
        let n = unique ns in
        List.iter (fun id -> ignore (member [n] id)) ids;
        open_ (Simple (n ^ ".",ids))
    | Selective (ns,pairs,rename) ->
        let spaces = if rename then [unique ns] else namespaces ns in
        List.iter (fun (id,target) -> open_ (Explicit (target,member spaces id))) pairs
    | AddDoc id ->
        (* Comments carry no kernel data. Still enforce the command's
           target, which must be local and previously undocumented. *)
        (match Scope.resolve ~env !scope contains id with
         | Some n when Hashtbl.mem available n ->
             if Hashtbl.mem documented n then failwith ("duplicate documentation for " ^ id);
             Hashtbl.add documented n ()
         | _ -> failwith ("expected local declaration for add_decl_doc " ^ id))
    | Export (ns,ids) ->
        let spaces = namespaces ns in
        let prefix = Scope.prefix !scope in
        if List.map (fun n -> n ^ ".") spaces=[prefix] then failwith "invalid self export";
        let pairs = List.map (fun id -> prefix ^ id,member spaces id) ids in
        List.iter (fun ((id,_) as pair) ->
          register id;
          exports := pair :: !exports;
          scope := Scope.export !scope pair) pairs
    | Universes ids ->
        List.iter (fun u ->
          if List.mem u !scope.universes then failwith ("duplicate universe " ^ u);
          scope := {!scope with universes = !scope.universes @ [u]}) ids
    | Include (add,ids) ->
        List.iter (fun n ->
          if not (List.mem n !scope.variables) then failwith ("unknown section variable " ^ n)) ids;
        let update selected previous =
          let rest = List.filter (fun n -> not (List.mem n ids)) previous in
          if selected then ids @ rest else rest in
        scope := {!scope with included=update add !scope.included;
                              omitted=update (not add) !scope.omitted}
    | Setting ("doc.verso",verso) -> scope := {!scope with verso}
    | Setting ("autoImplicit",auto) -> scope := {!scope with auto}
    | Setting ("genCtorIdx",gen_ctor_idx) -> scope := {!scope with gen_ctor_idx}
    | Setting _ | LeanLimit _ -> ()
    | Derive (line,classes) ->
        let last = Dynarray.length commands - 1 in
        if last<0 then failwith "expected inductive before deriving";
        let prev = Dynarray.get commands last in
        (match prev.inductives with
         | [t] ->
             let owner = t.type_name in
             let suffix = List.hd (List.rev (String.split_on_char '.' owner)) in
             List.iter (fun cls ->
               let name = Scope.qualify prev.scope ("inst" ^ cls ^ suffix) in
               let name = if prev.scope.public then name else Scope.private_name !scope name in
               record name;
               let kind = derive_kind cls t in
               List.iter record (derived_names kind owner name);
               Dynarray.add_last commands
                 {prev with name;line;kind;protected_=false;inductives=[];
                   ty=Some (Ref ("_root_." ^ owner,[]));value=None}) classes
         | _ -> failwith "deriving needs a single inductive")
    | Declaration cmd when cmd.kind = "variable" ->
        let index = Dynarray.length commands in
        Dynarray.add_last commands {cmd with scope= !scope};
        let rec names acc = function
          | Forall (_,n,_,body) -> names (n::acc) body
          | _ -> acc in
        let variables = names !scope.variables (Option.get cmd.ty) in
        scope := {!scope with context=Some index;variables}
    | Declaration cmd ->
        (* The final name requires elaborating the signature. Give each
           anonymous instance a unique local key until its layer runs. *)
        let cmd = if anonymous cmd then
          {cmd with name="$anon" ^ string_of_int (Dynarray.length commands)}
          else cmd in
        if List.exists (fun p -> List.mem p !scope.universes) cmd.params then
          failwith "duplicate universe parameter";
        let public = Option.value ~default:!scope.public cmd.visibility in
        if cmd.expose && cmd.kind<>"def" && cmd.kind<>"instance" then
          failwith "expose requires a definition";
        let context = {!scope with public;expose=cmd.expose || !scope.expose} in
        if cmd.match_pattern && (not (List.mem cmd.kind ["def";"instance"]) ||
           (owner<>None && public && not context.expose && cmd.kind<>"instance")) then
          failwith "match_pattern requires an exposed definition";
        if cmd.inline_attr=Some MacroInline &&
           (cmd.kind="opaque" || (owner<>None && public && not context.expose && cmd.kind<>"instance")) then
          failwith "macro_inline requires an exposed definition";
        let check s =
          let n = Scope.qualify context s in
          if Hashtbl.mem declared n || (not public && Env.Names.mem n env.names) then
            failwith ("duplicate declaration " ^ n);
          Hashtbl.add declared n () in
        (match cmd.inductives with
          | [] -> check cmd.name
          | ts -> List.iter (fun t -> check t.type_name; List.iter (fun (s,_) -> check s) t.constructors) ts);
        let qualify n =
          let s = Scope.qualify context n in
          if public then s else Scope.private_name context s in
        let name = qualify cmd.name in
        let logical = Scope.qualify context cmd.name in
        if cmd.protected_ && not (String.contains logical '.') then
          failwith "protected declarations must be in a namespace";
        let context = if cmd.protected_ then {context with protected_self=Some name} else context in
        register logical;
        if Option.is_some cmd.documented then Hashtbl.add documented name ();
        record name;
        let parent = helper_parent {cmd with scope=context;name} in
        List.iter (fun h -> record (parent ^ "." ^ h.suffix)) cmd.auxiliaries;
        let inductives = List.map (fun t ->
          let type_name = qualify t.type_name in
          record type_name;
          List.iter (fun id -> record (type_name ^ "." ^ id))
            ("rec" :: inductive_helpers context @ t.projections);
          let constructors = List.map (fun (n,ty) ->
            let n = qualify n in
            record n;
            List.iter (fun id -> record (n ^ "." ^ id)) (constructor_helpers context);
            n,ty) t.constructors in
          {t with type_name;constructors}) cmd.inductives in
        (* A dotted declaration elaborates in the namespace of its
           unqualified last component. Keep the surrounding scope intact. *)
        let rec nested s = function
          | part::(_::_ as parts) -> nested (Scope.enter s part) parts
          | _ -> s in
        let context = if Scope.absolute cmd.name then context else
          nested context (String.split_on_char '.' cmd.name) in
        Dynarray.add_last commands {cmd with name;scope=context;inductives});
    if not temporary then Option.iter (fun s -> restore s; before := None) !before) items;
  if !before<>None then failwith "expected declaration after in";
  on_exports (List.rev !exports);
  Iarray.init (Dynarray.length commands) (Dynarray.get commands)
