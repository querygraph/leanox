(* Lean stores an autoParam tactic as a closed Lean.Syntax value. Read
   only the quotation constructors and run the supported tactics through
   ordinary elaboration. Never execute an imported declaration. *)
open Term
open Env
open Type_checker

exception Unsupported
let unsupported () = raise Unsupported

let view t = match spine t with
  | {node=Const (name,_);_},args -> name,args
  | _ -> unsupported ()

let string t = match t.node with Str s -> s | _ -> unsupported ()

let name t = match view t with
  | "Lean.Name.anonymous",[] -> ""
  | id,parts when id="Lean.Name.mkStr" ^ string_of_int (List.length parts) ->
      String.concat "." (List.map string parts)
  | _ -> unsupported ()

let node t =
  let rec children acc t = match view t with
    | "Array.empty",[_] -> acc
    | "Array.push",[_;xs;x] -> children (x::acc) xs
    | _ -> unsupported () in
  match view t with
  | "Lean.Syntax.node",[_;kind;args] -> name kind,children [] args
  | _ -> unsupported ()

(* Keep the exact term in the native grammar. Reject identifiers with
   pre-resolved alternatives instead of silently changing their scope. *)
let term syntax =
  let rec tokens t acc = match view t with
    | "Lean.mkAtom",[s] -> string s::acc
    | "Lean.Syntax.ident",[_;_;id;refs] when fst (view refs)="List.nil" ->
        (match name id with "" -> acc | id -> id::acc)
    | "Lean.Syntax.node",_ ->
        let kind,children = node t in
        (match kind with
         | "null" | "group" | "hygieneInfo" | "term_≤_"
         | "Lean.Parser.Term.app" | "Lean.Parser.Term.namedArgument"
         | "Lean.Parser.Term.hygienicLParen" | "Lean.Parser.Term.paren"
         | "Lean.Parser.Term.cdot" | "Lean.Parser.Term.hole"
         | "Lean.Parser.Term.fun" | "Lean.Parser.Term.basicFun"
         | "Lean.Parser.Term.explicit" -> List.fold_right tokens children acc
         | _ -> unsupported ())
    | _ -> unsupported () in
  let token text = Lexer.{text;line=1;column=1;documented=None;interpolation=None} in
  let tokens = Iarray.of_list (List.map token (tokens syntax [""])) in
  let st = Parser.{tactics=Tactic_syntax.core;tokens;pos=0;stop=Iarray.length tokens-1;dots=None;proofs=ref 0} in
  let v = Parser.term st in
  if Parser.peek st<>"" then unsupported ();
  v

let run c ctx ~check id goal =
  try
  let rec sequence t = match node t with
    | ("Lean.Parser.Tactic.tacticSeq"|"Lean.Parser.Tactic.tacticSeq1Indented"),[xs] -> sequence xs
    | "null",ts -> List.filter (fun t -> node t <> ("null",[])) ts
    | _ -> unsupported () in
  let rec extract continue ctx t = match t.node with
    | Let (dom,v,b,nondep) ->
        let ctx = match spine dom with
          | {node=Const (cls,_);_},_ when Env.is_class c.env cls -> ("$instance",v)::ctx
          | _ -> ctx in
        mk c (Let (dom,v,extract continue ctx (inst c.a b v),nondep))
    | _ -> continue ctx t in
  let rec solve ctx goal = function
    | [] -> unsupported ()
    | t::ts ->
        tick c;
        match node t,ts with
        | ("Lean.Parser.Tactic.extractLets",_),_ -> extract (fun ctx ty -> solve ctx ty ts) ctx goal
        | ("Lean.Parser.Tactic.tacticInfer_instance",[_]),[] ->
            Recursor.app c "inferInstance" [sort c (infer c true goal)]
              [goal;Application.instance c ctx goal]
        | ("Lean.Parser.Tactic.exact",[_;v]),[] -> check ctx goal (term v)
        | ("Lean.Parser.Tactic.first",[_;alts]),[] ->
            let rec first = function
              | [] -> unsupported ()
              | group::rest ->
                  match node group with
                  | "group",[_;seq] ->
                      (try solve ctx goal (sequence seq) with Failure _ when rest<>[] && c.fuel>0 -> first rest)
                  | _ -> unsupported () in
            first (snd (node alts))
        | _ -> unsupported () in
  match (lookup c id).kind with
  | Definition (_,syntax) -> solve ctx goal (sequence syntax)
  | _ -> unsupported ()
  with Unsupported -> fail "unsupported automatic field tactic %s" id
