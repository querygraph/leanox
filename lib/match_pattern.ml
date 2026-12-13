(* Lean.Meta.Match.MatchPatternAttr. Elaborate a tagged definition against
   the scrutinee type. Fresh locals stand for its explicit subpatterns
   during reduction. No pattern variable is added to the branch until
   the usual constructor matrix has specialized its column. *)
open Term
open Env
open Type_checker

let expand c ty d patterns =
  let body = match d.kind with
    | Definition (_,b) -> b
    | _ -> fail "match_pattern requires an exposed definition: %s" d.name in
  let vars,result = Recursor.binders c ~reduce:false d.ty in
  let constraints = Constraints.start c d [] in
  constraints.vars <- vars;
  Constraints.collect constraints result ty;
  let us = Constraints.levels constraints in
  let slots = Ids.create 4 in
  let rec arguments kinds ps t = function
    | [] ->
        if ps<>[] && ps<>[Parser.Rest] then fail "too many patterns for %s" d.name;
        if not (defeq c t ty) then fail "pattern %s does not match %s" d.name (show ty);
        []
    | x::xs ->
        let kind,kinds = next_binder kinds in
        let dom,b = pi c t in
        let v,ps = match kind with
          | Explicit ->
              let p,rest = match ps with
                | [] -> fail "too few patterns for %s" d.name
                | Parser.Rest::_ -> Parser.Pattern ("_",[]),ps
                | p::ps -> p,ps in
              let v = fresh c.a dom in
              Ids.add slots v.id p;
              v,rest
          | Implicit | Strict | Instance ->
              let v = Constraints.value constraints x in
              expect c v dom;
              v,ps in
        v :: arguments kinds ps (inst c.a b v) xs in
  let args = arguments d.binders patterns (apply_levels c d us d.ty) vars in
  let invalid () = fail "pattern %s did not reduce to constructors and literals" d.name in
  let rec convert t =
    tick c;
    let t = whnf c t in
    match t.node with
    | Local _ ->
        (match Ids.find_opt slots t.id with
         | Some p -> Ids.remove slots t.id; p
         | None -> invalid ())
    | Str s -> Parser.Literal ("\"" ^ s ^ "\"")
    | Nat n -> Parser.Pattern (Z.to_string n,[])
    | _ ->
        let head,args = spine t in
        let name = match head.node with Const (n,_) -> n | _ -> invalid () in
        let ctor = lookup c name in
        match ctor.kind with
        | Constructor k when List.length args = k.params + k.fields ->
            let kinds = List.take k.fields (List.drop k.params ctor.binders) in
            if List.exists ((<>) Explicit) kinds then
              fail "implicit constructor field in pattern %s" d.name;
            Parser.Pattern ("_root_." ^ name,List.map convert (List.drop k.params args))
        | _ -> invalid () in
  let pattern = convert (beta c.a (apply_levels c d us body) args) in
  if Ids.length slots<>0 then fail "unused argument in pattern %s" d.name;
  pattern
