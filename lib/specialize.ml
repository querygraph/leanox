(* Inspect the verified rule bodies. Specialize only ordinary eliminators
   whose recursive arguments pass the same minor premises to the same
   recursor on a constructor field. General recursors keep their rules. *)
open Lower

exception Generic

type branch = {
  ctor : string;
  fields : int list;
  recursive : (int * int) list;
  extra : int list;
  body : expr;
}

let index x xs =
  match List.find_index ((=) x) xs with Some i -> i | None -> raise Generic

let direct_case name prefix indices (ctor,count,rhs) =
  let bound,b = peel [] rhs in
  if List.length bound <> prefix + count then raise Generic;
  let fields = List.drop prefix bound in
  let minor,args = match b with
    | Call (Var x,args) -> x,args
    | Var x -> x,[]
    | _ -> raise Generic in
  if List.length args < count ||
     List.map (fun i -> Var i) fields <> List.take count args
  then raise Generic;
  let position = index minor (List.take prefix bound) in
  let calls = List.map (function
    | Call (Global callee,xs) when name = callee && List.length xs = prefix+indices+1 ->
        List.iter2 (fun i e -> if e <> Erased && e <> Var i then raise Generic)
          (List.take prefix bound) (List.take prefix xs);
        (match List.nth xs (prefix+indices) with
         | Var i -> index i fields
         | _ -> raise Generic)
    | _ -> raise Generic) (List.drop count args) in
  ctor,count,position,calls

let plan (f:func) = match f.body with
  | Eliminate r when Option.is_none r.proof && r.cases <> [] ->
      (try Some (r.prefix+r.indices,
                 List.map (direct_case f.decl.name r.prefix r.indices) r.cases)
       with Generic -> None)
  | _ -> None

let rec open_lambdas n acc body =
  if n = 0 then List.rev acc,body else
  match body with
  | Lambda (i,b) -> open_lambdas (n-1) (i::acc) b
  | _ -> raise Generic

let instantiate (major,cases) args =
  if List.length args <= major then raise Generic;
  let more = List.drop (major+1) args in
  let branches = List.map (fun (ctor,n,pos,calls) ->
    let fields,b = open_lambdas n [] (List.nth args pos) in
    let ihs,b = open_lambdas (List.length calls) [] b in
    let extra,body = open_lambdas (List.length more) [] b in
    let recursive = List.filter_map (fun (ih,j) ->
      if uses ih body then Some (ih,List.nth fields j) else None)
      (List.combine ihs calls) in
    {ctor;fields;recursive;extra;body}) cases in
  List.nth args major,more,branches
