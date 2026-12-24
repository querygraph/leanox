(* On one declaration line Lean first checks the inductive types, then
   their constructors, then the recursor signatures. The computation
   rules can call recursors, including the one they define. *)
type member = Family | Constructor | Recursor | Other

let permits ~rules owner target =
  match owner,target with
  | (Constructor | Recursor),Family | Recursor,Constructor -> true
  | Recursor,Recursor -> rules
  | _ -> false

let of_decl = function
  | Env.Inductive _ -> Family
  | Env.Constructor _ -> Constructor
  | Env.Recursor _ -> Recursor
  | _ -> Other

let of_store = function
  | Store.Induct _ -> Family
  | Store.Ctor _ -> Constructor
  | Store.Rec _ -> Recursor
  | _ -> Other

(* [latest] already rules out later lines. For a constructor or
   recursor signature we must also distinguish members of this line,
   even when inference can reuse a result from a later declaration.
   Stop at older subtrees and visit each remaining DAG node once. *)
let check_signature (s : Store.t) (d : Store.decl) =
  let owner = of_store d.kind in
  let reference i =
    if i < 0 then failwith "unknown constant";
    let target = s.decls.(i) in
    if target.line = d.line && not (permits ~rules:false owner (of_store target.kind)) then
      failwith ("recursive or unavailable constant " ^ target.name) in
  let seen = Term.Ids.create 16 in
  let enter t =
    if Ints.get s.latest t <> d.line || Term.Ids.mem seen t then false
    else (Term.Ids.add seen t (); true) in
  Store_walk.constants s.edition s.nodes ~enter ~add:reference ~literal:(Hashtbl.find s.ids) d.ty
