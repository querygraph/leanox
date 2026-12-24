(* Lean.Elab.Deriving.{Repr,Hashable} and slean-tactic's deriving/
   {repr,hashable}. Build a recursor that computes one result per
   constructor. A recursive field contributes an induction hypothesis
   at its own indices. No recursive instance or partial axiom is needed. *)
open Env
open Term
open Type_checker

let generate ~fuel ~line ~name ~kind a env owner =
  let repr = kind = "deriveRepr" in
  let cls,suffix = if repr then "Repr",".repr" else "Hashable",".hash" in
  let unsupported reason = fail "cannot derive %s for %s: %s" cls owner reason in
  let d = match Env.find env owner with
    | Some d -> d | None -> unsupported "unknown target" in
  let header = {d with name;line;kind=Axiom} in
  let c = {(checker ~fuel env header) with a} in
  let app = Recursor.app c and fresh = fresh a in
  let lam = close a ~lambda:true and pi = close a ~lambda:false in
  let us = List.map (fun p -> Level.Param p) d.params in
  let ps,indices,u,ctors = match d.kind with
    | Inductive {params;indices;ctors;nested=0;all=[_];features=Reflexive false;_} ->
        let ps,result = Inductive.bind c params d.ty in
        let indices,result = Inductive.bind c indices result in
        ps,indices,sort c result,ctors
    | _ -> unsupported "expected a single, first-order, non-nested type" in
  if Level.zero u then unsupported "cannot eliminate a proposition into data";
  (* Repr takes a Type, Hashable takes a Sort. Only type parameters
     receive dictionaries. Indices are implicit arguments to the method. *)
  let level l = if repr then Level.predecessor l else Some l in
  let required l = match level l with
    | Some v -> v | None -> unsupported "expected a type in Type" in
  let v = required u in
  let dicts = List.filter_map (fun p ->
    match (whnf c (local_type p)).node with
    | Sort l -> Option.map (fun l -> fresh (app cls [l] [p])) (level l)
    | _ -> None) ps in
  let ctx = List.map (fun x -> "$instance",x) dicts in
  let parameters = ps @ indices in
  let args = parameters @ dicts in
  let binders = Env.hidden (List.length parameters) @ List.map (fun _ -> Instance) dicts in
  let header = {header with binders} in
  let ty = app owner us parameters in
  let x = fresh ty in
  let nat n = mk c (Nat (Z.of_int n)) in
  let int n = app "Int.ofNat" [] [nat n] in
  let text s = app "Std.Format.text" [] [mk c (Str s)] in
  let group f = app "Std.Format.group" [] [f;const c "Std.Format.FlattenBehavior.allOrNone"] in
  let append f g = app "Std.Format.append" [] [f;g] in
  let newline f = append f (const c "Std.Format.line") in
  let prec = fresh (const c "Nat") in
  let result = if repr then pi [prec] (const c "Std.Format") else const c "UInt64" in
  let indentation = lazy (
    let cmp = app "LE.le" [Zero] [const c "Nat";const c "instLENat";nat 1024;prec] in
    let dec = app "Nat.decLe" [] [nat 1024;prec] in
    app "ite" [Succ Zero] [const c "Int";cmp;dec;int 1;int 2]) in
  let field method_ z =
    let t = local_type z in
    let l = required (sort c (infer c true t)) in
    let dict = Application.instance c ctx (app cls [l] [t]) in
    app method_ [l] [t;dict;z] in
  let row tag ctor =
    let cd = lookup c ctor in
    let n = match cd.kind with Constructor k -> k.fields | _ -> assert false in
    let xs,_ = Inductive.bind c n (Recursor.specialize_params c cd us ps) in
    let ihs = List.filter_map (fun z ->
      match spine (whnf c (local_type z)) with
      | {node=Const (id,_);_},_ when id=owner -> Some (z,fresh result)
      | _ -> None) xs in
    let ih z = List.find_map (fun (x,h) -> if x==z then Some h else None) ihs in
    let format ?width z =
      let t = local_type z in
      match (whnf c t).node with
      | Sort _ -> text "_"
      | _ when is_prop c t -> text "_"
      | _ ->
          let record = Option.is_some width in
          let value = match ih z with
            | Some h -> apps a h [nat (if record then 0 else 1024)]
            | None -> field (if record then "repr" else "reprArg") z in
          match width with
          | None -> value
          | Some w -> group (app "Std.Format.nest" [] [int w;value]) in
    let body = if not repr then
        List.fold_left (fun acc z ->
          let hash = match ih z with Some h -> h | None -> field "Hashable.hash" z in
          app "mixHash" [] [acc;hash]) (app "UInt64.ofNat" [] [nat tag]) xs
      else match Env.fields env owner with
        | Some fields ->
            let add (first,f) label z =
              let f = if first then f else newline (append f (text ",")) in
              let f = append (append f (text label)) (text " := ") in
              let width = String.fold_left (fun n ch ->
                if Char.code ch land 0xc0 = 0x80 then n else n+1) 4 label in
              false,append f (format ~width z) in
            let _,f = List.fold_left2 add (true,const c "Std.Format.nil") fields xs in
            app "Std.Format.bracket" [] [mk c (Str "{ ");f;mk c (Str " }")]
        | None ->
            let add (kinds,f) z =
              let k,rest = Env.next_binder kinds in
              rest,(if k=Explicit then append (newline f) (format z) else f) in
            let kinds = List.drop (List.length ps) cd.binders in
            let _,f = List.fold_left add (kinds,text ctor) xs in
            let f = group (app "Std.Format.nest" [] [Lazy.force indentation;f]) in
            app "Repr.addAppParen" [] [f;prec] in
    lam (xs @ List.map snd ihs @ (if repr then [prec] else [])) body in
  let motive = lam (indices @ [x]) result in
  let body = app (owner ^ ".rec") (Level.Succ Zero::us)
      (ps @ [motive] @ List.mapi row ctors @ indices @ [x]) in
  let aux = {header with name=name ^ suffix;ty=pi (args @ [x]) result;
              kind=Definition (1,lam (args @ [x]) body)} in
  let value = app (cls ^ ".mk") [v] [ty;app aux.name us args] in
  [aux;{header with line=line+1;ty=pi args (app cls [v] [ty]);kind=Definition (1,lam args value)}]
