(* Compare the ordered declarations decoded from two module builds.
   Each side owns its pointer caches. Never compare addresses or ids
   across files. Stop at the first discrepancy in each module. *)
open Olean_decode

let fail fmt = Printf.ksprintf failwith fmt

let keys src = Iarray.map (fun (name,_,_) -> name) src.constants
module Names = Set.Make(String)

let check_keys left right =
  let a = keys left and b = keys right in
  if a <> b then begin
    let set xs = Iarray.fold_left (fun s x -> Names.add x s) Names.empty xs in
    let x = set a and y = set b in
    let difference x y =
      Names.diff x y |> Names.elements |> List.take 4 |> String.concat ", " in
    if not (Names.equal x y) then
      fail "only in reference [%s], only in candidate [%s]" (difference x y) (difference y x);
    if Iarray.length a <> Iarray.length b then
      fail "declaration count %d vs %d" (Iarray.length a) (Iarray.length b);
    Iarray.iteri (fun i name ->
      let actual = Iarray.get b i in
      if name <> actual then fail "declaration %d is %s vs %s" (i+1) name actual) a
  end

let by_name src =
  let constants = Iarray.to_array src.constants in
  Array.sort (fun (a,_,_) (b,_,_) -> String.compare a b) constants;
  {src with constants=Iarray.of_array constants}

let check_view ~theorem_statements left right =
  let left,right = if theorem_statements then by_name left,by_name right else left,right in
  if left.header <> right.header then fail "different import headers";
  check_keys left right;
  let a = create left 0 1 and b = create right 0 1 in
  Iarray.iteri (fun i (key,p,_) ->
    let _,q,_ = Iarray.get right.constants i in
    let l = header left p and r = header right q in
    let differs field = fail "%s differs in %s" key field in
    if l.safety <> r.safety then differs "safety";
    if l.tag <> r.tag then differs "declaration kind";
    let lc = constant a key l and rc = constant b key r in
    let x = lc.decl and y = rc.decl in
    if lc.all <> rc.all then differs "mutual group";
    if x.params <> y.params then differs "universe parameters";
    if not (Term.same x.ty y.ty) then differs "type";
    if x.binders <> y.binders || x.labels <> y.labels ||
       x.domains <> y.domains || x.body_binders <> y.body_binders then differs "binder metadata";
    let equal_body = match x.kind,y.kind with
      | Env.Theorem _,Env.Theorem _ when theorem_statements -> true
      | _ -> Env.same_kind x.kind y.kind in
    if not equal_body then differs "body or declaration metadata") left.constants

let check ?imports ?(theorem_statements=false) reference candidate =
  let left = read reference and right = read candidate in
  Option.iter (fun expected ->
    if left.imports <> expected then
      fail "scheduled imports [%s] differ from reference [%s]"
        (String.concat ", " expected) (String.concat ", " left.imports)) imports;
  if left.modular <> right.modular then fail "module mode differs";
  let view label f =
    try check_view ~theorem_statements (f left) (f right)
    with Failure msg -> fail "%s view, %s" label msg in
  if left.modular then view "public" public;
  view "full" Fun.id;
  Iarray.length left.constants
