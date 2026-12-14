(* Interpreter for scalar natural-number functions in Lean 4.36 IR.
   These values never participate in kernel conversion. *)
open Compact

let load path =
  let (m:Ir.t),header = Ir.load path in
  let owner = Olean_decode.read (Filename.chop_suffix path ".ir" ^ ".olean") in
  if header <> owner.header then fail "IR imports disagree with module";
  let functions = Hashtbl.create 64 in
  Iarray.iter (fun (d:Ir.decl) ->
    if Hashtbl.mem functions d.id then fail "duplicate IR function %s" d.id;
    Hashtbl.add functions d.id d) m.decls;
  functions,owner

(* Boxed IR arguments alone do not distinguish Nat from other objects.
   Require a matching declaration in the defining module as well. *)
let validate_entry (fns,(owner:Olean_decode.source)) fn =
  let (d:Ir.decl) = match Hashtbl.find_opt fns fn with
    | None -> fail "missing IR entry %s" fn | Some d -> d in
  let boxed = function Ir.Object | TObject -> true | _ -> false in
  let params = d.params in
  if not (boxed d.result && Iarray.for_all (fun (p:Ir.param) -> boxed p.ty) params) then
    fail "unsupported scalar ABI for %s" fn;
  let ptr = match Iarray.find_opt (fun (id,_,_) -> id=fn) owner.constants with
    | None -> fail "no matching module declaration for %s" fn
    | Some (_,p,_) -> p in
  let owner = {owner with names={owner.names with table=Term.Ids.create 32}} in
  let h = Olean_decode.header owner ptr in
  if h.safety=Olean_decode.Unsafe || (h.tag<>1 && h.tag<>3) then
    fail "unsupported IR entry declaration %s" fn;
  let decoder = Olean_decode.create owner 0 1 in
  let decl = (Olean_decode.constant decoder fn h).decl in
  let rec arity n t = match t.Term.node with
    | Const ("Nat",[]) -> n
    | Pi ({node=Const ("Nat",[]);_},rest) -> arity (n+1) rest
    | _ -> fail "expected Nat arguments and result for %s" fn in
  if decl.params<>[] || arity 0 decl.ty <> Iarray.length params then
    fail "IR signature mismatch for %s" fn

(* Return the unused budget so a caller can charge its own. *)
let run ~fuel ((fns,_) as ir) fn args =
  validate_entry ir fn;
  if List.exists (fun n -> Z.sign n < 0) args then fail "negative Nat argument";
  let left = ref fuel in
  let tick () = if !left<=0 then fail "IR step budget exhausted"; decr left in
  let rec call fn args =
    tick ();
    let op = match fn with "Nat.decLe" -> "Nat.ble" | "Nat.decEq" -> "Nat.beq" | _ -> fn in
    match Primitive.binary op,args with
    | Some (_,Number f),[x;y] -> f x y
    | Some (_,Predicate f),[x;y] -> if f x y then Z.one else Z.zero
    | _ ->
        let (d:Ir.decl) = match Hashtbl.find_opt fns fn with
          | None -> fail "unavailable IR function %s" fn | Some d -> d in
        let code = match d.code with
          | None -> fail "unavailable IR function %s" fn | Some code -> code in
        if List.length args <> Iarray.length d.params then fail "IR arity mismatch for %s" fn;
        let vars = Hashtbl.create 12 in
        List.iteri (fun i v -> Hashtbl.add vars (Iarray.get d.params i).x v) args;
        let get id = match Hashtbl.find_opt vars id with
          | Some v -> v | None -> fail "unknown IR variable %d" id in
        let arg = function
          | Ir.Var x -> get x | Irrelevant -> fail "erased argument in %s" fn in
        let rec body b =
          tick ();
          match b with
          | Ir.Let (x,_,e,rest) ->
              let v = match e with
                | Ir.Num n -> n
                | Fap (f,ys) -> call f (List.map arg (Iarray.to_list ys))
                | _ -> fail "unsupported IR expression in %s" fn in
              Hashtbl.replace vars x v;
              body rest
          | Inc (_,_,rest) | Dec (_,_,rest) -> body rest
          | Case (_,x,_,alts) ->
              let key = get x in
              let rec choose i =
                if i = Iarray.length alts then fail "missing IR branch" else
                match Iarray.get alts i with
                | Ir.Default b -> body b
                | Alt (info,b) ->
                    if Z.equal key (Z.of_int info.cidx) then body b else choose (i+1) in
              choose 0
          | Ret x -> arg x
          | _ -> fail "unsupported IR statement in %s" fn in
        body code in
  let value = call fn args in
  value,!left

let eval ~fuel ir fn args = fst (run ~fuel ir fn args)
