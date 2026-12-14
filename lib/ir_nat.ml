(* Interpreter for scalar natural-number functions in Lean 4.36 IR.
   These values never participate in kernel conversion. *)
open Compact

let load path =
  if not (Filename.check_suffix path ".ir") then fail "expected an .ir file";
  let impl = part path and signature = part (path ^ ".sig") in
  if signature.base + String.length signature.data > impl.base then
    fail "overlapping IR companions";
  let image = [impl;signature] in
  let src = Olean_decode.read_root path image (ctor image impl.root 5) in
  let owner = Olean_decode.read (Filename.chop_suffix path ".ir" ^ ".olean") in
  if src.header <> owner.header then fail "IR imports disagree with module";
  let name = Olean_decode.name src.names in
  let functions = Hashtbl.create 64 in
  Iarray.iter (fun p ->
    let entry = ctor image p 2 in
    if name (field entry 0)="Lean.IR.declMapExt" then
      Iarray.iter (fun p ->
        let d = locate image p in
        if d.tag=0 then begin
          check d 0 5;
          let id = name (field d 0) in
          if Hashtbl.mem functions id then fail "duplicate IR function %s" id;
          Hashtbl.add functions id d
        end) (array image (field entry 1))) (array image src.entries);
  image,name,functions,owner

(* Boxed IR arguments alone do not distinguish Nat from other objects.
   Require a matching declaration in the defining module as well. *)
let validate_entry (img,_,fns,(owner:Olean_decode.source)) fn =
  let d = match Hashtbl.find_opt fns fn with
    | None -> fail "missing IR entry %s" fn | Some d -> d in
  let boxed = function 15 | 17 -> true | _ -> false in
  let params = array img (field d 1) in
  if not (boxed (field d 2) && Iarray.for_all (fun p ->
      boxed (field (ctor img p 2) 1)) params) then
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
let run ~fuel ((img,name,fns,_) as ir) fn args =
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
        let d = match Hashtbl.find_opt fns fn with
          | None -> fail "unavailable IR function %s" fn | Some d -> d in
        let params = array img (field d 1) in
        if List.length args <> Iarray.length params then fail "IR arity mismatch for %s" fn;
        let vars = Hashtbl.create 12 in
        List.iteri (fun i v ->
          Hashtbl.add vars (small (ctor img (Iarray.get params i) 2) 0) v) args;
        let get id = match Hashtbl.find_opt vars id with
          | Some v -> v | None -> fail "unknown IR variable %d" id in
        let arg p = get (small (ctor img p 1) 0) in
        let rec body p =
          tick ();
          let b = locate img p in
          match b.tag with
          | 0 ->
              check b 0 4;
              let e = locate img (field b 2) in
              let v = match e.tag with
                | 11 -> check e 11 1; literal_nat img (ctor img (field e 0) 1)
                | 6 -> check e 6 2;
                    call (name (field e 0)) (List.map arg (Iarray.to_list (array img (field e 1))))
                | t -> fail "unsupported IR expression %d in %s" t fn in
              Hashtbl.replace vars (small b 0) v;
              body (field b 3)
          | 6 | 7 -> check b b.tag 3; body (field b 2)
          | 9 ->
              check b 9 4;
              let key = get (small b 1) in
              let rec choose = function
                | [] -> fail "missing IR branch"
                | p::ps ->
                    let a = locate img p in
                    if a.tag=1 then (check a 1 1; body (field a 0)) else
                    (check a 0 2;
                     let info = ctor img (field a 0) 5 in
                     if Z.equal key (Z.of_int (small info 1)) then body (field a 1)
                     else choose ps) in
              choose (Iarray.to_list (array img (field b 3)))
          | 10 -> check b 10 1; arg (field b 0)
          | tag -> fail "unsupported IR statement %d in %s" tag fn in
        body (field d 3) in
  let value = call fn args in
  value,!left

let eval ~fuel ir fn args = fst (run ~fuel ir fn args)
