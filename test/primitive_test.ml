open Leanox
open Env
open Term

let require b message = if not b then failwith message
let fuel = 500000
let failure f =
  match f () with exception Failure _ -> () | _ -> failwith "unexpected success"

let () =
  let reference = Export.file ~jobs:4 "../lib/primitives.ndjson" in
  let required = Primitive.required reference in
  require (Iarray.for_all Option.is_none (Kernel.run ~jobs:4 ~fuel reference))
    "reference declarations failed";
  let find name = Names.find name reference.names in
  List.iter (fun name ->
    let d = find name in
    require (Names.mem name required) ("unprotected primitive " ^ name);
    (* An axiom of the reference type, as Lean's elaborator adds before
       the definition, has the reference as a model; of another type,
       or another arity, it is refused. *)
    Primitive.check required {d with kind=Axiom};
    failure (fun () -> Primitive.check required {d with params="extra"::d.params});
    let wrong_ty = make (arena ~shared:false) (Sort (Succ (Succ (Succ Zero)))) in
    failure (fun () -> Primitive.check required {d with ty=wrong_ty});
    failure (fun () -> Primitive.check required {d with ty=wrong_ty; kind=Axiom}))
    Primitive.roots;
  (* A different opaque body is legal in the kernel, but cannot use the
     compiler's implementation of mixHash. Unrelated roots still compile. *)
  let hash = find "mixHash" in
  require (not (Names.mem hash.name required)) "mixHash must remain opaque";
  let c = Type_checker.checker ~fuel reference hash in
  let args,_ = Inductive.bind c 2 hash.ty in
  let value = close c.a ~lambda:true args (List.hd args) in
  Type_checker.expect c value hash.ty;
  let replaced = {hash with kind=Opaque value} in
  let modified = {reference with names=Names.add hash.name replaced reference.names} in
  List.iter (fun jobs ->
    ignore (Lower.program ~jobs ~fuel modified ["Nat.add"]);
    match Lower.program ~jobs ~fuel modified ["mixHash"] with
    | exception Failure msg when String.starts_with ~prefix:"primitive dependency mixHash" msg -> ()
    | _ -> failwith "changed opaque hash compiled as the stock implementation") [1;4];
  (* A well-typed binary function returning just its left argument
     must never be redirected to UTF-8 concatenation, even through the
     multi-piece optimization. *)
  let append = find "String.append" in
  let c = Type_checker.checker ~fuel reference append in
  let args,_ = Inductive.bind c 2 append.ty in
  let left = close c.a ~lambda:true args (List.hd args) in
  Type_checker.expect c left append.ty;
  let replaced = {append with kind=Definition (1,left)} in
  let modified = {reference with names=Names.add append.name replaced reference.names} in
  List.iter (fun jobs ->
    ignore (Lower.program ~jobs ~fuel reference ["String.append"]);
    match Lower.program ~jobs ~fuel modified ["String.append"] with
    | exception Failure msg when String.starts_with ~prefix:"primitive dependency String.append" msg -> ()
    | _ -> failwith "changed append compiled as UTF-8 concatenation") [1;8];
  (* Compiled array traversal may bypass the implementation only when
     Init agrees, even though the type and arity have not changed. *)
  let filter = find "Array.filter" in
  let c = Type_checker.checker ~fuel reference filter in
  let args,_ = Inductive.bind c 5 filter.ty in
  let identity = close c.a ~lambda:true args (List.nth args 2) in
  Type_checker.expect c identity filter.ty;
  let changed = {filter with kind=Definition (1,identity)} in
  let modified = {reference with names=Names.add filter.name changed reference.names} in
  (match Lower.program ~jobs:4 ~fuel modified ["Array.filter"] with
   | exception Failure msg when String.starts_with ~prefix:"primitive dependency Array.filter" msg -> ()
   | _ -> failwith "changed filter compiled as the stock implementation");
  (* A primitive's body can be unchanged while an auxiliary definition
     makes its ordinary delta reduction disagree with native arithmetic. *)
  let d = find "Nat.add._f" in
  let a = {(arena ~shared:true) with next=reference.last_id} in
  let c = { (Type_checker.checker ~fuel reference d) with a } in
  let args,_ = Inductive.bind c 3 d.ty in
  let value = close c.a ~lambda:true args (Type_checker.nat c Z.zero) in
  Type_checker.expect c value d.ty;
  let altered = {d with kind=Definition (1,value)} in
  failure (fun () -> Primitive.check required altered);
  let modified = Env.of_list ~last_id:a.next
      (List.map (fun x -> if x.name = d.name then altered else x)
         (Iarray.to_list reference.decls)) in
  require ((Names.find "Nat.add" modified.names) == find "Nat.add") "changed public definition";
  let failures = Kernel.run ~jobs:4 ~fuel modified in
  require (Iarray.exists (function
    | Some (x,msg) -> x.name = d.name && String.ends_with ~suffix:"(body)" msg
    | _ -> false) failures) "changed primitive helper escaped kernel checking";
  let exports = Export.file ~jobs:2 "data/altered-add.ndjson" in
  require (Names.mem "unsound" exports.names) "missing 0 = 1 proof fixture";
  List.iter (fun jobs ->
    let failures = Kernel.run ~jobs ~fuel exports |> Iarray.to_list |> List.filter_map Fun.id in
    match failures with
    | [d,msg] when d.name = "Nat.add" && String.starts_with ~prefix:"primitive dependency" msg -> ()
    | _ -> failwith "altered arithmetic was not rejected at its definition") [1;4];
  (* Neither huge shifts by zero nor huge right shifts narrow their counts. *)
  let huge = Z.shift_left Z.one 100 in
  require (Z.equal (Natural.shift_left Z.zero huge) Z.zero) "zero shift";
  require (Z.equal (Natural.shift_right (Z.of_int 42) huge) Z.zero) "huge shift";
  require (Z.equal (Natural.power Z.one (Z.of_int 10000000)) Z.one) "one power";
  failure (fun () -> Natural.power Z.one huge);
  failure (fun () -> Natural.shift_left Z.one huge);
  failure (fun () -> Natural.power (Z.of_int 2) (Z.of_int 10000000));
  let c = Type_checker.checker ~fuel reference {d with line=max_int} in
  failure (fun () -> Type_checker.infer c true (make c.a (Str "\xc0\x80")));
  (* Nested redexes must be checked under arbitrary fresh variables.
     (fun A : Type => (fun a : A => a) 0) Nat is ill typed even though
     substituting Nat first would make the inner application well typed. *)
  let mk = make c.a in
  let nat = mk (Const ("Nat",[])) and zero = mk (Nat Z.zero) in
  let typ = mk (Sort (Succ Zero)) and var i = mk (Bound i) in
  let redex d b v = mk (App (mk (Lam (d,b)),v)) in
  let infer = Type_checker.infer c true in
  failure (fun () -> infer (redex typ (redex (var 0) (var 0) zero) nat));
  let check_result e ty value =
    require (same (infer e) ty) "dependent redex result type";
    require (same (Type_checker.whnf c e) value) "dependent redex value" in
  (* Arguments can only refer to earlier binders. *)
  failure (fun () -> infer (redex nat (redex nat (var 0) (var 1)) zero));
  (* Preserve outer references under a residual lambda, including when
     the result is immediately applied to another argument. *)
  let nested = redex nat (redex typ (redex nat (mk (Lam (var 1,var 1))) (var 1)) nat) zero in
  check_result nested (mk (Pi (nat,nat))) (mk (Lam (nat,zero)));
  check_result (mk (App (nested,zero))) nat zero;
  let dep = redex typ (redex typ (mk (Lam (var 0,var 0))) (var 0)) nat in
  check_result dep (mk (Pi (nat,nat))) (mk (Lam (nat,var 0)));
  (* The same Bound 0 node denotes a Nat under the left let and a
     type under the right one. A cache keyed by depth would accept it. *)
  let shared = var 0 in
  let add a b = apps c.a (mk (Const ("Nat.add",[]))) [a;b] in
  (* Moving successors across a shared base is valid only for right
     operands that actually reduce to literals. Distinct locals and
     stuck operands must still pass through ordinary conversion. *)
  let u = fresh c.a nat and v = fresh c.a nat in
  let lit n = mk (Nat (Z.of_int n)) in
  let eq = Type_checker.defeq c in
  let square k depth seed twice =
    let fn = mk (Pi (nat,nat)) in
    let lam t b = mk (Lam (t,b)) in
    let call x = mk (App (var 1,x)) in
    let body = call (var 0) in
    let step = lam nat (lam fn (lam nat (if twice then call body else body))) in
    apps c.a (mk (Const ("Nat.rec",[Succ Zero])))
      [lam nat fn;lam nat (add (var 0) (lit k));step;lit depth;seed] in
  check_result (square 3 19 (lit 7) true) nat (lit (7 + 3 * (1 lsl 19)));
  check_result (square 3 5 (lit 7) false) nat (lit 10);
  check_result (square 0 21 (lit 7) true) nat (lit 7);
  require (eq (square 1 2 u true) (add u (lit 4))) "symbolic seed";
  let poly name args = apps c.a (mk (Const (name,[Zero]))) (nat::args) in
  let cons x xs = poly "List.cons" [x;xs] in
  let pair x y = cons x (cons y (poly "List.nil" [])) in
  let get xs i = poly "List.get!Internal" [mk (Const ("instInhabitedNat",[]));xs;i] in
  let xs = pair (lit 7) (lit 9) in
  check_result (get xs (lit 1)) nat (lit 9);
  check_result (get xs zero) nat (lit 7);
  check_result (get (pair (lit 1) (lit 2)) zero) nat (lit 1);
  require (not (eq (get xs u) (lit 7))) "symbolic list index";
  require (not (eq (get xs (lit 2)) (lit 9))) "past end of list";
  let length xs = poly "List.length" [xs] in
  let set xs i = poly "List.set" [xs;i;lit 4] in
  check_result (length xs) nat (lit 2);
  check_result (length (poly "List.nil" [])) nat zero;
  require (eq (set xs zero) (pair (lit 4) (lit 9))) "update first";
  require (eq (set xs (lit 1)) (pair (lit 7) (lit 4))) "update second";
  require (eq (set xs (lit 2)) xs) "past end update";
  require (not (eq (set xs u) xs)) "symbolic update";
  let tail = fresh c.a (poly "List" []) in
  require (eq (length (cons u tail)) (add (length tail) (lit 1))) "open list length";
  let bool = mk (Const ("Bool",[])) in
  let guard = fresh c.a bool and other = fresh c.a bool in
  let constant name = mk (Const (name,[])) in
  let lt = constant "Ordering.lt" and gt = constant "Ordering.gt" in
  let same_order = constant "Ordering.eq" and order = constant "Ordering" in
  let compare_with inst a b =
    apps c.a (mk (Const ("Ord.compare",[Zero]))) [nat;inst;a;b] in
  let compare_nat = compare_with (constant "instOrdNat") in
  check_result (compare_nat (lit 1) (lit 2)) order lt;
  check_result (compare_nat (lit 2) (lit 1)) order gt;
  check_result (compare_nat (lit 2) (add (lit 1) (lit 1))) order same_order;
  let always_gt = mk (Lam (nat,mk (Lam (nat,gt)))) in
  let custom = apps c.a (mk (Const ("Ord.mk",[Zero]))) [nat;always_gt] in
  check_result (compare_with custom zero zero) order gt;
  let chain x y = apps c.a (constant "Ordering.then") [x;y] in
  check_result (chain same_order gt) order gt;
  check_result (chain lt gt) order lt;
  check_result (chain gt lt) order gt;
  let choose b = apps c.a (mk (Const ("cond",[Succ Zero]))) [nat;b;u;v] in
  check_result (choose (constant "Bool.true")) nat u;
  check_result (choose (constant "Bool.false")) nat v;
  require (not (eq (choose guard) u)) "stuck Boolean guard";
  let branch x y z = apps c.a (mk (Const ("Bool.rec",[Succ Zero])))
      [mk (Lam (bool,bool));x;y;z] in
  let t = mk (Const ("Bool.true",[])) and f = mk (Const ("Bool.false",[])) in
  require (not (eq (branch f t guard) (branch f t other))) "different guards";
  require (not (eq (branch f t guard) (branch f f guard))) "different branches";
  require (eq (branch f t t) (branch t f f)) "different guards with equal values";
  for n = 0 to 9 do
    let ty = apps c.a (constant "Fin") [lit n] in
    let domain = Type_checker.finite_domain c n in
    require (Array.length domain = n) "finite domain size";
    Array.iteri (fun i x ->
      Type_checker.expect c x ty;
      require (eq (mk (Proj ("Fin",0,x))) (lit i)) "finite domain order") domain
  done;
  let appended = poly "List.concat" [xs;lit 11] in
  let get_default i = poly "List.getD" [appended;lit i;lit 42] in
  check_result (get_default 2) nat (lit 11);
  check_result (get_default 3) nat (lit 42);
  let optional xs n = poly "List.get?Internal" [xs;lit n] in
  require (eq (optional appended 2) (poly "Option.some" [lit 11])) "appended value";
  require (eq (optional appended 3) (poly "Option.none" [])) "optional past end";
  require (eq (get appended zero) (lit 7)) "concat preserves head";
  let bound = apps c.a (mk (Const ("LT.lt",[Zero])))
      [nat;mk (Const ("instLTNat",[]));lit 1;lit 2] in
  let fin = apps c.a (mk (Const ("Fin.mk",[]))) [lit 2;lit 1;fresh c.a bound] in
  check_result (poly "List.get" [xs;fin]) nat (lit 9);
  let get_decl = find "List.get!Internal" in
  (match get_decl.kind with
   | Definition (hint,_) ->
       failure (fun () -> Primitive.check required {get_decl with kind=Definition (hint,zero)})
   | _ -> failwith "expected list lookup definition");
  for i = 0 to 5 do
    for j = 0 to 5 do
      let nested = add (add u (lit i)) (lit j) in
      let flat = add u (lit (i+j)) in
      require (eq nested flat && eq flat nested) "sum of offsets";
      require (not (eq nested (add u (lit (i+j+1))))) "distinct offsets";
      require (not (eq nested (add v (lit (i+j))))) "distinct offset bases"
    done
  done;
  let big = mk (Nat (Z.shift_left Z.one 100)) in
  require (eq (add (add u big) big) (add u (mk (Nat (Z.shift_left Z.one 101)))))
    "wide offset";
  require (not (eq (add u v) (add u (lit 1)))) "symbolic offset";
  require (eq (add (redex nat shared u) (lit 2)) (add u (lit 2)))
    "convertible offset bases";
  let left = mk (Let (nat,shared,shared,false)) in
  let have = mk (Let (nat,shared,shared,true)) in
  require (left != have && same left have) "let metadata must survive interning but not affect conversion";
  let nat_from_outer = mk (App (mk (Lam (nat,nat)),shared)) in
  let right = mk (Let (typ,nat_from_outer,shared,false)) in
  let under_nat b = mk (Lam (nat,b)) in
  let bad = under_nat (add left right) in
  failure (fun () -> infer bad);
  let good = under_nat (add left (mk (Let (typ,nat,var 1,false)))) in
  require (same (infer good) (mk (Pi (nat,nat)))) "sibling let scopes";
  (* Check a dependent application where the result type uses the
     operand. Under two binders, the argument refers to the outer one. *)
  let identity = mk (Lam (typ,mk (Lam (shared,shared)))) in
  let dependent = mk (Lam (typ,under_nat (mk (App (identity,var 1))))) in
  let expected = mk (Pi (typ,mk (Pi (nat,mk (Pi (var 1,var 2)))))) in
  require (same (infer dependent) expected) "delayed dependent codomain";
  failure (fun () -> infer (under_nat (under_nat (var 2))));
  (* A shared lambda occurs twice per level. Count scratch nodes so a
     quadratic substitution regression fails without timing assumptions. *)
  let width = 160 in
  let arrow = mk (Pi (nat,nat)) in
  let wrap = fresh c.a (mk (Pi (arrow,mk (Pi (arrow,nat))))) in
  let sum = ref zero in
  for i = 0 to width-1 do sum := add (var i) !sum done;
  let ladder = ref !sum and lets = ref !sum in
  for _ = 1 to width do
    let fn = under_nat !ladder in
    ladder := apps c.a wrap [fn;fn];
    lets := mk (Let (nat,zero,add shared !lets,false))
  done;
  List.iter (fun term ->
    let before = c.a.next in
    require (same (infer term) nat) "nested binder inference";
    require (abs (c.a.next - before) < 20 * width) "excessive binder copying")
    [!ladder;!lets];
  (* The ignored operand is well typed but expensive to normalize.
     Check both sides of the branch and make sure speculative reduction
     leaves the full normal form cache and the budget guard usable. *)
  let bool b = mk (Const ((if b then "Bool.true" else "Bool.false"),[])) in
  let conj x y = apps c.a (mk (Const ("Bool.and",[]))) [x;y] in
  let deep = ref (bool true) in
  for _ = 1 to 5000 do deep := conj (bool true) !deep done;
  let lhs = conj (bool false) !deep and rhs = conj (bool false) (bool false) in
  require (same (infer lhs) (infer rhs)) "discarded argument type";
  let before = c.fuel in
  require (Type_checker.defeq c lhs rhs) "discarded conjunction operand";
  require (before - c.fuel < 6000) "evaluated discarded operand";
  require (c.speculation_limit = -1) "leaked speculation limit";
  require (same (Type_checker.whnf c lhs) (bool false)) "partial reduction cached";
  require (not (Type_checker.defeq c (conj (bool true) (bool true))
                    (conj (bool true) (bool false)))) "discarded selected operand";
  print_endline "Primitive signatures, helpers and literal checks passed"

let () =
  let path = Filename.temp_file "leanox-proj" ".lean" in
  let env = Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    Out_channel.with_open_bin path (fun oc ->
      output_string oc {|
inductive Independent : Prop where
  | mk (n : Nat) (p : True)
inductive Dependent : Prop where
  | mk (n : Nat) (p : n = n) (q : True)
inductive Indexed (A : Type) : Nat → Type where
  | mk (n : Nat) (x : A) : Indexed A n
|});
    Native.file ~jobs:4 ~fuel path) in
  require (Iarray.for_all Option.is_none (Kernel.run ~jobs:4 ~fuel env)) "projection families";
  let open Type_checker in
  let c = checker ~fuel env {(Names.find "Indexed" env.names) with line=max_int} in
  let proj s args i =
    let x = fresh c.a (apps c.a (const c s) args) in
    infer c true (mk c (Proj (s,i,x))) in
  require (same (proj "Independent" [] 1) (const c "True")) "nondependent proof";
  failure (fun () -> proj "Independent" [] 0);
  failure (fun () -> proj "Dependent" [] 1);
  failure (fun () -> proj "Dependent" [] 2);
  let args = [const c "Bool";nat c Z.zero] in
  require (same (proj "Indexed" args 1) (const c "Bool")) "indexed projection";
  failure (fun () -> proj "Indexed" args 2);
  failure (fun () -> proj "Indexed" args 4294967296);
  print_endline "Indexed and propositional projection checks passed"
