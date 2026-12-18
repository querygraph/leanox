open Leanox

let require b msg = if not b then failwith msg

let with_input text f =
  let file = Filename.temp_file "leanox-test" ".ndjson" in
  Fun.protect ~finally:(fun () -> Sys.remove file) (fun () ->
    Out_channel.with_open_bin file (fun oc -> output_string oc text);
    f file)

let verdict jobs file =
  let env = Export.file ~jobs file in
  Kernel.run ~jobs ~fuel:500000 env |> Iarray.to_list
  |> List.filter_map (Option.map (fun (d,s) -> d.Env.name,s))

let check file names =
  let serial = verdict 1 file in
  require (List.map fst serial = names) ("wrong verdict: " ^ file);
  List.iter (fun n -> require (verdict n file = serial) ("nondeterminism: " ^ file)) [2;4]

let malformed text = with_input text (fun file ->
  match Export.file ~jobs:2 file with
  | exception Failure _ -> ()
  | _ -> failwith "malformed export accepted")

let () =
  let open Level in
  let u = Param "u" and v = Param "v" in
  require (equal (Max (u,Max (v,Succ u))) (Max (v,Succ u))) "dominated max";
  require (equal (Succ (Max (u,v))) (Max (Succ v,Succ u))) "successor";
  require (equal (Imax (Succ Zero,u)) u) "imax one";
  require (not (equal (Imax (u,v)) (Max (u,v)))) "impredicativity";
  let open Term in
  let a = arena ~shared:true in
  let ty = make a (Sort (Succ Zero)) in
  let pi x = make a (Pi (ty,x)) in
  let body = pi (make a (Bound 1)) and x = fresh a ty in
  let opened = inst a body x in
  require (match opened.node with Pi (_,v) -> v == x | _ -> false) "capture";
  require (show (abstract a x opened) = show body) "abstraction";
  let lam t = make a (Lam (ty,t)) in
  let f = lam (lam (lam (make a (Bound 2)))) in
  let y = fresh a ty in
  require (match (beta a f [x;y]).node with Lam (_,v) -> v == x | _ -> false) "beta";
  (* Bulk application substitutes the most recent argument first.
     Check offsets, bound indices under binders and outer references. *)
  let args = Array.init 14 (fun i -> make a (Nat (Z.of_int i))) in
  for base = 0 to 3 do
    for stop = base to Array.length args do
      for i = 0 to 18 do
        let index = make a (Bound i) in
        let term = pi (make a (App (index,lam (pi index)))) in
        let expected = ref term in
        for j = stop-1 downto base do expected := inst a !expected args.(j) done;
        require (same (instantiate_prefix a args base stop term) !expected) "bulk instantiation"
      done
    done
  done;
  for n = 0 to 20 do
    let xs = Parallel.init ~jobs:4 ~grain:3 n (fun i -> i * i) in
    require (xs = Iarray.init n (fun i -> i * i)) "parallel map"
  done;
  Parallel.with_pool (fun pool ->
    for round = 0 to 99 do
      let jobs = 1 + round mod 8 in
      List.iter (fun n ->
        let counters = Iarray.init n (fun _ -> Atomic.make 0) in
        let result = Parallel.init ~pool ~jobs ~grain:3 n (fun i ->
          Atomic.incr (Iarray.get counters i);
          round+i) in
        require (result = Iarray.init n (fun i -> round+i)) "stale pooled result";
        require (Iarray.for_all (fun c -> Atomic.get c = 1) counters) "pooled work count"
      ) [0;1;4;1003;7;22];
      match Parallel.init ~pool ~jobs ~grain:1 40 (fun i ->
        if i = 3 || i = 9 then failwith (string_of_int i)) with
      | exception Failure s when s = "3" -> ()
      | _ -> failwith "out-of-order pooled exception"
    done);
  if Parallel.capacity > 1 then begin
    let saved = ref None in
    (match Parallel.with_pool (fun pool ->
       saved := Some pool;
       Parallel.init ~pool ~jobs:2 ~grain:1 5 (fun _ -> raise Exit)) with
     | exception Exit -> ()
     | _ -> failwith "pool did not propagate exception");
    match Parallel.init ~pool:(Option.get !saved) ~jobs:2 ~grain:1 2 Fun.id with
    | exception Invalid_argument _ -> ()
    | _ -> failwith "closed pool accepted work"
  end;
  let counters = Iarray.init 10007 (fun _ -> Atomic.make 0) in
  let _ = Parallel.init ~jobs:4 ~grain:17 10007 (fun i ->
    Atomic.incr (Iarray.get counters i)) in
  require (Iarray.for_all (fun c -> Atomic.get c = 1) counters) "missing or repeated work";
  (match Parallel.init ~jobs:4 ~grain:1 40 (fun i -> if i = 3 || i = 9 then failwith (string_of_int i)) with
   | exception Failure s when s = "3" -> ()
   | _ -> failwith "out-of-order exception");
  check "data/ctor-type-names-own-ctor.ndjson" ["T.b"];
  check "data/ctor-type-names-a-field.ndjson" [];
  check "data/eta-struct-major-and.ndjson" [];
  check "data/eta-struct-major-and-no-whnf.ndjson" [];
  check "data/demo.ndjson" [];
  check "data/quotient.ndjson" [];
  check "data/inductive.ndjson" [];
  let env = Export.file ~jobs:3 "data/demo.ndjson" in
  require (Kernel.evaluate ~fuel:500000 env "factorial" ["25"] =
           "15511210043330985984000000") "bignum evaluation";
  let demo = In_channel.with_open_bin "data/demo.ndjson" In_channel.input_all in
  let tampered = String.split_on_char '\n' demo |> List.map (function
    | {|{"ie":1852,"lam":{"binderInfo":"default","body":1851,"name":18,"type":43}}|} ->
        {|{"ie":1852,"bvar":0}|}
    | line -> line) |> String.concat "\n" in
  with_input tampered (fun f -> check f ["twice_eq"]);
  let header = {|{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"B"}}
{"ie":9,"sort":0}
{"ie":3,"const":{"name":2,"us":[]}}
|} in
  malformed (header ^ {|{"ie":9,"bvar":0}|});
  malformed (header ^ {|{"ie":10,"sort":123}|});
  malformed (header ^ {|{"axiom":{"name":1,"type":9,"levelParams":[],"isUnsafe":true}}|});
  with_input (header ^ {|{"def":{"name":1,"type":9,"value":3,"safety":"safe","levelParams":[]}}
{"def":{"name":2,"type":9,"value":3,"safety":"safe","levelParams":[]}}
|}) (fun f -> check f ["A";"B"]);
  with_input (header ^ {|{"axiom":{"name":2,"type":9,"levelParams":[],"isUnsafe":false}}
{"thm":{"name":1,"type":9,"value":3,"levelParams":[]}}
|}) (fun f -> check f ["A"]);
  with_input (header ^ {|{"il":2,"param":1}
{"ie":4,"sort":2}
{"axiom":{"name":2,"type":4,"levelParams":[],"isUnsafe":false}}
|}) (fun f -> check f ["B"]);
  (* A worker that has met a constant under a later declaration must
     still refuse it under an earlier one. *)
  with_input (header ^ {|{"in":3,"str":{"pre":0,"str":"C"}}
{"def":{"name":1,"type":9,"value":3,"safety":"safe","levelParams":[]}}
{"axiom":{"name":2,"type":9,"levelParams":[],"isUnsafe":false}}
{"def":{"name":3,"type":9,"value":3,"safety":"safe","levelParams":[]}}
|}) (fun f ->
    check f ["A"];
    let store = Store.of_env (Export.file ~jobs:1 f) in
    let w = Nbe.create store in
    let index name = Hashtbl.find store.ids name in
    Nbe.check w ~fuel:1000 (index "C");
    match Nbe.check w ~fuel:1000 (index "A") with
    | exception Failure _ -> ()
    | () -> failwith "forward reference accepted from memory");
  (* Nothing safe may mention an unsafe or partial declaration, and
     nothing partial an unsafe one, whatever the worker remembers from
     a declaration that was allowed to. *)
  with_input (header ^ {|{"in":3,"str":{"pre":0,"str":"C"}}
{"axiom":{"name":2,"type":9,"levelParams":[],"isUnsafe":false}}
{"def":{"name":3,"type":9,"value":3,"safety":"safe","levelParams":[]}}
{"def":{"name":1,"type":9,"value":3,"safety":"safe","levelParams":[]}}
|}) (fun f ->
    let store = Store.of_env (Export.file ~jobs:1 f) in
    let index name = Hashtbl.find store.ids name in
    let mark name safety = store.decls.(index name) <- { (store.decls.(index name)) with safety } in
    let accepts w name = match Nbe.check w ~fuel:1000 (index name) with
      | exception Failure _ -> false | () -> true in
    require (let w = Nbe.create store in accepts w "C" && accepts w "A") "safe declarations";
    (* A store's safety marks never change under a worker: this one
       sees only the marked store, and what it learns checking the
       unsafe declaration must not let the safe one through. *)
    mark "B" Store.unsafe; mark "C" Store.unsafe;
    let w = Nbe.create store in
    require (accepts w "C") "unsafe may mention unsafe";
    require (not (accepts w "A")) "safe mentions unsafe";
    mark "A" Store.partial;
    require (not (accepts w "A")) "partial mentions unsafe";
    mark "B" Store.partial; mark "C" Store.partial;
    require (accepts w "C" && accepts w "A") "partial may mention partial";
    mark "A" Store.safe;
    require (not (accepts w "A")) "safe mentions partial");
  print_endline "Leanox tests passed"

let () =
  let schedule text =
    let _,_,_,stream = Parser.read (Lexing.from_string text) in
    let items = Parser.body ~jobs:2 stream in
    let commands = Parser.scoped ~module_name:"Example" ~owner:None ~private_imports:[]
      ~exists:(fun _ -> false) items in
    Native.layers (Env.of_list ~last_id:0 []) commands |> Dynarray.to_list
    |> List.map List.length in
  require (schedule {|
def a (x : Nat) := f x where f (y : Nat) := y + 1
def b (x : Nat) := f x where f (y : Nat) := y + 2
def combined := a.f (b.f 1)
|} = [2;1]) "helper dependencies must preserve independent layers";
  require (schedule {|
namespace Source
protected def value := 8
def other := 9
end Source
namespace View
export Source (other)
end View
open Source renaming value → n in
def left := n
open View in
def right := other
def joined := left + right
|} = [2;2;1]) "selective opens and exports should preserve parallelism";
  let family ns = "namespace " ^ ns ^ {|
inductive Tree (α : Type u) where
  | leaf (x : α)
  | pair (l r : Tree α)
deriving BEq, ReflBEq, LawfulBEq
end |} ^ ns ^ "\n" in
  require (schedule (family "A" ^ family "B" ^ family "C") = [3;3;3;3])
    "unrelated families sharing a short name must derive together";
  let pair ns = "namespace " ^ ns ^ {|
inductive Tree where
  | leaf (x : Nat)
  | pair (l r : Tree)
deriving Repr, Hashable
end |} ^ ns ^ "\n" in
  require (schedule (pair "A" ^ pair "B" ^ pair "C") = [3;3;3])
    "independent printers and hash functions should derive together";
  require (schedule "def Nat.twice (x : Nat) := x + x\ndef foo (x : Nat) := x.twice" = [1;1])
    "dotted method call depends on the definition";
  require (schedule "namespace X\ndef x := 1\ndef y := x\nend X" = [1;1])
    "bare names still depend on earlier definitions in their namespace";
  require (schedule {|
def inc (x : Nat) := 1 + x
def more (x : Nat) := 2 + x
@[simp] theorem one (x : Nat) : inc x = x + 1 := Nat.add_comm 1 x
@[simp] theorem two (x : Nat) : more x = x + 2 := Nat.add_comm 2 x
theorem t (x : Nat) : inc x = x + 1 := by simp
theorem u (x : Nat) : more x = x + 2 := by simp
theorem early (x : Nat) : inc x = 1 + x := by simp only [inc]
|} = [2;3;2]) "simp registrations and readers should each form a parallel layer"

let () =
  let native jobs file = Native.file ~jobs ~fuel:500000 file in
  let rejects text =
    with_input text (fun file ->
      let rejected jobs =
        match native jobs file with
        | exception Failure _ -> true
        | env -> Iarray.exists Option.is_some (Kernel.run ~jobs ~fuel:500000 env)
      in
      require (rejected 1 && rejected 4) ("should reject: " ^ text))
  in
  List.iter (fun jobs ->
    List.iter (fun file ->
      let env = native jobs file in
      let results = Kernel.run ~jobs ~fuel:500000 env in
      require (Iarray.for_all Option.is_none results) file)
      ["../examples/Anonymous.lean";"../examples/BooleanEquality.lean";"../proofs/BooleanEquality.lean";"../proofs/Simplification.lean";"../proofs/Representation.lean";"../examples/Display.lean";"../examples/Helpers.lean";"../proofs/LocalRec.lean";"../proofs/Resolution.lean";"../proofs/Bulk.lean";"../proofs/NoConfusion.lean";"../examples/Names.lean";"../proofs/NameParts.lean";"../examples/Arrays.lean";"../examples/Operators.lean";"../proofs/Operators.lean";"../proofs/Branches.lean";"../proofs/SectionUniverses.lean";"../proofs/Destructuring.lean";"../proofs/Quantifiers.lean";"../proofs/MatchPatterns.lean";"../examples/Patterns.lean";"../examples/Loops.lean";"../examples/Actions.lean";"../proofs/Actions.lean";"../examples/Outputs.lean";"../examples/Arguments.lean";"../examples/Inline.lean";"../examples/Defaults.lean";"../examples/Derived.lean";"../proofs/Logic.lean";"../examples/Conditions.lean";"../proofs/Native.lean";"../examples/Native.lean";"../proofs/Induction.lean";
       "../proofs/Tactics.lean";"../examples/Implicit.lean";"../examples/Demo.lean";"../examples/Inductive.lean";"../examples/Equations.lean";"../proofs/Equations.lean"];
    let env = native jobs "../examples/Native.lean" in
    require (Kernel.evaluate ~fuel:500000 env "sumSquares" ["7";"24"] = "625") "native eval")
    [1;2;4];
  with_input {|
theorem one (n : Nat) : ∃ m : Nat, m = n := by exists n
theorem two (n : Nat) : ∃ m k : Nat, m = k := by exists n, n
theorem next (p : Nat → Prop) (h : ∀ x, p x) : ∃ x, p x := by
  exists 1
  exact h 1
|} (fun path ->
    List.iter (fun jobs ->
      let env = native jobs path in
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs ~fuel:500000 env))
        "native exists proof failed kernel checking") [1;8]);
  with_input {|
structure Ticket where
  number : Nat
  valid : Bool

def ticketNumber (input : Option Ticket) : Option Nat := do
  let some { valid := true, number } ← pure input | return 0
  return number

def firstOnly (t : Ticket) : Nat :=
  match t with | { number, .. } => number

theorem firstHit : firstOnly ⟨7, true⟩ = 7 := rfl
theorem ticketHit : ticketNumber (some ⟨7, true⟩) = some 7 := rfl
theorem ticketMiss : ticketNumber (some ⟨7, false⟩) = some 0 := rfl
|} (fun path ->
    List.iter (fun jobs ->
      let env = native jobs path in
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs ~fuel:500000 env))
        "record patterns failed kernel checking") [1;8]);
  rejects {|
structure Both where
  left : Nat
  right : Nat
def bad (x : Both) : Nat := match x with | { left } => left
|};
  rejects "theorem wrong : ∃ n : Nat, n = 0 := by exists 1";
  rejects "theorem unavailable : ∃ n : Nat, n = n := by use 0";
  rejects "set_option maxRecDepth true in\ndef invalid := 1";
  rejects "set_option maxHeartbeats 500 in";
  rejects "theorem wrong (xs : List Nat) (i : Nat) : ∀ h, List.get xs ⟨i, h⟩ = 0 := by intro h; rfl";
  rejects "def f (n : Nat) := n\ndef bad := f (m := 1)";
  rejects "def f (n : Nat) := n\ndef bad := f (n := 1) (n := 2)";
  rejects "theorem bad (p q : Prop) (h : p ∨ q) : p := by cases h <;> assumption";
  rejects "def missing (P Q : Nat → Prop) [DecidablePred P] (i : Nat) : Bool := decide (Q i)";
  rejects "def missing (P : Nat → Nat → Prop) [DecidableRel P] (Q : Nat → Prop) (i : Nat) : Bool := decide (Q i)";
  rejects "theorem bad (p : Prop) (h : p ∨ p) : p := by cases h <;> rename_i hp; exact hp";
  rejects "theorem bad (n : Nat) : n = 0 := by cases n <;> rfl";
  rejects "theorem bad (n : Nat) : n = n := by induction n generalizing n <;> rfl";
  rejects "theorem bad (n : Nat) : n = n := by induction n generalizing missing <;> rfl";
  rejects "theorem bad (n : Nat) : n = 0 := by change _ = n; rfl";
  rejects "theorem bad (p : Prop) [d : Decidable p] : p := by cases d <;> assumption";
  rejects "theorem bad (p : Prop) [d : Decidable p] : True := by cases d with | isTrue h => exact True.intro | isTrue h => exact True.intro";
  rejects "theorem bad (p q : Prop) (h : p) : p ∧ q := by constructor <;> assumption";
  rejects "theorem bad (x : Bool) : x = x := by cases x\n  · rfl";
  rejects "theorem bad (p q : Prop) (h : p) : q := by simpa using h";
  rejects "theorem bad (x y : Nat) (h : x = y) : y = 0 := by simp_all";
  rejects "def bad (e : ∀ (α : Type), α → α) (i : ∀ {α : Type}, α → α) (n : Nat) := e n";
  rejects "def pick {n : Nat} (x : Nat) := x\ndef use (f : ∀ {n : Nat}, Nat → Nat) := f (n := 1) 0\ndef bad := use pick";
  rejects "def pick {n : Nat} (x : Fin n) := x\ndef use (f : ∀ (n : Nat), Fin n → Fin n) := 0\ndef bad := use pick";
  rejects "theorem guarded (n : Nat) (h : n = 0) : n + 0 = 0 := by rw [h]\ntheorem bad (n : Nat) : n + 0 = 0 := by rw [guarded]";
  rejects "def bad (n : Nat) := n 3";
  rejects "def bad (n : Nat) := n >> n";
  rejects "def bad := some 2 <|> some true";
  rejects "def bad (n : Nat) : Option Nat := some n >>= Nat.succ";
  rejects "def bad : List Nat := Nat.succ <$> [true]";
  rejects "def bad (xs : List Nat) : Prop := true ∈ xs";
  rejects "inductive X where | bad (f : Nat → Nat)\nderiving Hashable";
  rejects "inductive X where | bad (f : Nat → Nat)\nderiving Repr";
  rejects {|def bad := s!"{1"|};
  rejects {|def bad := s!"{}"|};
  rejects {|def bad := s!"{1 := 2}"|};
  rejects {|def bad := s! 42|};
  rejects {|def bad := "plain \{"|};
  rejects "inductive A where | a\nopen A\ndef bad := @recOn";
  rejects "inductive A where | a\nopen A\ndef bad := @ctorIdx";
  rejects "inductive A where | a (n : Nat)\nopen A\ndef bad := @noConfusion";
  rejects "set_option genCtorIdx false in\ninductive A where | a | b\ntheorem bad (h : A.a = A.b) : False := by injection h";
  rejects "set_option genCtorIdx false in\ninductive A where | a | b\ntheorem bad (h : A.a = A.b) : False := by contradiction";
  rejects "set_option genCtorIdx false in\ninductive A where | a | b\ndef bad := A.ctorIdx";
  rejects "set_option genCtorIdx false\ninductive A where | a | b\ndef bad := @A.a.elim.{1}";
  rejects "inductive A : Prop where | a\ndef bad := @A.ctorIdx";
  rejects "theorem bad (x y : Nat) (h : x = y) : x = y := by injection h";
  rejects "theorem bad (x y : Nat) (h : Nat.succ x = Nat.succ y) : False := by injection h";
  rejects "theorem bad (x y : Nat) (h : Nat.succ x = Nat.succ y) : x = y := by injection h with a b";
  rejects "theorem bad (h : True) : False := by injection h";
  rejects "theorem bad (x y : Nat) (h : Nat.succ x = Nat.succ y) : x = y := by injection h with e; exact e";
  rejects "def tail (a b c d e : Nat) := e\ndef bad := tail 0 1 2 3 true";
  rejects "protected def atomic := 5";
  rejects "namespace N\nprotected def f := 1\ndef bad := f\nend N";
  rejects "namespace N\nprotected def f := 1\nend N\nopen N\ndef bad := f";
  rejects "namespace N\nprotected def f := 1\nend N\nexport N (f)\ndef bad := f";
  rejects "namespace N\nprotected def f : Nat → Nat | 0 => 0 | k+1 => f k\nend N";
  rejects "def A.foo := 5\nopen A hiding foo\ndef bad := foo";
  rejects "def A.foo := 5\nopen A hiding missing";
  rejects "def A.foo := 5\nopen A (missing)";
  rejects "def A.foo := 5\nopen A renaming foo → bar\ndef bad := foo";
  rejects "def A.foo := 5\nopen A renaming foo → bar in\ndef ok := bar\ndef bad := bar";
  rejects "def A.foo := 5\nopen A (foo) in";
  rejects "def A.foo := 5\nexport A (bar)\ndef A.bar := 3";
  rejects "namespace N\ndef x := 4\nexport N (x)\nend N";
  rejects "def A.x := 4\ndef B.x := 5\nexport A (x)\nexport B (x)\ndef bad := x";
  rejects "def A.x := 4\ndef a := 7\ndef b := a\ndef c := b + x\nexport A (x)";
  rejects "variable {α} (i : Fin α) (f : α → α)";
  rejects "theorem bad (n : Nat) : n = 0 := by show n = n; rfl";
  rejects "variable {α : Type u}\ndef bad.{u} (β : Type u) := β";
  rejects "variable {α : Type u}\nset_option autoImplicit false\ndef bad (a : α) (β : Type u) := a";
  rejects "set_option autoImplicit false in\ndef bad (x : α) := x";
  rejects "set_option autoImplicit false\nset_option autoImplicit true in\ndef ok (x : α) := x\ndef bad (y : β) := y";
  rejects "variable (p : Prop) (h : p)\ninclude h in\ntheorem ok : p := h\ntheorem bad : p := h";
  rejects "def value := 4\nadd_decl_doc value";
  rejects "/-- Another doc. -/ add_decl_doc Nat";
  rejects "/-- Documented. -/ def value := 4\n/-- Repeated. -/ add_decl_doc value";
  rejects "namespace A\ndef onlyHere := 0\nend A\nopen A in\ndef one := onlyHere\ndef two := onlyHere";
  rejects "def bad := #[1,true]";
  rejects "def bad : List Nat := #[1,2]";
  rejects "def bad := #[1,2][2]";
  rejects "def bad := ``missing";
  rejects "def bad (x : Nat) := ``x";
  rejects "def bad := `` Name";
  rejects "def bad := ` foo";
  rejects "def bad := `Foo.«unfinished";
  rejects "def bad := 'ab'";
  rejects "def bad := '\\uD800'";
  rejects "def bad : String → Nat | \"a\" => 1";
  rejects "def bad : Nat → Nat | 'a' => 1 | _ => 0";
  rejects "def bad : Lean.Name → Nat | ``missing => 1 | _ => 0";
  rejects "def bad : Lean.Name → Nat | `foo => 1 | `foo => 2 | _ => 0";
  rejects "def bad (xs : Array Nat) (i : Nat) := xs[i]";
  rejects "def bad (xs : Array Nat) (i : Nat) (h : 0 < xs.size) := xs[i]'h";
  rejects "def bad (xs : Array Nat) := xs [0]?";
  rejects "def bad (xs : Array Nat) := xs[0] ?";
  rejects "def bad (xs : Array Nat) := xs.set 0 5";
  rejects "def bad := id (α := Bool) 1";
  rejects "def bad : Option Nat := do return true";
  rejects "def bad : Nat := ·";
  rejects "def bad : Nat → Nat := (· + ·)";
  rejects "def bad : Nat → Nat := fun | 0 => 1";
  rejects "def bad : Nat → Nat := fun | 0 | _, _ => 1";
  rejects "def bad : Option Nat → Nat | .some a b .. => a | none => 0";
  rejects "def bad : Option Nat → Nat | .some .. b => b | none => 0";
  rejects "def bad : Option Nat → Nat | x@(.some x) => x | none => 0";
  rejects "def bad : Option Unit := do break";
  rejects "def bad : Option Unit := do continue";
  rejects "def bad (x : Nat) : Option Unit := do x := 2";
  rejects "def bad : Option Nat := do let mut x := 0; x := true; return x";
  rejects "def bad : Option Nat := do let mut x := 0; x ← some true; return x";
  rejects "def bad : Option Nat := do let mut x := 0; let x := 1; return x";
  rejects "def bad : Option Unit := do for x in 42 do break";
  rejects "def bad : Option Unit := do for x in [1:5:0] do break";
  rejects "def bad : Option Unit := do for x in [1,2] do break; continue";
  rejects "def bad (x : Option (Option Nat)) : Option Nat := do let some a ← x; return a";
  rejects "def bad (x : Option Nat) : Option Nat := do let (a,b) ← x; return a";
  rejects "def bad : Option Nat := do let x ← 1; return x";
  rejects "def bad : Option Nat := do let x : Bool ← some 4; return 0";
  rejects "def bad : Option Nat := do let x ← some 3";
  rejects "def bad : Option Nat := do some 3; return 4";
  rejects "def bad : Option Nat := do let x ← some 3; return z";
  rejects "def bad : Nat := (← some 2)";
  rejects "def bad (v : Except Nat Nat) : Option Nat := do let x ← v; return x";
  rejects "def bad (x : Bool) : Option Nat := do if x then return 3";
  rejects "def bad := List.filter (tail := [3]) (p := fun _ => true)";
  rejects "def bad (x : Nat := true) := x";
  rejects "def bad (x : Nat := y) (y : Nat) := x + y";
  rejects "def bad (n : Nat) : Nat := match n with | 0 => 0 | k + 1 => bad (n := n)";
  rejects "theorem wrong : 0 = 1 := by split\n  · rfl\n  · rfl";
  rejects "theorem wrong : (if 2 ≤ 1 then 0 else 1) = 0 := by\n  split\n  · rfl\n  · rfl";
  rejects "theorem absent (p : Prop) : p ∨ ¬p := by\n  by_cases h : p\n  · left; assumption\n  · right; assumption";
  rejects "theorem stale : 1 = 1 := by unfold Nat.add; rfl";
  rejects "theorem missing (p q : Prop) (hp : p) : p ∧ q := by constructor; exact hp";
  rejects "theorem extra : True := by constructor; assumption";
  rejects "theorem hole : True := ?_";
  rejects "theorem wrong (p q : Prop) (hp : p) : p ∧ q := by refine ⟨hp, ?_⟩; exact hp";
  rejects "theorem swapped (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · exact hq\n  · exact hp";
  rejects "theorem bad (p : Prop) (h : p) : False := by apply h";
  rejects "theorem bad : 2 < 1 := by decide";
  rejects "theorem bad : ∃ x : Nat, x = 0 := ⟨1, rfl⟩";
  rejects "def bad (x : Nat) := if x then 1 else 0";
  rejects "def bad (x : Nat) := if x < 10 then true else 0";
  rejects "theorem fake : 1 = 2 := by change 1 = 1; rfl";
  rejects "theorem skipped (n : Nat) : n = n := by cases n with | zero => rfl";
  rejects "theorem badCase (n : Nat) : n = n := by cases n with | other => rfl";
  rejects "theorem excessIH (n : Nat) : n = n := by induction n with | zero => rfl | succ m ih extra => rfl";
  rejects "def wrongInference (n : Nat) := match n with | 0 => 1 | _ => Bool.false";
  rejects "theorem invalidRW (x y z : Nat) (h : x = y) : x = z := by rw [h]";
  rejects "theorem wrongRule (x : Nat) : x = x := by rw [x]";
  rejects "theorem unusedRule (x y : Nat) (h : x = y) : 1 = 1 := by rw [h]";
  rejects "def pair (p : Nat × Nat) : Bool := p.swap";
  rejects "def bogus (p : Nat × Nat) : Nat := p.nonexistent";
  rejects "def sameType {A : Type} (x y : A) := x\ndef broken := sameType 1 Bool.true";
  rejects "def missingInst {A : Type} (x : A) := x + x";
  rejects "class Invalid (α : outParam Type) (x : α) where val : Nat";
  rejects "class C (α : Type) where n : Nat\nclass D where v : Nat\ninstance missing {α : Type} [C α] : D := ⟨0⟩";
  rejects "class C (α : Type) (β : outParam Type) where f : α → β\ninstance nat : C Nat Nat := ⟨id⟩\ndef wrong : Bool := C.f 1";
  rejects "set_option autoImplicit false\nclass C (m : Type → Type) where method (xs : m α) : m α";
  rejects "class C (m : Type → Type) where method (xs : m α) : Missing α";
  rejects "@[match_pattern] theorem bad : True := True.intro";
  rejects "@[match_pattern] opaque bad : Bool := true";
  rejects "def noBodyImplicit (x : Nat) := (x : MissingType)";
  rejects "def unresolved (m : _) := 2";
  rejects "def wrong := Prod.{0,0,0} Nat Nat";
  rejects "def wrong := Prod.{1} Nat Bool";
  rejects "def plain (x : Nat) := some x\ndef bad : Option Nat → Nat | plain x => x | none => 0";
  rejects "@[match_pattern] def onlyNat := some 1\ndef bad : Option Bool → Nat | onlyNat => 1 | _ => 0";
  rejects "@[match_pattern] def one (x : Nat) := some x\ndef bad : Option Nat → Nat | one => 1 | none => 0";
  rejects "@[match_pattern] def copy (x : Nat) := (x,x)\ndef bad : Nat × Nat → Nat | copy x => x";
  rejects "@[match_pattern] def drop (x : Nat) := true\ndef bad : Bool → Nat | drop x => 1 | false => 0";
  rejects "@[match_pattern] def bump (x : Nat) := some (x+1)\ndef bad : Option Nat → Nat | bump x y => x | _ => 0";
  rejects "def ambiguous : Prop := ∀ x, x = x";
  rejects "def incompatible (p : Nat → Prop) (q : Bool → Prop) : Prop := ∃ x, p x ∧ q x";
  rejects "def shadowed (x : Nat) : Prop := ∀ x, x = x";
  rejects "def escape : Prop := ∀ x, ∀ (α : Type) (p : α → Prop), p x";
  rejects "def invalid [∀ x : Nat, Nat] := 0";
  rejects "class Mark (α : Type) where item : α\ndef wrong {F : Nat → Type} [∀ i, Mark (F i)] : Bool := Mark.item";
  rejects "instance notClass : Nat := 42";
  rejects "class Mark (α : Type) where item : α\ndef Plain := Mark Nat\ndef usePlain [Plain] := 0";
  rejects "def badLocal [Nat] := 3";
  rejects "def badSum (xs : List Bool) := xs.sum";
  rejects "def wrongMap (xs : List Nat) : List Bool := xs.map (fun x => x + 1)";
  rejects "def wrongReceiver (xs : List Nat) := xs.map Nat.succ 3";
  rejects "def bad : String := \"\\x1\"";
  rejects "def bad : String := \"\\q\"";
  rejects "def bad : String := \"unterminated";
  rejects "structure R where x : Nat; y : Nat\ndef bad : R := {x := 1, x := 2}";
  rejects "structure R where x : Nat\ndef bad : R := {x := Bool.true}";
  rejects "class C where val : Nat\ndef bad := C.val\ninstance late : C := .mk 1";
  rejects "class C where val : Nat\ninstance cycle [c : C] : C := c\ndef bad := C.val";
  rejects "theorem bad : Nat → True := by rintro (x : Bool); exact True.intro";
  rejects "theorem bad : True → True := by rintro -; assumption";
  rejects "theorem bad (p q : Prop) : p ∨ q → p := by rintro (h | h) <;> exact h";
  rejects "theorem bad (p q : Prop) : p ∨ q → p := by rintro (h | h); exact h";
  rejects "theorem bad (p q : Prop) (h : p ∧ q) : p ∧ q := by obtain ⟨_, _⟩ := h; exact h";
  rejects "theorem bad (p q : Prop) (h : p ∧ q) : p := by obtain ⟨hp, _⟩ : q ∧ p := h; exact hp";
  rejects "theorem bad (p : Nat × Nat) : False := by rcases p with ⟨x, y⟩; rfl";
  rejects "theorem bad (p : Nat × Nat) : True := by rcases p with ⟨x, x⟩; exact True.intro";
  rejects "theorem bad (p : Nat × Nat) : True := by rcases p with ⟨x, rfl⟩; exact True.intro";
  rejects "theorem bad (x : Nat) (h : x = x + 1) : True := by rcases h with rfl; exact True.intro";
  rejects "theorem bad (v : Option Nat) (h : v = some x) : x = Bool.true := rfl";
  rejects "theorem bad (α : Type) (v : Option α) (h : v = some x) : False := by assumption";
  rejects "theorem falseEquality : 1 = 2 := by rfl";
  rejects "theorem bad (P Q : Prop) (p : P) : Q := p";
  rejects "def loop : Nat := loop";
  rejects "def missing : Nat → Nat | 0 => 0";
  rejects "def repeatCase : Nat → Nat | _ => 0 | 1 => 1";
  rejects "def badCtor : Nat → Nat | .bogus => 0 | _ => 1";
  rejects "def arity : Nat → Nat | .succ x y => x | _ => 1";
  rejects "def duplicateVar : Nat → Nat → Nat | x, x => x";
  rejects "def badTypes : List Nat → Nat | [] => 3 | x :: xs => xs";
  rejects "def cycle : Nat → Nat | 0 => 0 | n + 1 => cycle (n + 1)";
  rejects "def grows : Nat → Nat | 0 => 0 | n + 1 => grows (n + 2)";
  rejects "def back : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => back (n + 2)";
  rejects "def noDecrease (m n : Nat) : Nat := match m with | 0 => 0 | k + 1 => noDecrease n k";
  rejects "def shadow : Nat → Nat | 0 => 0 | n + 1 => let n := 0; shadow n";
  rejects "def notRoot (n : Nat) : Nat := 1 + (match n with | 0 => 0 | k + 1 => notRoot k)";
  rejects "def late : Nat := later\ndef later := 1";
  rejects "def duplicate := 2\ndef duplicate := 1";
  rejects "def illTyped := (fun (P : Prop) => P) 1";
  rejects "theorem unproved (P : Prop) : P := by sorry";
  rejects "/- unterminated";
  rejects "theorem bad (n : Nat) (h : n = n) : False := by contradiction";
  rejects "inductive Bad where | fn (f : Nat → Nat) deriving BEq";
  rejects "inductive Bad where | x | y deriving BEq, LawfulBEq";
  rejects "inductive Bad where | x | y deriving BEq, ReflBEq, LawfulBEq\ntheorem wrong : (Bad.x == Bad.y) = true := rfl";
  rejects "inductive Bad where | x | y deriving BEq, BEq";
  (* A failed zero-rule lookup must not evaluate a symbolic sum by
     recursion on its right argument. Bound steps, not elapsed time. *)
  with_input {|
def shift (n : Nat) := 4096 + n
@[simp] theorem push (n : Nat) : shift n = n + 4096 := Nat.add_comm 4096 n
theorem nested (n : Nat) : shift (shift n) = n + 4096 + 4096 := by simp
|} (fun file ->
    let jobs = 4 and fuel = 10000 in
    let env = Native.file ~jobs ~fuel file in
    require (Iarray.for_all Option.is_none (Kernel.run ~jobs ~fuel env))
      "simp on a symbolic sum must stay within the step budget");
  (* Both rules prove convertible equations because tagged ignores its
     first argument. Check the dependency, not only the proof result. *)
  with_input {|
def marker (n : Nat) := n
def tagged (_tag x : Nat) := 1 + x
@[simp] theorem firstTag (x : Nat) : tagged (marker 0) x = x + 1 := Nat.add_comm 1 x
@[simp] theorem nextTag (x : Nat) : tagged (marker 1) x = x + 1 := Nat.add_comm 1 x
theorem selected (x : Nat) : tagged (marker 1) x = x + 1 := by simp
|} (fun file ->
    List.iter (fun jobs ->
      let env = native jobs file in
      let deps = Env.dependencies (Env.Names.find "selected" env.names) in
      require (List.mem "nextTag" deps && not (List.mem "firstTag" deps))
        "simp ignored nested literal discrimination") [1;8]);
  (* Only proof fields permit projection-based large elimination. *)
  with_input {|
structure Witnessed : Prop where
  witness : True

theorem reduceCases (h : Witnessed) :
    @Witnessed.casesOn (fun _ => Nat) h (fun _ => 42) = 42 := rfl
theorem reduceRec (h : Witnessed) :
    @Witnessed.recOn (fun _ => Nat) h (fun _ => 42) = 42 := rfl
inductive HasData : Prop where
  | mk (x : Nat)
|} (fun file ->
    List.iter (fun jobs ->
      let env = native jobs file in
      let uses name dep = List.mem dep (Env.dependencies (Env.Names.find name env.names)) in
      require (uses "Witnessed.recOn" "Witnessed.casesOn") "proof recOn alias";
      require (uses "HasData.casesOn" "HasData.rec") "data field needs the recursor";
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs ~fuel:500000 env))
        "elimination over propositions") [1;8]);
  (* The callback precedes a named argument and a computed receiver.
     Its type is available only after both have been elaborated. *)
  with_input {|
def List.withSeed {α β : Type} (_f : α → β → β) (seed : β) (_ : List α) : β :=
  seed

theorem computed {α β : Type} (a : α) (b : β) {f} :
    (List.cons a []).withSeed (seed := b) f = b := rfl
|} (fun file ->
    List.iter (fun jobs ->
      let env = native jobs file in
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs ~fuel:500000 env))
        "computed method receiver";
      let deps = Env.dependencies (Env.Names.find "computed" env.names) in
      require (List.mem "rfl" deps) "source rfl was expanded") [1;8]);
  rejects {|
def applyLater {α : Type} (f : α → α) (a : α) := f a
theorem escape {f} (α : Type) (a : α) : applyLater f a = applyLater f a := rfl
|};
  (* Expose the receiver's parameters in their underlying order. *)
  with_input {|
abbrev Flipped (α β : Type) := Prod β α
abbrev PairView (α β : Type) := Flipped α β
def Prod.pickRight {α β : Type} (_n : Nat) (p : PairView α β) : α := p.2
theorem throughAlias (p : Bool × Nat) : p.pickRight 1 = p.2 := rfl
|} (fun file ->
    List.iter (fun jobs ->
      let env = native jobs file in
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs ~fuel:500000 env))
        "receiver under two abbreviations") [1;8]);
  rejects {|
def Plain := Nat
def Nat.takePlain (x : Plain) : Nat := x
def invalid (x : Nat) := x.takePlain
|};
  let bridge = {|
class Bridge.{u, v} (F : Type u → Type v) where
  run : F PUnit
def atZero [b : Bridge Id.{0}] := b.run
def atOne [b : Bridge Id.{1}] := b.run
|} in
  rejects (bridge ^ "universe w\nvariable [b : Bridge Id.{w}]\ndef bad := atZero");
  rejects (bridge ^ "variable [b : Bridge Id]\ndef bad := Prod.mk atZero atOne");
  let simp_rule = "def f (x : Nat) := 1 + x\n" ^
    "@[simp] theorem move (x : Nat) : f x = x + 1 := Nat.add_comm 1 x\n" in
  rejects (simp_rule ^ "theorem bad (x : Nat) : f x = x + 1 := by simp only");
  rejects (simp_rule ^ "theorem bad (x : Nat) : f x = x + 1 := by simp [-move]");
  rejects (simp_rule ^ "theorem bad (x : Nat) : f x = x + 2 := by simp");
  rejects "def f (x : Nat) := 1 + x\ntheorem before (x : Nat) : f x = x + 1 := by simp\n@[simp] theorem after (x : Nat) : f x = x + 1 := Nat.add_comm 1 x";
  rejects "@[simp, simp] theorem duplicate (n : Nat) : n + 0 = n := rfl";
  rejects "def bad : Bool → Except String Nat := .ok";
  rejects "def bad : Nat → Nat × Bool := .mk 1";
  rejects "def bad (n : Nat) : Nat := match (generalizing := n) n with | _ => n";
  rejects "def bad (n : Nat) : Option Nat := do match (generalizing := true) n with | _ => return n";
  rejects "def F : Bool → Type | true => Nat | false => Bool\ndef bad (b : Bool) (x : F b) : Nat := match (generalizing := false) b with | true => Nat.succ x | false => 0";
  rejects "def escape (x : Option Nat) : Nat := if let some y := x then y else y";
  rejects "def badFallback (x : Option Nat) : Nat := if let some y := x then y else true";
  rejects "def noElse (x : Option Nat) : Nat := if let some y := x then y";
  rejects "def unbound (x : Option Nat) : Option Nat := do if let some y := x then return y else return y";
  rejects "def missing {α} (x : Nat) := x";
  rejects "def bad (b : Bool) : Nat := nomatch b";
  rejects "instance : Nat := 4";
  rejects "class Size (α : Type) where size : α → Nat\ninstance : Size Nat where size | 0 => 1";
  rejects "namespace A\ndef Bool.extra (x : Bool) := x\ndef bad (x : Bool) := x.extra\nend A";
  rejects "inductive Bits where | lo | hi deriving DecidableEq\ntheorem bad : Bits.lo = Bits.hi := by decide";
  rejects "inductive Bad where | fn (f : Nat → Nat) deriving DecidableEq";
  rejects "@[macro_inline] def loop : Nat → Nat | 0 => 0 | n + 1 => loop n";
  rejects "@[inline] theorem bad : True := True.intro";
  rejects "@[noinline] structure Bad where x : Nat";
  rejects "module\n@[macro_inline] public def hidden (x : Nat) := x";
  rejects "@[macro_inline] opaque invalid : Nat := 2";
  rejects "def f := go 0 where go : Nat → Nat | 0 => 0 | n+1 => go (n+1)";
  rejects "def go (n : Nat) := n\ndef f (x : Nat) := go x where go (y : Nat) : Nat := go y";
  rejects "def f (n : Nat) := go n where go (x : Nat) : Nat := true";
  rejects "def f := go where go := 1; go := 2";
  rejects "def f := let rec go (x : Nat) := x; go 1\ndef f.go := 2";
  rejects "def f := a 1 where a (x : Nat) := b x; b (y : Nat) := a y";
  rejects "def f := let rec go (x : Nat) := x; go 1\ndef g := go 3";
  rejects "def f := let rec go : Nat → Nat | 0 => 1; go 3";
  rejects "def f := let rec go (x : Nat) := later x; go 1\ndef later (x : Nat) := x";
  rejects "def f := go [2] where go : List Nat → Nat | [] => 0 | [_] => 1 | x::xs => go (x::xs)";
  rejects "@[unknown_attr] def bad := 0";
  rejects "inductive NoBase where | next (x : NoBase) deriving Inhabited";
  rejects "structure Hidden where\n  {n : Nat}\n  b : Bool\ndef bad : Hidden := { b := true }";
  rejects "structure Hidden where\n  {n : Nat}\n  i : Fin n\n  j : Fin n\ndef bad (i : Fin 2) (j : Fin 3) : Hidden := { i := i, j := j }";
  rejects "structure Need where n : Nat; b : Bool := true\ndef bad : Need := {}";
  rejects "structure Cycle where a : Nat := b; b : Nat := a\ndef bad : Cycle := {}";
  rejects "structure Self where x : Nat := x";
  rejects "structure Late where x : Nat := y; y := 3";
  rejects "structure Late where x := y; y := 3";
  rejects "structure Wrong where a : Bool := 3";
  rejects "structure Bad where x : Nat; x : Bool";
  rejects "structure D where x : Nat := 1\ndef bad : D := { x := 2, x := 3 }";
  rejects "structure D where x : Nat := 1\ndef bad : D := { y := 2 }";
  rejects "structure Both where x := 1\ninstance chosen : EmptyCollection Both := ⟨⟨5⟩⟩\ndef bad : Both := {}";
  rejects "inductive X where | a deriving Inhabited, Inhabited";
  rejects "inductive Bad where | mk (f : Bad → Nat)";
  rejects "def clash (x : Nat) := x\nnamespace Foreign\ndef clash (x : Nat) := x + 1\nend Foreign\nopen Foreign\ndef bad := clash 3";
  rejects "inductive Wrong where | bad : Nat";
  rejects "inductive Wrong | bad : Nat";
  rejects "structure Broken\n  x : Nat";
  rejects "inductive Bad : Type where | mk (a : Type)";
  rejects "inductive Bad (A : Type) where | mk : Bad Nat → Bad A";
  rejects "inductive Bad where | mk | mk";
  rejects "inductive W (A : Type) where | wrap (a : A)\ninductive Bad where | mk (x : W (Bad → Nat))";
  rejects "mutual inductive A where | mk (b : B) inductive B where | mk (f : A → Nat) end";
  let text = Buffer.create 10000 in
  for i = 0 to 199 do
    Printf.bprintf text "def n%d := %d\n" i i
  done;
  for i = 0 to 199 do
    Printf.bprintf text "theorem check%d : n%d + 1 = %d := by rfl\n" i i (i+1)
  done;
  with_input (Buffer.contents text) (fun file ->
    let env = native 4 file in
    require (Iarray.for_all Option.is_none (Kernel.run ~jobs:4 ~fuel:500000 env))
      "parallel elaboration";
    let render jobs = with_input "" (fun path ->
      Out_channel.with_open_bin path (fun out -> Emit.write ~jobs out env);
      require (verdict jobs path = []) "recheck multi-batch export";
      In_channel.with_open_bin path In_channel.input_all)
    in
    require (render 1 = render 4) "job-dependent multi-batch export");
  print_endline "Native tests passed"

let () =
  let canonical = {|{"app":{"arg":23,"fn":1001},"ie":992}|} in
  require (Record.decode canonical = Record.Application (992,1001,23)) "canonical decoder";
  require (match Record.decode (canonical ^ "X") with
    | Record.Invalid _ -> true | _ -> false) "trailing garbage";
  require (match Record.decode {|{"ie":992,"app":{"arg":23,"fn":1001}}|} with
    | Record.Json _ -> true | _ -> false) "reordered object fallback";
  let env = Export.file ~jobs:1 "data/demo.ndjson" in
  let recursor = Env.Names.find "Nat.rec" env.names in
  let bad = match recursor.kind with
    | Env.Recursor ({rules=rule::rest;_} as r) ->
        {recursor with kind=Env.Recursor {r with rules={rule with rhs=recursor.ty}::rest}}
    | _ -> failwith "missing Nat rule"
  in
  (match Kernel.check ~fuel:500000 env bad with
   | exception Failure _ -> ()
   | () -> failwith "ill-typed recursor rule accepted");
  print_endline "Decoder and rule tests passed"

let () =
  let env = Export.file ~jobs:2 "data/quotient.ndjson" in
  let ind = Env.Names.find "Quot.ind" env.names in
  let ctor = Env.Names.find "Quot.mk" env.names in
  (* Both signatures are well-formed in the same universe. Only the
     reconstructed quotient signature distinguishes the forged one. *)
  (match Kernel.check ~fuel:500000 env {ind with ty=ctor.ty} with
   | exception Failure s when String.starts_with ~prefix:"unexpected primitive signature" s -> ()
   | _ -> failwith "forged quotient signature accepted");
  print_endline "Quotient tests passed"

let () =
  (* An equality bucket can have thousands of indexed lemmas. Probe a
     nested literal, a whole-subtree wildcard and a failed lookup. *)
  let open Term in
  let open Env in
  let base = Export.prelude () in
  let d = Names.find "Nat.succ" base.names in
  let add env name priority suffix =
    let keys = ConstKey ("Eq",3)::Star::suffix in
    let rule = SimpTheorem {origin=name;priority;post=true;inv=false;perm=false;keys} in
    Simp_index.publish env {d with name} rule in
  let exact n = [ConstKey ("Nat.succ",1);LitNat (Z.of_int n);Star] in
  let indexed = List.fold_left (fun env i -> add env (string_of_int i) 1000 (exact i))
    (add base "general" 1000 [Star;Star]) (List.init 4096 Fun.id) in
  let extended = add indexed "preferred" 1100 (exact 73) in
  let find env i =
    let c = Type_checker.checker ~fuel:32 env {d with line=max_int} in
    let mk = make c.a in
    let n = mk (Nat (Z.of_int i)) in
    let x = mk (App (mk (Const ("Nat.succ",[])),n)) in
    Simp_index.candidates c (mk (Const ("Eq",[Level.Succ Level.Zero])))
      [mk (Const ("Nat",[]));x;n] |> List.map (fun (_,(_,name,_)) -> name) in
  require (find extended 73=["preferred";"general";"73"]) "simp priority or registration order";
  require (find extended 4096=["general"]) "simp wildcard consumed the wrong number of arguments";
  require (find indexed 73=["general";"73"]) "later registration changed a previous snapshot";
  require (find base 73=[]) "base environment mutated by simp registration";
  print_endline "Simplification discrimination tests passed";
  (* An open replacement includes both its own binder and two free
     indices. At every depth, preserve the former and shift the latter. *)
  let a = arena ~shared:false in
  let nat = make a (Const ("Nat",[])) in
  let bound i = make a (Bound i) in
  let lam t = make a (Lam (nat,t)) in
  let nested depth expr =
    let rec loop n x = if n=0 then x else loop (n-1) (lam x) in
    loop depth expr in
  let replacement offset =
    lam (apps a (bound 0) [bound (1+offset);bound (3+offset)]) in
  for depth=0 to 32 do
    for i=0 to 40 do
      let expect = if i<depth then bound i else if i=depth then replacement depth else bound (i-1) in
      let body = nested depth (bound i) in
      let result = Equation.instantiate_open a body (replacement 0) in
      require (same result (nested depth expect)) "open substitution captured an index"
    done
  done;
  (* The same DAG appears at depths zero and one. Both traversals
     rewrite it, with different results. Sharing must survive growth of
     the memo table, including a nested rewrite of the open argument. *)
  let rec shared n x =
    if n = 0 then x else shared (n-1) (make a (App (x,x))) in
  let tree x = shared 96 (make a (App (nat,x))) in
  let branch = tree (bound 1) in
  let body = make a (App (branch,lam branch)) in
  let expected = make a (App (tree (bound 0),lam (tree (replacement 1)))) in
  require (Equation.instantiate_open a body (replacement 0) == expected)
    "shared substitution lost binder depth";
  print_endline "Open substitution tests passed"

let () =
  (* Replace the Nat.succ rule by a direct self call on the same major.
     This is well typed but is not the constructor's computation rule. *)
  let open Term in
  let open Env in
  let env = Export.prelude () in
  let d = Names.find "Nat.rec" env.names in
  let a = {(arena ~shared:true) with next=env.last_id} in
  let fresh_node = make a in
  let rec change depth body =
    match body.node with
    | Lam (d,b) -> fresh_node (Lam (d,change (depth+1) b))
    | _ ->
        require (depth = 4) "Nat.succ rule arity";
        let var i = fresh_node (Bound i) in
        let major = apps a (fresh_node (Const ("Nat.succ",[]))) [var 0] in
        apps a (fresh_node (Const ("Nat.rec",List.map (fun p -> Level.Param p) d.params)))
          [var 3;var 2;var 1;major]
  in
  let fake,wrong = match d.kind with
    | Recursor ({rules=[z;s];_} as r) ->
        let wrong = {s with rhs=change 0 s.rhs} in
        {d with kind=Recursor {r with rules=[z;wrong]}},wrong
    | _ -> failwith "Nat.rec missing"
  in
  let c = Type_checker.checker ~fuel:500000 env fake in
  c.rules_visible <- true;
  let prefix,_ = Inductive.bind c 3 fake.ty in
  Inductive.check_rule c prefix [] [] "Nat" wrong;
  (match Kernel.check ~fuel:500000 env fake with
   | exception Failure msg when String.starts_with ~prefix:"incorrect recursor computation" msg -> ()
   | _ -> failwith "well-typed divergent rule accepted");
  let bad = match d.kind with
    | Recursor r -> {d with kind=Recursor {r with motives=2; minors=1}}
    | _ -> assert false in
  (match Kernel.check ~fuel:500000 env bad with
   | exception Failure _ -> ()
   | _ -> failwith "wrong motive count accepted");
  print_endline "Recursor reconstruction tests passed"

let () =
  let open Env in
  let emit jobs source =
    let env = Native.file ~jobs ~fuel:500000 source in
    with_input "" (fun path ->
      Out_channel.with_open_bin path (fun out -> Emit.write ~jobs out env);
      let replay = Export.file ~jobs path in
      require (Iarray.length replay.decls = Iarray.length env.decls) "export count";
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs ~fuel:500000 replay))
        "native export replay";
      Iarray.iter (fun d ->
        let d' = Names.find d.name replay.names in
        require (d.binders = d'.binders && d.domains = d'.domains) ("changed binder information of " ^ d.name);
        require (Term.same d.ty d'.ty) ("changed type of " ^ d.name)) env.decls;
      In_channel.with_open_bin path In_channel.input_all)
  in
  with_input {|
def nestedCallback (k : ({α : Type} → α → α) → Nat) : Nat :=
  k fun x => x
|} (fun source ->
    require (emit 1 source = emit 8 source) "nested callback binder export");
  let universes = "../examples/Universes.lean" in
  require (emit 1 universes = emit 8 universes) "parallel universe inference";
  let source = "../examples/Inductive.lean" in
  let implicit = emit 4 "../examples/Implicit.lean" in
  with_input implicit (fun prelude ->
    with_input "theorem afterImport : unwrap (Wrapped.value (keep 42)) = 42 := rfl" (fun path ->
      let env = Native.file ~jobs:4 ~fuel:500000 ~prelude path in
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs:4 ~fuel:500000 env))
        "implicit application after reimport"));
  ignore (emit 4 "../proofs/Tactics.lean");
  ignore (emit 4 "../proofs/Fold.lean");
  ignore (emit 4 "../proofs/Arithmetic.lean");
  ignore (emit 4 "../proofs/Batches.lean");
  ignore (emit 4 "../proofs/Equations.lean");
  let classes = "../examples/Classes.lean" in
  let exported = emit 4 classes in
  require (emit 1 classes = exported) "job-dependent instance selection";
  with_input exported (fun prelude ->
    with_input "theorem useDictionary : genericSum [7,8] = 15 := rfl" (fun path ->
      let env = Native.file ~jobs:4 ~fuel:500000 ~prelude path in
      require (Iarray.for_all Option.is_none (Kernel.run ~jobs:4 ~fuel:500000 env))
        "lost imported dictionary binders"));
  let equations = "../examples/Equations.lean" in
  require (emit 1 equations = emit 4 equations) "nondeterministic equation compilation";
  require (emit 1 source = emit 4 source) "job-dependent output";
  let native = Native.file ~jobs:4 ~fuel:500000 source in
  let standard = Export.file ~jobs:4 "data/inductive.ndjson" in
  List.iter (fun name ->
    let a = Names.find name native.names and b = Names.find name standard.names in
    require (Term.same a.ty b.ty) ("Lean recursor type: " ^ name);
    match a.kind,b.kind with
    | Recursor a,Recursor b ->
        require (List.equal (fun x y -> x.ctor=y.ctor && Term.same x.rhs y.rhs)
          a.rules b.rules) ("Lean recursor rule: " ^ name)
    | _ -> failwith "missing recursor")
    ["Peano.rec";"Boxed.rec";"Counted.rec";"InfTree.rec";"EvenSteps.rec";
     "OddSteps.rec";"Container.rec";"Nested.rec";"Nested.rec_1"];
  print_endline "Native export and Lean recursor comparisons passed"

let () =
  let native = Native.file ~jobs:4 ~fuel:500000 "../examples/Equations.lean" in
  let standard = Export.file ~jobs:4 "data/functions.ndjson" in
  require (Iarray.for_all Option.is_none (Kernel.run ~jobs:4 ~fuel:500000 standard))
    "standard Lean equations fixture";
  let eval env name args = Kernel.evaluate ~fuel:500000 env name args in
  let compare name args =
    let result = eval native name args in
    let expected = eval standard name args in
    require (result = expected)
      (Printf.sprintf "%s %s returned %s instead of %s" name (String.concat " " args) result expected)
  in
  ignore (Parallel.init ~jobs:4 ~grain:1 32 (fun i ->
    let n = string_of_int i in
    List.iter (fun name -> compare name [n]) ["factorial";"fib";"third";"isSmall"];
    List.iter (fun m ->
      compare "sumDown" [n;m]; compare "decideNat" [n;m]) ["0";"1";"17"]));
  require (eval native "fib" ["100"] = "354224848179261915075") "Fibonacci 100";
  print_endline "320 native and standard Lean equation evaluations agree"
