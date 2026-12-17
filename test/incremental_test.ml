open Leanox

let fuel = 500000
let require b msg = if not b then failwith msg
let write file text = Out_channel.with_open_bin file (fun oc -> output_string oc text)
let read file = In_channel.with_open_bin file In_channel.input_all
let reject f = match f () with
  | exception Failure _ -> ()
  | _ -> failwith "accepted invalid project"

(* Recheck every successful incremental export with a clean sequential
   build. Failed builds must never replace the last usable snapshot. *)
let replay dir jobs =
  let path s = Filename.concat dir s in
  let source id = write (path (id ^ ".lean")) in
  let main = path "Main.lean" in
  let entry = source "Main" in
  let session = Incremental.create ~jobs ~fuel ~no_axioms:true main in
  let emit jobs env =
    let file = path "output.ndjson" in
    Out_channel.with_open_bin file (fun oc -> Emit.write ~jobs oc env);
    read file in
  let fresh () =
    let env = Native.file ~jobs:1 ~fuel main in
    Iarray.iter (function
      | None -> ()
      | Some (d,msg) -> failwith (d.Env.name ^ ": " ^ msg)) (Kernel.run ~jobs:1 ~fuel env);
    env in
  let check ?parsed ?elaborated ?checked ?value () =
    let {Incremental.stats;env;_} = Incremental.check session in
    let equal what expected actual = Option.iter (fun n ->
      require (n = actual) (Printf.sprintf "%s expected %d, got %d in %s" what n actual (read main)))
        expected in
    equal "parsed" parsed stats.parsed;
    equal "elaborated" elaborated stats.elaborated;
    equal "checked" checked stats.checked;
    Option.iter (fun expected ->
      require (Kernel.evaluate ~fuel env "result" [] = expected) ("wrong result, expected " ^ expected)) value;
    require (emit jobs env = emit 1 (fresh ())) ("different incremental export for " ^ read main)
  in
  let invalid () =
    reject (fun () -> Incremental.check session);
    reject fresh in
  let base_count = Iarray.length (Export.prelude ()).decls in
  let leaf n = source "Leaf" ("def seed := " ^ n ^ "\ndef independent := 5\n") in
  let use = "import Leaf\ndef result := seed + 1\ntheorem sample : result = 4 := rfl\n" in
  leaf "3"; entry use;
  check ~parsed:2 ~elaborated:4 ~checked:(base_count+4) ~value:"4" ();
  check ~parsed:0 ~elaborated:0 ~checked:0 ();
  (* A previously valid proof reads the changed definition through
     delta reduction even though its statement still mentions result. *)
  leaf "4"; invalid ();
  leaf "3"; check ~parsed:0 ~elaborated:0 ~checked:0 ();
  entry ("-- comment\n" ^ use); check ~parsed:1 ~elaborated:0 ~checked:0 ();
  entry ("import Leaf\ndef extra := 2\n" ^ String.sub use 12 (String.length use - 12));
  check ~elaborated:1 ~checked:1 ();
  (* Early cutoff for result. The final theorem needs no elaboration,
     but the kernel must still check the unfolding of seed. *)
  let chain n = entry ("def seed : Nat := " ^ n ^
      "\ndef result : Nat := seed + 1\ntheorem sample : result = 4 := rfl") in
  chain "3"; check ~value:"4" ();
  chain "(1 + 2)"; check ~elaborated:2 ~checked:3 ~value:"4" ();
  chain "4"; invalid ();
  chain "(1 + 2)"; check ~parsed:0 ~checked:0 ~value:"4" ();
  (* Reorder the statements. A former declaration has become a forward reference. *)
  entry "import Leaf\ntheorem sample : result = 4 := rfl\ndef result := seed + 1"; invalid ();
  entry "import Leaf\ntheorem p : seed = 3 := rfl\ntheorem q : seed = 3 := p";
  check ();
  entry "import Leaf\ntheorem p : seed = 3 := by exact Eq.refl seed\ntheorem q : seed = 3 := p";
  check ~elaborated:1 ~checked:1 ();
  entry "import Leaf\ntheorem p : seed = 3 := by exact Eq.refl 7\ntheorem q : seed = 3 := p";
  invalid ();
  entry "import Leaf\ntheorem p : seed = 3 := by exact Eq.refl seed\ntheorem q : seed = 3 := p";
  check ~parsed:0 ~checked:0 ();
  (* A binder rename can leave both the nameless type and body unchanged. *)
  let rename x y = source "Leaf" ("def pick (" ^ x ^ " " ^ y ^ " : Nat) := " ^ x ^ "\n") in
  entry "import Leaf\ndef result := pick (a := 2) (b := 5)\n";
  rename "a" "b"; check ~value:"2" ();
  rename "b" "a"; check ~elaborated:2 ~value:"5" ();
  rename "b" "c"; invalid ();
  rename "b" "a"; check ~elaborated:0 ~value:"5" ();
  leaf "3";
  (* The declaration and its body stay identical when the tag changes.
     A lookup in another file must still invalidate a cached match. *)
  let tagged attr = source "Leaf" (attr ^ "def marker : Nat := 2\n") in
  entry "import Leaf\ndef result : Nat := match 2 with | marker => 7 | _ => 0";
  tagged "@[match_pattern] "; check ~value:"7" ();
  tagged ""; invalid ();
  tagged "@[match_pattern] "; check ~elaborated:0 ~value:"7" ();
  entry "import Leaf\ndef result : Nat := match 2 with | marker => marker";
  tagged ""; check ~value:"2" ();
  tagged "@[match_pattern] "; invalid ();
  leaf "3";
  (* Changing an attribute keeps the declaration name and type. Only
     proofs looking up this head in the default simp set are affected. *)
  let rules attribute = source "Leaf" ("def bump (x : Nat) := 1 + x\n" ^ attribute ^
    "theorem rule (x : Nat) : bump x = x + 1 := Nat.add_comm 1 x\n") in
  entry {|
import Leaf
theorem readsRule (x : Nat) : bump x = x + 1 := by simp
theorem independent (x : Nat) : 0 + x = x := by simp
theorem explicitRule (x : Nat) : bump x = x + 1 := by simp only [rule]
|};
  rules "@[simp] "; check ();
  rules ""; invalid ();
  rules "@[simp] "; check ~elaborated:0 ~checked:0 ();
  (* A second edit must retain the original statement's allocation
     range even though the proof now belongs to a later command. *)
  List.iter (fun attr -> rules attr; check ~elaborated:2 ())
    ["@[simp 900] "; "@[simp 800] "];
  leaf "3";
  (* Quoted references are resolved at elaboration. Their resulting
     kernel terms contain strings instead of the source declarations. *)
  entry {|
import Leaf
namespace U
def chosen := ``seed
def tag : Lean.Name → Nat
  | ``seed => 1
  | _ => 0
end U
def result := U.tag `seed + U.tag U.chosen
|};
  check ~value:"2" ();
  source "Leaf" "def seed := 3\ndef U.seed := 11"; check ~value:"1" ();
  source "Leaf" "def unrelated := 3"; invalid ();
  leaf "3"; check ~value:"2" ();
  (* Negative lookups in a nested namespace and class search. *)
  let inside = "namespace U\ndef result := seed\nend U\ndef result := U.result" in
  entry ("import Leaf\n" ^ inside); check ~value:"3" ();
  source "Leaf" "def seed := 3\ndef U.seed := 11"; check ~value:"11" ();
  leaf "3"; check ~value:"3" ();
  entry "import Leaf\ndef result := 4 + 3"; check ~value:"7" ();
  source "Leaf" "instance useMul : Add Nat where\n  add := Nat.mul"; check ~value:"12" ();
  leaf "3"; check ~value:"7" ();
  (* Failure of a later prerequisite can change the selected output. *)
  let scores extra = source "Leaf" ({|
class Pick (β : semiOutParam Type) where pick : β
class Score (β : Type) where score : β → Nat
class Total where total : Nat
instance viaNat : Pick Nat := ⟨3⟩
instance viaBool : Pick Bool := ⟨true⟩
instance number : Score Nat := ⟨fun n => n⟩
instance totalPick {β : Type} [Pick β] [Score β] : Total where
  total := Score.score (Pick.pick (β := β))
|} ^ extra) in
  entry "import Leaf\ndef result := Total.total";
  scores ""; check ~value:"3" ();
  scores "instance flag : Score Bool := ⟨fun _ => 9⟩"; check ~value:"9" ();
  scores ""; check ~value:"3" ();
  leaf "3";
  (* Changing an unrelated name can claim a generated instance's name.
     Check both directions, keeping the instance at the same position. *)
  let anonymous reserved = source "Leaf" ("class Cost (α : Type) where cost : α → Nat\n" ^
    "def " ^ reserved ^ " := 19\ninstance : Cost Nat where cost x := x + 4\n") in
  entry "import Leaf\ndef result := Cost.cost 3";
  anonymous "unused"; check ~value:"7" ();
  anonymous "instCostNat"; check ~value:"7" ();
  entry "import Leaf\ndef result := @Cost.cost Nat instCostNat_1 3";
  check ~value:"7" ();
  anonymous "unused"; invalid ();
  entry "import Leaf\ndef result := @Cost.cost Nat instCostNat 3";
  check ~value:"7" ();
  (* Rebuild both generated proof dictionaries when a field is added. *)
  let record fields = source "Leaf" ("structure Key where\n  x : Nat\n" ^ fields ^
    "deriving BEq, ReflBEq, LawfulBEq\n") in
  entry "import Leaf\ndef result := if (Key.mk 1 == Key.mk 2) then 1 else 7";
  record ""; check ~value:"7" ();
  record "  y : Nat\n"; invalid ();
  entry "import Leaf\ndef result := if (Key.mk 1 2 == Key.mk 1 2) then 1 else 7";
  check ~value:"1" ();
  leaf "3";
  (* Position shifts, reordering a diamond and edits in a disjoint branch. *)
  source "A" "import Leaf\ndef left := seed + 1";
  source "B" "import Leaf\ndef right := independent + 1";
  entry "import A\nimport B\ndef result := left + right"; check ~value:"10" ();
  entry "import B\nimport A\ndef result := left + right"; check ~elaborated:0 ~checked:0 ~value:"10" ();
  source "B" "import Leaf\ndef right := independent + 1\ndef unused := 88";
  check ~parsed:1 ~elaborated:1 ~checked:1 ~value:"10" ();
  source "B" "import Main"; invalid ();
  source "B" "import Leaf\ndef right := independent + 1\ndef unused := 88";
  check ~parsed:0 ~checked:0 ();
  let box fields = source "Leaf" ("structure Box where\n" ^ fields) in
  entry "import Leaf\ndef box : Box := { x := 5, y := 8 }\ndef result := box.x";
  box "  x : Nat\n  y : Nat"; check ~value:"5" ();
  box "  y : Nat\n  x : Nat"; check ~value:"5" ();
  box "  y : Nat\n  z : Nat"; invalid ();
  let defaults field =
    source "Leaf" ("structure Sample where\n  x : Nat := 7\n  y : Nat := 8\n  z : Nat := " ^
      field ^ "\nderiving Inhabited\n") in
  entry "import Leaf\ndef result := (default : Sample).z + ({ y := 4 : Sample }).z";
  defaults "x"; check ~value:"14" ();
  defaults "y"; check ~value:"12" ();
  defaults "z"; invalid ();
  defaults "y"; check ~parsed:0 ~checked:0 ~value:"12" ();
  entry "variable (x : Nat)\ndef identity := x\ndef result := identity 4"; check ~value:"4" ();
  entry "variable (x : Bool)\ndef identity := x\ndef result := identity 4"; invalid ();
  entry "variable (x : Bool)\ndef identity := x\ndef result := identity Bool.true";
  check ~value:"Bool.true" ();
  (* Alias targets and protection can change while every type and
     body remains identical. Readers include both source and imports. *)
  let aliases modifier target = source "Leaf"
    ("namespace First\n" ^ modifier ^ "def number := 1\nend First\n" ^
     "def Second.number := 2\nnamespace View\nexport " ^ target ^ " (number)\nend View") in
  entry "import Leaf\nopen View\ndef result := number";
  aliases "" "First"; check ~value:"1" ();
  aliases "" "Second"; check ~value:"2" ();
  aliases "protected " "First"; invalid ();
  entry "import Leaf\nopen View (number) in\ndef result := number";
  check ~value:"1" ();
  aliases "protected " "Second"; check ~value:"2" ();
  aliases "protected " "First"; check ~value:"1" ();
  check ~parsed:0 ~elaborated:0 ~checked:0 ();
  entry "import Leaf\nopen First renaming number → x in\ndef result := x"; check ~value:"1" ();
  entry "import Leaf\nopen Second renaming number → x in\ndef result := x"; check ~value:"2" ();
  (* A helper is published with its enclosing command. Changing its
     captures changes the telescope seen by a separate client. *)
  let local expr = source "Leaf"
    ("def run (n : Nat) := inc n where inc (x : Nat) := " ^ expr) in
  entry "import Leaf\ndef result : Nat := run.inc (run 1)";
  local "x + 1"; check ~value:"3" ();
  check ~parsed:0 ~elaborated:0 ~checked:0 ~value:"3" ();
  local "x + 2"; check ~value:"5" ();
  local "x + n"; invalid ();
  entry "import Leaf\ndef result : Nat := run.inc 7 (run 1)";
  check ~value:"9" ();
  local "inc x"; invalid ();
  local "x + n"; check ~parsed:0 ~checked:0 ~value:"9" ();
  entry "axiom unchecked : Nat"; reject (fun () -> Incremental.check session);
  entry "def result := 1"; check ~value:"1" ();
  entry "def result := 2";
  reject (fun () -> Incremental.check ~validate_source:(fun ~inputs:_ _ ->
    failwith "source validation failed") session);
  entry "def result := 1"; check ~parsed:0 ~checked:0 ~value:"1" ();
  entry "def result := 2";
  reject (fun () -> Incremental.check ~validate:(fun _ _ -> failwith "oracle failure") session);
  entry "def result := 1"; check ~parsed:0 ~checked:0 ~value:"1" ();
  Incremental.reset session; check ~parsed:1 ~elaborated:1 ~checked:(base_count+1) ();
  (* A cached project may gain or lose a dependency on a bundled iterator. *)
  let iter = Incremental.create ~jobs ~fuel main in
  let check_base text axioms =
    entry text;
    let r = Incremental.check iter in
    require (r.stats.axioms=axioms && r.stats.checked=r.stats.declarations)
      "failed to replace loop prelude";
    require ((Incremental.check iter).stats.checked=0) "unchanged loop project rechecked" in
  check_base "def result := 0 -- for i in [:n] do" 0;
  check_base "def result : Option Unit := do for x in [1] do break" 1;
  reject (fun () -> Incremental.check session);
  (* Lean 4.37's range lemmas also use Classical.choice. *)
  check_base "def result : Option Unit := do for x in [:3] do break" 3;
  check_base "def result := 0" 0;
  (* Toggling a public import changes the helpers for Seal even though
     the file's private environment still contains the same PUnit. *)
  source "UnitBase" "module\nprelude\npublic inductive PUnit where | unit\n";
  let visibility public =
    entry ("module\nprelude\n" ^ (if public then "public " else "") ^
           "import UnitBase\npublic inductive Seal where | mk\n");
    check ();
    let result = Incremental.check session in
    require (result.stats.elaborated = 0) "unchanged module elaborated";
    require (Env.Names.mem "Seal.casesOn" result.env.names = public)
      "wrong casesOn visibility after import change" in
  List.iter visibility [false;true;false];
  (* Two independent proofs can request one equation in the same wave.
     Reusing the proofs after an exposure edit must update its name. *)
  let equations exposed =
    entry ("module\n" ^ (if exposed then "@[expose] " else "") ^
           "public def copyNat (n : Nat) := n\n" ^
           "public theorem first (n : Nat) : copyNat n = n := by rw [copyNat]\n" ^
           "public theorem second (n : Nat) : copyNat n = n := by simp only [copyNat]\n");
    check ();
    let result = Incremental.check session in
    let has id = Env.Names.mem id result.env.names in
    require (has "copyNat.eq_1" = exposed &&
             has "_private.Main.0.copyNat.eq_1" <> exposed)
      "equation theorem did not follow body exposure" in
  List.iter equations [false;true;false];
  entry ("module\nprivate def helper (n : Nat) := n\n" ^
         "public def outer (n : Nat) := helper n\n" ^
         "public theorem yes (n : Nat) : outer n = n := by rw [outer, helper]\n");
  check ();
  let env = (Incremental.check session).env in
  List.iter (fun id ->
    require (Env.Names.mem ("_private.Main.0." ^ id ^ ".eq_1") env.names)
      "missing private equation") ["helper";"outer"];
  (* A user-supplied prelude can change without any source edits. *)
  let prelude = path "custom.ndjson" in
  let replace n =
    source "Custom" ("def externalNumber := " ^ n);
    write prelude (emit 1 (Native.file ~jobs:1 ~fuel (path "Custom.lean"))) in
  replace "9"; entry "def result := externalNumber";
  let session = Incremental.create ~jobs ~fuel ~prelude main in
  let test expected =
    let r = Incremental.check session in
    require (r.stats.checked = r.stats.declarations) "prelude not fully checked";
    require (Kernel.evaluate ~fuel r.env "result" [] = expected) "stale prelude" in
  test "9"; replace "8"; test "8";
  write prelude "broken"; reject (fun () -> Incremental.check session)

let () =
  let dir = Filename.temp_dir "leanox-incremental-" "" in
  Fun.protect ~finally:(fun () ->
    Array.iter (fun f -> Sys.remove (Filename.concat dir f)) (Sys.readdir dir);
    Unix.rmdir dir) (fun () ->
      List.iter (replay dir) [1;4];
      print_endline "Incremental and clean builds agree after edits on one and four domains")
