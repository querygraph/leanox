open Leanox

let fuel = 500000
let write path s = Out_channel.with_open_bin path (fun out -> output_string out s)
let require b msg = if not b then failwith msg
let checked jobs path =
  let env = Native.file ~jobs ~fuel path in
  Iarray.iter (function
    | Some (d,msg) -> failwith (d.Env.name ^ ": " ^ msg)
    | None -> ()) (Kernel.run ~jobs ~fuel env);
  env

let () =
  let dir = Filename.temp_dir "leanox project " "" in
  let file = Filename.concat dir in
  Fun.protect ~finally:(fun () ->
    Array.iter (fun f -> Sys.remove (file f)) (Sys.readdir dir);
    Unix.rmdir dir) (fun () ->
    let path = file "Main.lean" in
    let source stem = write (file (stem ^ ".lean")) in
    let reject text msg =
      write path text;
      let failure jobs = match Native.file ~jobs ~fuel path with
        | exception Failure s -> s
        | _ -> failwith ("accepted: " ^ text) in
      let s = failure 1 in
      require (failure 4 = s) "nondeterministic diagnostic";
      let rec contains i =
        i + String.length msg <= String.length s &&
        (String.sub s i (String.length msg) = msg || contains (i+1)) in
      require (contains 0) ("expected " ^ msg ^ ", got " ^ s)
    in
    source "Secret" "namespace A\nprivate def hidden := 7\npublic def shown := hidden\nend A";
    source "Second" "namespace A\nprivate def hidden := 9\ndef other := hidden\nend A";
    reject "import Secret\ndef leak := A.hidden" "unknown constant A.hidden";
    reject "import Secret\nprivate def A.shown := 9" "duplicate declaration A.shown";
    reject "private def twice := 1\ndef twice := 2" "duplicate declaration twice";
    write path "import Secret\nimport Second\ntheorem intact : A.shown + A.other = 16 := rfl";
    List.iter (fun jobs ->
      let env = checked jobs path in
      List.iter (fun id -> require (Env.Names.mem id env.names) id)
        ["_private.Secret.0.A.hidden";"_private.Second.0.A.hidden"]) [1;4];
    source "WithoutInit" "prelude\ndef leak (p : Prop) : Prop := p = p";
    reject "import WithoutInit" "unavailable generated dependency Eq";
    source "Left" "import Base\ndef hidden := 12";
    source "Base" "import Init\nnamespace Test\ndef addOne (n : Nat) := n + 1\nend Test";
    source "Right" "import Base\ndef leaked := hidden";
    reject "import Left\nimport Right" "unknown constant hidden";
    source "Right" "import Base\ndef hidden := 13";
    reject "import Left\nimport Right" "duplicate declaration hidden";
    source "Right" "import Base\ndef y := addOne 2";
    reject "import Left\nimport Right" "unknown constant addOne";
    source "Right" "import Base\nopen Test\ndef y := addOne 2";
    reject "import Right\ndef z := addOne 0" "unknown constant addOne";
    reject "import Left\nsection\nopen Test\nend\ndef z := addOne 0" "unknown constant addOne";
    reject "namespace U\nend V" "unmatched end V";
    reject "open Missing" "unknown namespace Missing";
    reject "import Does.Not.Exist" "missing import Does.Not.Exist";
    reject "import Main" "cyclic import";
    source "Back" "import Main";
    reject "import Back" "cyclic import";
    reject "def z := 3\nimport Left" "imports must precede";
    reject "section\nvariable (n : Nat)\nend\ndef bad := n" "unknown constant n";
    reject "variable (p : Prop) (h : p)\ntheorem bad : p := h" "unknown constant h";
    reject "variable (p : Prop) (h : p)\ninclude h\nomit h\ntheorem bad : p := h" "unknown constant h";
    reject "include ghost" "unknown section variable ghost";
    reject "variable (x : Nat)\nomit x\ntheorem bad : x = x := rfl" "cannot omit referenced section variable x";
    reject "universe u u" "duplicate universe";
    reject "universe u\ndef dup.{u} (A : Type u) := A" "duplicate universe";
    reject "variable (a : Nat) (a : Nat)" "duplicate variable";
    reject "set_option autoImplicit false\nvariable (a : Unbound)" "unknown constant Unbound";
    reject "namespace A\ndef n := 1\nend A\nnamespace B\ndef n := 2\nend B\nopen A B\ndef bad := n" "ambiguous identifier";
    let sections = checked 4 "../examples/Sections.lean" in
    require (Kernel.evaluate ~fuel sections "Sections.demo" ["7"] = "22") "section variables";
    write path "def one := 1\nvariable (x : Nat)\nsection\nvariable (y : Nat)\ndef pairSum := x + y + one\nend\ndef oneMore := x + one\ntheorem good : pairSum 2 3 = oneMore 5 := rfl";
    ignore (checked 4 path);
    source "Forward" "import Left\nimport Right\nimport Left";
    write path {|import Forward
import Right
namespace Test.Nested
inductive Tree where
  | tip (n : Nat)
  | branch (a b : Tree)
def size : Tree → Nat
  | Tree.tip n => addOne n
  | Tree.branch a b => size a + size b
def input := Tree.branch (.tip hidden) (.tip y)
def result := size input
end Nested
def shadow (addOne : Nat) : Nat := addOne
end Test
section
open Test.Nested
theorem resultTest : result = 17 := rfl
end
theorem rootTest : _root_.Test.shadow 9 = 9 := rfl|};
    let env = checked 4 path in
    require (Kernel.evaluate ~fuel env "Test.Nested.result" [] = "17") "qualified recursion";
    let export jobs =
      let env = checked jobs path in
      let out = file "out" in
      Out_channel.with_open_bin out (fun oc -> Emit.write ~jobs oc env);
      In_channel.with_open_bin out In_channel.input_all in
    require (export 1 = export 4) "different module exports";
    source "New" "import Base\ninstance newAdd : Add Nat where\n  add := Nat.mul";
    source "Original" "import Base\ndef normal (x y : Nat) := x + y";
    write path {|import New
import Original
theorem sibling : normal 2 3 = 5 := rfl
theorem imported : 2 + 3 = 6 := rfl|};
    ignore (checked 4 path);
    write path "import Forward";
    ignore (checked 4 path);
    write path {|module
public def depth : Nat → Nat
  | 0 => 0
  | .succ n => Nat.succ (depth n)
public def viaStep (n : Nat) := Nat.brecOn (motive := fun _ => Nat) n depth._f|};
    let env = checked 4 path in
    require (not (Env.Names.mem "depth._unsafe_rec" env.names))
      "runtime recursion leaked into the logical environment";
    List.iter (fun name ->
      require (Kernel.evaluate ~fuel env name ["5"] = "5") ("recursive helper " ^ name))
      ["depth";"depth._sunfold";"viaStep"];
    print_endline "Native project tests passed")
