open Leanox

let check_equal label got expected =
  if got <> expected then failwith (Printf.sprintf "%s: got %S, expected %S" label got expected)

let with_dir f =
  let dir = Filename.temp_dir "leanox-test-" "" in
  Fun.protect ~finally:(fun () ->
    Array.iter (fun s -> Sys.remove (Filename.concat dir s)) (Sys.readdir dir);
    Unix.rmdir dir) (fun () -> f (Filename.concat dir))

let write path s = Out_channel.with_open_bin path (fun out -> output_string out s)
let read path = In_channel.with_open_bin path In_channel.input_all

let run path ?(status=0) ?(input="") exe args =
  write (path "stdin") input;
  let pid = In_channel.with_open_bin (path "stdin") (fun ic ->
    Out_channel.with_open_bin (path "stdout") (fun oc ->
      Unix.create_process exe (Array.of_list (exe::args)) (Unix.descr_of_in_channel ic)
        (Unix.descr_of_out_channel oc) Unix.stderr)) in
  if snd (Unix.waitpid [] pid) <> Unix.WEXITED status then
    failwith ("unexpected exit for " ^ String.concat " " (exe::args));
  read (path "stdout")

let batch path program inputs expected =
  let lines xs = String.concat "\n" xs ^ "\n" in
  let eval jobs = run path ~input:(lines inputs) program ["--batch";"-j";jobs] in
  check_equal "one domain" (eval "1") (lines expected);
  check_equal "four domains" (eval "4") (lines expected)

let compile path args =
  let binary = path "compiled program" in
  ignore (run path Sys.argv.(1) (["compile";"-j";"4";"-o";binary] @ args));
  binary

let scalar = ["factorial";"fib";"third";"isSmall";"sumDown";"decideNat"]

let compare_kernel path env program =
  let cases = List.concat_map (fun n ->
    let x = string_of_int n in
    let single = List.map (fun s -> s,[x]) (List.take 4 scalar) in
    let pairs = List.concat_map (fun y ->
      ["sumDown",[x;y];"decideNat",[x;y]]) ["0";"1";"17"] in
    single @ pairs) (List.init 32 Fun.id) in
  let inputs,expected = List.split (List.map (fun (name,args) ->
    let result = match Kernel.evaluate ~fuel:500000 env name args with
      | "Bool.true" -> "true" | "Bool.false" -> "false" | s -> s in
    "[" ^ String.concat "," (Printf.sprintf "%S" name::args) ^ "]",result) cases)
  in batch path program inputs expected

(* Small input bounds keep all expected results in OCaml machine integers.
   The test also checks boundary cases beyond a machine word. *)
let arithmetic path oracle =
  let rec gcd x y = if y = 0 then x else gcd y (x mod y) in
  let rec pow x n = if n = 0 then 1 else x * pow x (n-1) in
  let nonzero f value x y = if y = 0 then value x else f x y in
  let num f x y = string_of_int (f x y) in
  let pred f x y = string_of_bool (f x y) in
  let ops = [
    "Nat.add",num (+); "Nat.sub",num (fun x y -> max 0 (x-y)); "Nat.mul",num ( * );
    "Nat.div",num (nonzero (/) (fun _ -> 0)); "Nat.mod",num (nonzero (mod) Fun.id);
    "Nat.pow",num pow; "Nat.gcd",num gcd; "Nat.beq",pred (=); "Nat.ble",pred (<=);
    "Nat.land",num (land); "Nat.lor",num (lor); "Nat.xor",num (lxor);
    "Nat.shiftLeft",num (lsl); "Nat.shiftRight",num (lsr)] in
  let names = List.map fst ops in
  if List.sort compare names <> List.sort compare (List.map fst Primitive.operations) then
    failwith "missing arithmetic operation in tests";
  let small = List.concat_map (fun (name,f) ->
    List.concat_map (fun x ->
      List.init 6 (fun y -> name,string_of_int x,string_of_int y,f x y))
      [0;1;2;3;11;42;255;511;2048]) ops in
  let wide = "18446744073709551616" in
  let cases = small @ [
    "Nat.add",wide,"1","18446744073709551617";
    "Nat.sub",wide,"1","18446744073709551615";
    "Nat.pow","2","64",wide;
    "Nat.shiftLeft","1","64",wide;
    "Nat.shiftRight",wide,"64","1";
    "Nat.shiftRight","42",wide,"0";
    "Nat.shiftLeft","0",wide,"0";
    "Nat.gcd",wide,"12","4";
    "Nat.div",wide,"0","0";
    "Nat.mod",wide,"0",wide] in
  let source = path "Arithmetic.lean" in
  let prelude = "../lib/primitives.ndjson" in
  let lean = function "true" -> "Bool.true" | "false" -> "Bool.false" | s -> s in
  let proofs = List.mapi (fun i (name,x,y,expected) ->
    Printf.sprintf "theorem test%d : %s %s %s = %s := rfl\n" i name x y (lean expected)) cases in
  write source (String.concat "" proofs);
  if oracle then begin
    if run path "sh" ["../tools/primitives.sh"] <> read prelude then
      failwith "primitive reference differs from the pinned Lean toolchain";
    ignore (run path Sys.argv.(1) ["native";"--oracle";"--prelude";prelude;source])
  end else begin
    let program = compile path ("--native"::"--prelude"::prelude::source::names) in
    let inputs,expected = List.split (List.map (fun (name,x,y,v) ->
      Printf.sprintf "[%S,%s,%s]" name x y,v) cases) in
    batch path program inputs expected;
    check_equal "large power of one" (run path program ["Nat.pow";"1";"10000000"]) "1\n";
    ignore (run path ~status:2 program ["Nat.pow";"2";wide])
  end;
  Printf.printf "%d arithmetic equations passed (%s)\n%!" (List.length cases)
    (if oracle then "standard Lean" else "kernel and compiled code")

(* Each Pick has a concrete output. Check whether the solver can discharge
   the dependent Score obligation, retrying earlier choices on failure. *)
let instance_retry program path =
  let base = Native.file ~jobs:4 ~fuel:500000 "../examples/Outputs.lean" in
  let base = {base with instances=Env.Names.empty;dispatch=Env.Names.empty} in
  let get name = Env.Names.find ("Choices." ^ name) base.names in
  let register name env = Application.register env 1000 (get name) in
  let sample keys (number,flag) =
    let env = register "totalPick" base in
    let env = if number then register "natScore" env else env in
    let env = if flag then register "boolScore" env else env in
    let env = List.fold_right (fun k -> register (if k=1 then "viaNat" else "viaBool")) keys env in
    let c = Type_checker.checker ~fuel:500000 env {(get "totalPick") with line=max_int} in
    let goal = Term.apps c.a (Type_checker.const c "Choices.Total") [Type_checker.const c "Nat"] in
    let result = match Application.instance c [] goal with
      | exception Failure msg when String.starts_with ~prefix:"no instance for" msg -> 0
      | dict ->
          match snd (Term.spine dict) with
          | [_;{node=Const ("Nat",_);_};_;_] -> 1
          | [_;{node=Const ("Bool",_);_};_;_] -> 2
          | _ -> failwith "unexpected Total dictionary" in
    Yojson.Safe.to_string (`List [`String "Instances.choose";
      `List (List.map (fun k -> `Int k) keys);`Bool number;`Bool flag]),string_of_int result in
  let rec enumerate n keys =
    List.map (sample keys) [false,false;false,true;true,false;true,true] @
    (if n=0 then [] else List.concat_map (fun k -> enumerate (n-1) (k::keys)) [1;2]) in
  let inputs,expected = List.split (enumerate 7 []) in
  batch path program inputs expected;
  Printf.printf "%d dependent instance searches match the compiled Lean model\n%!" (List.length inputs)

(* Exhaustively compare the actual candidate index with the executable
   Lean model for sequences of up to seven registrations at three ranks. *)
let instance_order path =
  let program = compile path ["--native";"--no-axioms";"../proofs/Instances.lean";"Instances.preference";"Instances.dispatch";"Instances.choose"] in
  instance_retry program path;
  let ty = Term.make (Term.arena ~shared:true) (Term.Const ("C",[])) in
  let json xs = Yojson.Safe.to_string (`List (List.map (fun i -> `Int i) xs)) in
  let sample ps =
    let indexed = List.mapi (fun i p ->
      p,Env.{name=string_of_int i;params=[];binders=[];labels=[];domains=[];body_binders=[];synth_order=[];ty;kind=Axiom;line=i+1}) ps in
    let env = List.fold_left (fun env (p,d) -> Application.register ~imported:true env p d)
      (Env.of_list ~last_id:1 []) indexed in
    let actual = Option.value ~default:[] (Env.candidates env "C")
      |> List.map (fun (_,d) -> int_of_string d.Env.name) in
    let expected = List.rev indexed |> List.stable_sort (fun (p,_) (q,_) -> Int.compare q p)
      |> List.map (fun (_,d) -> int_of_string d.Env.name) in
    check_equal "instance priority" (json actual) (json expected);
    "[\"Instances.preference\"," ^ json ps ^ "]",json actual in
  let rec sequences n acc =
    sample acc :: (if n = 0 then [] else
      List.concat_map (fun p -> sequences (n-1) (p::acc)) [100;1000;2000]) in
  let inputs,expected = List.split (sequences 7 []) in
  batch path program inputs expected;
  Printf.printf "%d instance orders match the compiled Lean model\n%!" (List.length inputs);
  let env = Export.prelude () in
  let a = { (Term.arena ~shared:true) with next=env.last_id } in
  let mk = Term.make a in
  let head = mk (Term.Const ("Inhabited",[])) in
  let app x = mk (Term.App (head,x)) in
  let target = app (mk (Term.Const ("Nat",[]))) in
  let other = app (mk (Term.Const ("Bool",[]))) in
  let generic = mk (Term.Pi (mk (Term.Sort (Level.Succ Zero)),app (mk (Term.Bound 0)))) in
  let dispatch entries =
    let entries = List.mapi (fun i (p,tag) ->
      let ty = match tag with 0 -> generic | 1 -> target | _ -> other in
      p,tag,Env.{name=string_of_int (i*3+tag);params=[];binders=[];labels=[];domains=[];body_binders=[];synth_order=[];ty;kind=Axiom;line=i+1}) entries in
    let index = List.fold_left (fun e (p,_,d) -> Application.register ~imported:true e p d) env entries in
    let actual = Application.candidates index "Inhabited" target
      |> List.map (fun (_,d) -> int_of_string d.Env.name) in
    let pairs = List.map (fun (p,k,_) -> `List [`Int p;`Int k]) entries in
    Yojson.Safe.to_string (`List [`String "Instances.dispatch";`List pairs]),json actual in
  let rec enumerate n acc =
    dispatch acc :: (if n=0 then [] else
      List.concat_map (fun p -> List.concat_map (fun tag -> enumerate (n-1) ((p,tag)::acc))
        [0;1;2]) [100;1000]) in
  let inputs,expected = List.split (enumerate 5 []) in
  batch path program inputs expected;
  Printf.printf "%d indexed searches match the compiled Lean model\n%!" (List.length inputs)

let reference_balance path =
  let program = compile path ["--native";"--no-axioms";"../proofs/Ownership.lean";"Ownership.trace"] in
  let open Lean_ir in
  let encode f xs = Yojson.Safe.to_string (`List (List.map f xs)) in
  let sample uses =
    let rec build next = function
      | [] -> Return 0
      | take::rest ->
          let borrowed = if take then [] else [0] in
          Let (next,Direct ("use",[1],borrowed),build (next+1) rest) in
    let rec events = function
      | Return _ -> []
      | Refcount (1,n,b) -> (if n>0 then 2 else 3) :: events b
      | Refcount (_,_,b) -> events b
      | Let (_,Direct (_,_,borrowed),b) -> (if borrowed=[] then 1 else 0) :: events b
      | _ -> failwith "unexpected ownership trace" in
    let code = manage [1] (build 2 uses) in
    validate {id="trace";arity=1;max_var=List.length uses+1;code};
    {|["Ownership.trace",|} ^ encode (fun b -> `Bool b) uses ^ "]",
    encode (fun i -> `Int i) (events code) in
  let rec sequences n acc = sample acc :: if n=0 then [] else
    sequences (n-1) (true::acc) @ sequences (n-1) (false::acc) in
  let inputs,expected = List.split (sequences 10 []) in
  batch path program inputs expected;
  let reject code =
    match validate {id="invalid";arity=1;max_var=2;code} with
    | exception Failure _ -> ()
    | () -> failwith "accepted an unbalanced IR path" in
  reject (Return 0);
  reject (Refcount (1,-1,Return 1));
  reject (Let (2,Direct ("alias",[1;1],[1]),Return 2));
  reject (Let (2,Direct ("cached",[],[]),Refcount (1,-1,Return 2)));
  Printf.printf "%d reference traces match the compiled Lean model\n%!" (List.length inputs)

let conditionals path =
  let entries = List.map (fun n -> "Conditions." ^ n)
    ["gated";"same";"lazyPower";"lazyBool";"choose";"pick";"inRange"] in
  let file = "../examples/Conditions.lean" in
  let program = compile path (["--native";"--no-axioms";file] @ entries) in
  let env = Native.file ~jobs:4 ~fuel:500000 file in
  let rows = List.init 256 (fun n ->
    let x = string_of_int n in
    let result = Kernel.evaluate ~fuel:500000 env "Conditions.gated" [x] in
    Printf.sprintf {|["Conditions.gated",%s]|} x,result) in
  let inputs,results = List.split rows in
  batch path program inputs results;
  batch path program
    [{|["Conditions.lazyPower",10000000]|};{|["Conditions.lazyPower",7]|};
     {|["Conditions.lazyBool",true,10000000]|};{|["Conditions.lazyBool",false,1]|};
     {|["Conditions.choose",false,[1],[2,3]]|};{|["Conditions.same",3,3]|};
     {|["Conditions.pick",1]|};{|["Conditions.pick",12]|};{|["Conditions.inRange",0,5,5]|}]
    ["10000000";"128";"true";"true";"[2,3]";"true";"1";"8";"false"];
  print_endline "256 conditional evaluations agree with the kernel and lazy branches pass"

let visibility path =
  let program = compile path ["--native";"--no-axioms";"../proofs/Visibility.lean";
    "Visibility.visibility"] in
  let flags = [false,false;true,false;false,true;true,true] in
  let sample edges full =
    let result = List.fold_left (fun a (exported,all) ->
      Option.bind a (fun full ->
        Module_header.through ~full {id="Test";meta=false;exported;all}))
        (Some full) edges in
    let pairs = List.map (fun (a,b) -> `List [`Bool a;`Bool b]) edges in
    let input = `List [`String "Visibility.visibility";`Bool full;`List pairs] in
    Yojson.Safe.to_string input,(match result with None -> "0" | Some false -> "1" | Some true -> "2") in
  let rec paths n acc =
    sample acc false :: sample acc true :: (if n=0 then [] else
      List.concat_map (fun pair -> paths (n-1) (pair::acc)) flags) in
  let inputs,expected = List.split (paths 6 []) in
  batch path program inputs expected;
  Printf.printf "%d import paths agree with the compiled visibility model\n%!" (List.length inputs)

(* Compare the substitution used by macro expansion with the compiled
   model, retaining outer bound variables as well as shadowed ones. *)
let substitution path =
  let program = compile path ["--native";"--no-axioms";"../proofs/Inlining.lean";
                              "InliningProof.atDepth"] in
  let open Term in
  let a = arena ~shared:false in
  let mk = make a in
  let ty = mk (Const ("Nat",[])) in
  let rec nest k x = if k=0 then x else nest (k-1) (mk (Let (ty,mk (Nat Z.zero),x,false))) in
  let rec read x = match x.node with
    | Let (_,_,b,_) -> read b
    | Bound i -> 2*i
    | Nat n -> 2*Z.to_int n+1
    | _ -> failwith "bad substitution result" in
  let cases = List.init 32 (fun depth ->
    List.init 40 (fun i ->
      List.map (fun v ->
        let fn = mk (Lam (ty,nest depth (mk (Bound i)))) in
        let result = beta a fn [mk (Nat (Z.of_int v))] in
        Printf.sprintf {|["InliningProof.atDepth",%d,%d,%d]|} depth i v,
        string_of_int (read result)) [0;1;123456]) |> List.concat) |> List.concat in
  let inputs,outputs = List.split cases in
  batch path program inputs outputs;
  Printf.printf "%d substitutions under let binders match the compiled Lean model\n%!" (List.length inputs)

let inlining path =
  let file = "../examples/Inline.lean" in
  let env = Native.file ~jobs:4 ~fuel:500000 file in
  let has caller callee =
    let f = Lower.lower ~fuel:500000 env ("Inlining." ^ caller) in
    Lower.Dependencies.mem ("Inlining." ^ callee) f.deps in
  if has "calculate" "twice" || has "calculate" "bump" ||
     not (has "calculate" "multiply") || has "constantCase" "classify" ||
     not (has "dynamicCase" "classify") || has "gated" "choose" ||
     not (has "usePartial" "twice") then failwith "unexpected inline decision";
  let names = ["calculate";"constantCase";"dynamicCase";"nested";"gated";"usePartial";
               "accumulate";"doubleDown";"trim";"quotient";"residue"] in
  let program = compile path (["--native";"--no-axioms";file] @
      List.map (fun n -> "Inlining." ^ n) names) in
  let cases = List.concat_map (fun n ->
    let example name result =
      Printf.sprintf {|["Inlining.%s",%d]|} name n,string_of_int result in
    [example "calculate" ((n+6)*3*n);example "constantCase" (n+11);
     example "nested" (if n=0 then 5 else 8);example "usePartial" (n+6)])
      (List.init 128 Fun.id) in
  let loops = List.concat_map (fun name ->
    List.concat_map (fun n ->
      List.map (fun acc ->
        let entry = "Inlining." ^ name in
        let args = [string_of_int n;acc] in
        let answer = Kernel.evaluate ~fuel:500000 env entry args in
        Printf.sprintf {|["%s",%d,%s]|} entry n acc,answer)
        ["0";"1";"49";string_of_int (max_int-50);string_of_int max_int;
         "4611686018427387904";"18446744073709551616"])
      [0;1;2;5;8;16;32;64]) ["accumulate";"doubleDown";"trim";"quotient";"residue"] in
  let inputs,outputs = List.split (
    [{|["Inlining.gated",1000000000000]|},"37";{|["Inlining.gated",0]|},"1";
     {|["Inlining.dynamicCase",false]|},"7";{|["Inlining.dynamicCase",true]|},"11"] @ cases @ loops) in
  batch path program inputs outputs;
  Printf.printf "%d checks of specialized calls, partial applications and lazy arguments passed\n%!" (List.length inputs)

(* Compare elaborated application spines with the compiled model for all
   assignments of ten explicit slots. Supply names in reverse order,
   alternately before and after the positional values. *)
let argument_order path =
  let program = compile path ["--native";"--no-axioms";"../proofs/ArgumentOrder.lean";"ArgumentOrder.place"] in
  let src = Buffer.create 120000 in
  let slots = List.init 10 Fun.id in
  let label i = "x" ^ string_of_int i in
  let formals = String.concat " " (List.map label slots) in
  Printf.bprintf src "def target (%s : Nat) := x0\n" formals;
  let tests = List.init 1024 (fun mask ->
    let reserved i = mask land (1 lsl i) <> 0 in
    let pairs = List.map (fun i -> `List [`Bool (reserved i);`Int (i+100)]) slots in
    let names,free = List.partition reserved slots in
    let named = List.rev_map (fun i -> Printf.sprintf "(%s := %d)" (label i) (i+100)) names in
    let positional = List.mapi (fun i _ -> i+1) free in
    let args = List.map string_of_int positional in
    let args = if mask mod 2=0 then named @ args else args @ named in
    let name = "sample" ^ string_of_int mask in
    Printf.bprintf src "def %s := target %s\n" name (String.concat " " args);
    let input = `List [`String "ArgumentOrder.place";`List pairs;`List (List.map (fun n -> `Int n) positional)] in
    name,Yojson.Safe.to_string input) in
  let file = path "Calls.lean" in
  write file (Buffer.contents src);
  let env = Native.file ~jobs:4 ~fuel:500000 file in
  if not (Iarray.for_all Option.is_none (Kernel.run ~jobs:4 ~fuel:500000 env)) then
    failwith "invalid generated calls";
  let inputs,actual = List.split (List.map (fun (name,input) ->
    let d = Env.Names.find name env.names in
    let args = match d.kind with
      | Definition (_,body) -> snd (Term.spine body)
      | _ -> failwith "expected definition" in
    (* Lean elaborates typed numeric arguments through OfNat.ofNat.
       Compare their natural values, preserving the slots unmodified. *)
    let c = Type_checker.checker ~fuel:500000 env d in
    let nat x = match (Type_checker.whnf c x).node with
      | Nat n -> `Int (Z.to_int n) | _ -> failwith "expected natural argument" in
    input,Yojson.Safe.to_string (`List (List.map nat args))) tests) in
  batch path program inputs actual;
  Printf.printf "%d named argument layouts match the compiled Lean model\n%!" (List.length inputs)

let actions path =
  let program = compile path ["--native";"--no-axioms";"../examples/Actions.lean";
    "Actions.run";"Actions.recovered";"Actions.double";"Actions.lazyDefault";"Actions.identity";"Actions.unpack";"Actions.skipped";"Order.selected"] in
  let two = List.init 1024 (fun i ->
    let x = i / 32 and y = i mod 32 in
    let row name result =
      Printf.sprintf {|["Actions.%s",%d,%d]|} name x y,string_of_int result in
    [row "run" (if x=0 || y=0 then 500 else if y<>1 then 99 else if x=3 then 7 else x+y);
     row "recovered" (if x=0 || y=0 then 42 else x+y);
     Printf.sprintf {|["Actions.unpack",%d,%d]|} x y,
     (if x=0 then {|{"ctor":"Option.none","fields":[]}|}
      else Printf.sprintf {|{"ctor":"Option.some","fields":[%d]}|} (if x=y then 0 else x+y))]) in
  let one = List.init 256 (fun n ->
    let row name result = Printf.sprintf {|["%s",%d]|} name n,string_of_int result in
    [row "Actions.double" (if n=0 then 17 else 2*n);
     row "Actions.identity" (n+3);row "Actions.lazyDefault" n;row "Actions.skipped" 88;row "Order.selected" (n+2)]) in
  let inputs,expected = List.split (List.concat (two @ one)) in
  batch path program inputs expected;
  Printf.printf "%d sequencing, lazy default and instance selection calls agree\n%!" (List.length inputs)

let boolean_equality path =
  let program = compile path ["--native";"--no-axioms";"../examples/BooleanEquality.lean";
    "Compare.same";"Compare.parity";"Compare.color"] in
  let pairs = List.concat (List.init 1024 (fun i ->
    let x = i / 32 and y = i mod 32 in
    let row name b =
      Printf.sprintf {|["Compare.%s",%d,%d]|} name x y,string_of_bool b in
    [row "same" (x=y);row "parity" (x mod 2=y mod 2)])) in
  let colors = ["red";"green";"blue";"cyan";"yellow";"black";"white";"gray";"purple";"orange"] in
  let tags = List.concat_map (fun x -> List.map (fun y ->
    Printf.sprintf {|["Compare.color","Compare.Color.%s",{"ctor":"Compare.Color.%s","fields":[]} ]|} x y,
    string_of_bool (x=y)) colors) colors in
  let inputs,expected = List.split (pairs @ tags) in
  batch path program inputs expected;
  List.iter (fun bad ->
    ignore (run path ~status:2 program ["Compare.color";{|"Compare.Color.red"|};bad]))
    [{|"Bool.false"|};{|{"ctor":"Compare.Color.blue","fields":[1]}|}];
  Printf.printf "%d recursive, custom and enum comparisons agree\n%!" (List.length inputs)

let native path =
  boolean_equality path;
  actions path;
  argument_order path;
  let output = compile path ["--native";"--no-axioms";"../examples/Outputs.lean";
                             "Outputs.run";"Outputs.direct";"Choices.backtrack";"Methods.run"] in
  let pairs = List.init 256 (fun mask ->
    let flags = List.init 8 (fun i -> mask land (1 lsl i)<>0) in
    let xs = List.map (fun b -> if b then 3 else 1) flags in
    let row name arg = Yojson.Safe.to_string (`List [`String name;arg]) in
    let args = `List (List.map (fun b -> `Bool b) flags) in
    [row "Outputs.run" args,string_of_int (List.fold_left (+) 0 xs);
     row "Outputs.direct" args,Yojson.Safe.to_string (`List (List.map (fun n -> `Int n) xs));
     row "Methods.run" (`List (List.map (fun n -> `Int n) xs)),Yojson.Safe.to_string (`List (List.map (fun n -> `Int n) xs));
     row "Choices.backtrack" (`Int mask),string_of_int (mask+1)]) in
  let inputs,expected = List.split (List.concat pairs) in
  batch path output inputs expected;
  Printf.printf "%d output parameter and backtracking calls agree\n%!" (List.length inputs);
  substitution path;
  inlining path;
  let arguments = compile path ["--native";"--no-axioms";"../examples/Arguments.lean";
    "Arguments.run";"Arguments.bump";"Arguments.sum";"Arguments.prepend"] in
  let inputs,outputs = List.init 128 (fun n ->
    Printf.sprintf {|["Arguments.sum",%d,7]|} n,string_of_int (n*(n+1)/2+7)) |> List.split in
  batch path arguments
    ([{|["Arguments.run",2]|};{|["Arguments.bump",[3,8]]|};{|["Arguments.prepend",4,[9]]|}] @ inputs)
    (["[247,247,229,224,257,233,2,3]";"[4,9]";"[4,9]"] @ outputs);
  let defaults = compile path ["--native";"--no-axioms";"../examples/Defaults.lean";
                               "Defaults.bounds";"Defaults.vacant"] in
  batch path defaults [{|["Defaults.bounds",12]|};{|["Defaults.vacant",19]|}]
    ["[14,12,19,14,19]";"false"];
  visibility path;
  conditionals path;
  reference_balance path;
  instance_order path;
  arithmetic path false;
  let dir = "../examples/Modules" in
  let main = Filename.concat dir "Main.lean" in
  let requests = String.concat "\n"
    [{|{"op":"check"}|};{|{"op":"check"}|};"broken";{|{"op":"eval","name":"combined","args":[5]}|};
     {|{"op":"reset"}|};{|{"op":"check"}|};""] in
  let responses = run path ~input:requests Sys.argv.(1) ["serve";"-j";"4";"--no-axioms";main]
      |> String.split_on_char '\n' |> List.filter (fun s -> s <> "") |> List.map Yojson.Basic.from_string in
  let member = Yojson.Basic.Util.member in
  (match responses with
   | [first;second;bad;eval;reset;fresh] when
       member "checked" first = member "declarations" first &&
       member "checked" second = `Int 0 && member "parsed" second = `Int 0 &&
       member "ok" bad = `Bool false && member "value" eval = `String "50" &&
       member "ok" reset = `Bool true && member "checked" fresh = member "checked" first -> ()
   | _ -> failwith "unexpected resident responses");
  let program = compile path ["--native";"--no-axioms";"-R";dir;main;"combined"] in
  check_equal "module program" (run path program ["10"]) "175\n";
  write (path "Leaf.lean") "def value := 21";
  write (path "Main.lean") "import Leaf\ndef answer := value + value";
  ignore (run path ~status:2 Sys.argv.(1) ["compile";"--native";"--emit-ml";
    "-o";path "Leaf.lean";path "Main.lean";"answer"]);
  check_equal "protected import" (read (path "Leaf.lean")) "def value := 21";
  let target = path "Policy.ml" in
  write target "previous build";
  List.iter (fun entries ->
    ignore (run path ~status:2 Sys.argv.(1) (["compile";"--native";"--emit-module";
      "-o";target;"data/Bindings.lean"] @ entries));
    check_equal "preserved module" (read target) "previous build")
    [["Policy.fee";"Other.fee"];["Policy.dependent"]];
  let file = "../examples/Equations.lean" in
  let env = Native.file ~jobs:4 ~fuel:500000 file in
  let roots = scalar @ ["reverseInto";"sumList";"zipSum";"takeSecond";"incrementAll";
    "treeWeight";"vectorPair";"shapeHeight";"addTwice"] in
  let source jobs = Codegen.generate ~jobs ~fuel:500000 env roots in
  check_equal "deterministic codegen" (source 1) (source 4);
  let program = compile path (["--native";"--no-axioms";file] @ roots) in
  compare_kernel path env program;
  batch path program
    [{|["reverseInto",[3,4,5],[6]]|};{|["sumList",[3,4,5]]|};
     {|["zipSum",[1,2,3],[4,5]]|};{|["takeSecond",[3,4,5]]|};
     {|["incrementAll",[0,1,2]]|};{|["treeWeight"]|};{|["vectorPair",7,8]|};
     {|["shapeHeight"]|};{|["addTwice",5,3]|};{|["sumDown",1000000,0]|};
     {|["fib",100]|};{|["isSmall",18446744073709551616]|}]
    ["[5,4,3,6]";"12";"[5,7]";"4";"[1,2,3]";"42";"15";"2";"13";
     "500000500000";"354224848179261915075";"false"];
  batch path program (List.init 4150 (fun i -> Printf.sprintf {|["sumDown",0,%d]|} i))
    (List.init 4150 string_of_int);
  ignore (run path ~status:2 program ["fib";"true"]);
  ignore (run path ~status:2 program ["nonexistent"]);
  ignore (run path ~status:2 ~input:"[\"fib\",1]\n[\"fib\",-1]\n" program ["--batch"]);
  let bad = path "bad.lean" in
  let reject text name =
    write bad text;
    write (path "destination") "preserve";
    ignore (run path ~status:2 Sys.argv.(1)
      ["compile";"--native";"-o";path "destination";bad;name]);
    check_equal "failed compile replaced destination" (read (path "destination")) "preserve"
  in
  reject "theorem proof : 1 = 1 := rfl" "proof";
  reject "axiom give : Nat\ndef bad := give" "bad";
  let recursors = compile path ["--native";"../examples/Inductive.lean";
    "mutualCount";"nestedCount"] in
  batch path recursors [{|["mutualCount"]|};{|["nestedCount"]|}] ["2";"3"];
  let classes = compile path ["--native";"--no-axioms";"../examples/Classes.lean";
    "timesThree";"weighted";"sumSquaresInput";"foldSquares";"invertOrder";"explicitNumber";
    "escaped";"beforeOverride";"afterOverride"] in
  batch path classes
    [{|["timesThree",[4,5,6]]|};{|["weighted",7,6]|};{|["sumSquaresInput",[3,4]]|};
     {|["foldSquares",[5,12]]|};{|["invertOrder",[1,2,4]]|};{|["explicitNumber"]|};
     {|["escaped"]|};{|["beforeOverride",2,3]|};{|["afterOverride",2,3]|}]
    ["[12,15,18]";"43";"25";"169";"[6,8,9]";"42";{|"a\néλ\" -- /- defb"|};"5";"6"];
  let file = "data/functions.ndjson" in
  let imported = Export.file ~jobs:4 file in
  compare_kernel path imported (compile path (file::scalar));
  (* Enough independent roots for separate object files. The even
     roots use a shared helper that also depends on an earlier constant. *)
  let file = path "split.lean" in
  let names = List.init 32 (fun i -> "entry" ^ string_of_int i) in
  let defs = List.mapi (fun i name ->
    let f = if i mod 2 = 0 then "shared" else "base" in
    Printf.sprintf "def %s (x : Nat) : Nat := %s x + %d\n" name f i) names in
  write file ("def base (x : Nat) := x + 1\ndef shared (x : Nat) := base x + 2\n"
              ^ String.concat "" defs);
  let multi = compile path ("--native"::file::names) in
  batch path multi
    (List.map (fun name -> Printf.sprintf "[%S,10]" name) names)
    (List.mapi (fun i _ -> string_of_int (i + if i mod 2 = 0 then 13 else 11)) names);
  print_endline "Compiled native and reference programs agree with 640 kernel evaluations"

let check_library path options =
  let program = compile path (options @ ["--oracle";"../examples/Library.lean";"lengthInput";
    "revInput";"mapInput";"sumInput";"sortInput";"powInput";"divInput";"gcdInput";
    "stringInput";"copyInput";"appendInput";"helloInput";"phrase";"productInput"]) in
  batch path program
    [{|["lengthInput",[5,4,3,2]]|};{|["revInput",[5,4,3,2]]|};
     {|["mapInput",[5,4,3,2]]|};{|["sumInput",[5,4,3,2]]|};
     {|["sortInput",[5,4,3,2,5,0]]|};{|["powInput",2,100]|};
     {|["divInput",50,0]|};{|["divInput",50,3]|};{|["gcdInput",120,18]|};
     {|["stringInput","Lé🙂"]|};{|["copyInput","Lé🙂"]|};{|["appendInput","foo","bar"]|};
     {|["helloInput","β"]|};{|["phrase"]|};{|["productInput",[9,true]]|}]
    ["4";"[2,3,4,5]";"[26,17,10,5]";"14";"[0,2,3,4,5,5]";"1267650600228229401496703205376";
     "0";"16";"6";"3";{|"Lé🙂"|};{|"foobar"|};{|"Hello, β"|};{|"leanox: λ → 🙂"|};"[true,9]"];
  let json xs = Yojson.Safe.to_string (`List (List.map (fun i -> `Int i) xs)) in
  let lists = List.init 48 (fun n -> List.init n (fun i -> (n*13+i*i*3) mod 17)) in
  batch path program (List.map (fun xs -> "[\"sortInput\"," ^ json xs ^ "]") lists)
    (List.map (fun xs -> json (List.sort Int.compare xs)) lists);
  print_endline "Compiled Lean library cases passed"

let compare_sections path =
  let source = "../examples/Sections.lean" in
  let names = List.map (fun n -> "Sections." ^ n)
    ["Box";"wrap";"mapped";"unwrap";"twice";"noAdd";"given";"identity";"demo"] in
  let export = path "sections.ndjson" in
  ignore (run path "lean" (["--run";"../bridge/Frontend.lean";source;export] @ names));
  let standard = Export.file ~jobs:4 export in
  let native = Native.file ~jobs:4 ~fuel:500000 source in
  List.iter (fun name ->
    let a = Env.Names.find name standard.names and b = Env.Names.find name native.names in
    if a.params <> b.params || a.binders <> b.binders || not (Term.same a.ty b.ty) then
      failwith (Printf.sprintf "%s: section type differs from Lean (%s vs %s)" name
        (Term.show ~depth:20 a.ty) (Term.show ~depth:20 b.ty))) names;
  print_endline "Section types, binder kinds and universes agree with standard Lean"

let scheduler path =
  let prelude = path "scheduler.ndjson" in
  write prelude (run path "sh" ["../tools/scheduler.sh"]);
  let file = "../proofs/Scheduler.lean" in
  let args = ["--prelude";prelude;file] in
  let export jobs = run path Sys.argv.(1) (["export";"-j";jobs] @ args) in
  check_equal "parallel scheduler proof export" (export "1") (export "8");
  let program = compile path (["--native";"--oracle"] @ args @ ["Leanox.chunks";"Leanox.bounds"]) in
  let rows = ref [] in
  let sample n grain =
    let count = Parallel.chunks ~grain n in
    rows := (Printf.sprintf {|["Leanox.chunks",%d,%d]|} n grain,string_of_int count)::!rows;
    let bounds k =
      let #(lo,hi) = Parallel.range ~grain n k in
      if lo < 0 || lo >= hi || hi > n then failwith "invalid chunk";
      rows := (Printf.sprintf {|["Leanox.bounds",%d,%d,%d]|} n grain k,
               Printf.sprintf "[%d,%d]" lo hi)::!rows in
    if count > 256 then List.iter bounds [0;count/2;count-1]
    else for k=0 to count-1 do bounds k done in
  for n=0 to 64 do for grain=1 to 24 do sample n grain done done;
  List.iter (fun n -> List.iter (sample n) [1;2;17;255;max_int])
    [4096;4097;Sys.max_array_length];
  let input,expected = List.split !rows in
  batch path program input expected;
  Printf.printf "%d scheduler counts and ranges agree with the Lean proofs' model\n%!" (List.length !rows)

(* Compare structural results as well as their denotations. Use a finite
   table of raw syntax trees so both backends see the same unnormalized
   arguments, including repeated and zero-valued subterms. *)
let universes path =
  let open Level in
  let atoms = [Zero;Succ Zero;Param "0";Param "1"] in
  let pairs xs f = List.concat_map (fun x -> List.concat_map (f x) xs) xs in
  let levels = atoms @ List.map (fun x -> Succ x) atoms @
    pairs atoms (fun x y -> [Max (x,y);Imax (x,y)]) in
  let rec lean = function
    | Zero -> ".zero"
    | Param p -> "(.param " ^ p ^ ")"
    | Succ x -> "(.succ " ^ lean x ^ ")"
    | Max (x,y) -> "(.max " ^ lean x ^ " " ^ lean y ^ ")"
    | Imax (x,y) -> "(.imax " ^ lean x ^ " " ^ lean y ^ ")" in
  (* The arguments and every result they give. *)
  let samples = Array.of_list (List.sort_uniq compare (levels @ pairs levels (fun x y -> [imax x y]))) in
  let index v = Option.get (Array.find_index ((=) v) samples) in
  (* In tables of 40: a longer chain passes Lean's recursion limit. *)
  let define name arms last =
    Printf.sprintf "def %s (n : Nat) : Level :=\n%s  %s\n" name (String.concat "" arms) last in
  let tables = (Array.length samples + 39) / 40 in
  let table t = define (Printf.sprintf "sample%d" t)
    (List.init (min 40 (Array.length samples - 40*t)) (fun k ->
      Printf.sprintf "  if n = %d then %s else\n" (40*t+k) (lean samples.(40*t+k)))) ".zero" in
  let sample = String.concat "" (List.init tables table) ^
    define "sample" (List.init tables (fun t ->
      Printf.sprintf "  if n < %d then sample%d n else\n" (40*(t+1)) t)) ".zero" in
  let source = path "UniverseModel.lean" and prelude = path "kernel.ndjson" in
  write prelude (run path "sh" ["../tools/kernel.sh"]);
  let file = "../proofs/Kernel.lean" in
  let export jobs = run path Sys.argv.(1) ["export";"-j";jobs;"--prelude";prelude;file] in
  check_equal "parallel universe proof export" (export "1") (export "8");
  ignore (run path Sys.argv.(1) ["native";"--prelude";prelude;"--oracle";file]);
  write source (read file ^ {|
namespace Leanox
|} ^ sample ^ {|
def matchesResult (i j result : Nat) : Bool :=
  decide (smartIMax (sample i) (sample j) = sample result)

def evaluate (i j a b : Nat) : Nat :=
  (smartIMax (sample i) (sample j)).eval (fun n => if n = 0 then a else b)
end Leanox
|});
  let program = compile path ["--native";"--oracle";"--prelude";prelude;source;
    "Leanox.matchesResult";"Leanox.evaluate"] in
  let indexed = List.map (fun v -> index v,v) levels in
  let rows = pairs indexed (fun (i,x) (j,y) ->
    let eval (a,b) =
      let rec value = function
        | Zero -> 0 | Param p -> if p="0" then a else b
        | Succ x -> 1 + value x
        | Max (x,y) -> max (value x) (value y)
        | Imax (x,y) -> if value y=0 then 0 else max (value x) (value y) in
      Printf.sprintf {|["Leanox.evaluate",%d,%d,%d,%d]|} i j a b,
        string_of_int (value (Imax (x,y))) in
    (Printf.sprintf {|["Leanox.matchesResult",%d,%d,%d]|} i j (index (imax x y)),"true")
      :: List.map eval [0,0;0,7;3,0;5,2]) in
  let input,expected = List.split rows in
  batch path program input expected;
  Printf.printf "%d universe simplification and evaluation checks passed\n%!" (List.length rows)

let library path =
  universes path;
  scheduler path;
  if run path "sh" ["../tools/prelude.sh"] <> read "../lib/prelude.ndjson" then
    failwith "the bundled prelude differs from the pinned Lean toolchain";
  compare_sections path;
  arithmetic path true;
  if run path "lean" ["--run";"../bridge/Binders.lean";"Init";"../lib/prelude.ndjson"] <>
     read "../lib/prelude.binders" then failwith "stale prelude binder metadata";
  if run path "lean" ["../bridge/Instances.lean"] <> read "../lib/instances.txt" then
    failwith "the embedded Init metadata differs from the pinned Lean toolchain";
  check_library path [];
  let prelude = path "library.ndjson" in
  write prelude (run path "sh" ["../tools/prelude.sh";"String.length";"String.append";
    "instAppendString";"List.mergeSort"]);
  check_library path ["--native";"--prelude";prelude]

let () = with_dir (if Sys.argv.(2) = "library" then library else native)
