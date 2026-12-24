(* The visibility issue in slean's 2f720ea98 audit needs neither a
   large proof nor a particular scheduling order to exercise here. *)
open Leanox
open Env
open Term

let fuel = 500000

let decl line name ty kind =
  { line; name; ty; kind; params = []; binders = []; labels = [];
    domains = []; body_binders = []; synth_order = [] }

let () =
  let a = arena ~shared:true in
  let ty = make a (Sort (Succ Zero)) in
  let family indices =
    Inductive { params = 0; indices; ctors = []; all = ["A"; "B"];
                recursive = false; nested = 0; features = Reflexive false } in
  let first = decl 1 "A" ty (family 0) in
  (* A may occur in a later declaration's type, but not in the
     index of another family being introduced at the same time. *)
  let index = make a (Pi (make a (Const ("A", [])), ty)) in
  let second = decl 1 "B" index (family 1) in
  let later = decl 2 "Later" index Axiom in
  let env = of_list ~last_id:a.next [first; second; later] in
  let store = Store.of_env env in
  let worker = Nbe.create store in
  let reject f =
    match f () with
    | exception Failure msg when String.starts_with ~prefix:"recursive or unavailable" msg
                              || String.starts_with ~prefix:"forward or recursive" msg -> ()
    | _ -> failwith "an inductive header saw its own block" in
  reject (fun () -> Kernel.check ~fuel env second);
  let check () = Nbe.check_inductive worker ~fuel ~positivity:true 1 in
  reject check;
  Nbe.reset worker;
  Nbe.check worker ~fuel 2;
  reject check

let () =
  let check file expected =
    let env = Export.file ~jobs:1 ("data/" ^ file ^ ".ndjson") in
    let store = Store.of_env env in
    List.iter (fun jobs ->
      let errors = Kernel.run_store ~jobs ~fuel store |> Iarray.to_list
        |> List.mapi (fun i -> Option.map (fun _ -> store.decls.(store.order.(i)).name))
        |> List.filter_map Fun.id in
      if errors <> expected then failwith ("wrong visibility in " ^ file)) [1; 4] in
  check "ctor-type-names-own-ctor" ["T.b"];
  check "ctor-type-names-a-field" [];
  check "inductive" []

(* The compiler's [all] list alone cannot confer mutual visibility.
   The two bodies form a cycle, so they can be ordered together only
   when both declarations belong to the same non-safe block. *)
let () =
  let open Olean_store.Segment in
  let def id dep =
    { id; owner = 0; internal = false; safety = Partial; params = [|0|];
      ty = 0; kind = Store.Defn {value = 0; rank = 0};
      all = [|0;1|]; deps = [|dep|] } in
  let left = def 0 1 and right = def 1 0 in
  let order partner =
    Olean_store.Order.order ~name_of:string_of_int ~ids:(Hashtbl.create 0)
      [|Some left; Some partner|] (Dynarray.of_list [0;1]) in
  let lines,ids = order right in
  if lines.(0) <> lines.(1) || ids <> [|0;1|] then failwith "missing mutual block";
  List.iter (fun partner ->
    match order partner with
    | exception Failure s when String.starts_with ~prefix:"cyclic definition" s -> ()
    | _ -> failwith "unrelated member gained mutual visibility")
    [{right with safety = Safe}; {right with safety = Unsafe};
     {right with params = [|1|]}; {right with all = [|1|]};
     {right with kind = Store.Opaque 0}; {right with kind = Store.Axiom}]
