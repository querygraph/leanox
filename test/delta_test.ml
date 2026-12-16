(* The two sides of a type comparison pass through the same abbreviation
   one step apart. Equal height hints keep the regular definitions in
   lockstep, so missing that meeting point costs the entire chain. *)
open Leanox
open Env
open Term

let chain length =
  let a = arena ~shared:true in
  let universe = make a (Sort (Succ Zero)) in
  let arrow = make a (Pi (universe,universe)) in
  let decls = Dynarray.create () in
  let add name ty kind =
    let line = Dynarray.length decls + 1 in
    Dynarray.add_last decls {line;name;ty;kind;params=[];binders=[];labels=[];
                             domains=[];body_binders=[];synth_order=[]};
    make a (Const (name,[])) in
  let x = add "X" universe Axiom in
  let y = add "Y" universe Axiom in
  let id = make a (Lam (universe,make a (Bound 0))) in
  let rec aliases i t =
    if i = length then t else
    aliases (i+1) (add ("d" ^ string_of_int i) arrow (Definition (1,t))) in
  let alias = add "alias" arrow (Definition (max_int,aliases 0 id)) in
  let wrap = add "wrap" arrow (Definition (1,alias)) in
  let app f t = make a (App (f,t)) in
  let left = add "left" (app alias x) Axiom in
  let right = add "right" (app wrap x) Axiom in
  ignore (add "forward" (app wrap x) (Definition (1,left)));
  ignore (add "backward" (app alias x) (Definition (1,right)));
  ignore (add "different" (app wrap y) (Definition (1,left)));
  Store.of_env (of_list ~last_id:a.next (Dynarray.to_list decls))

let fuel = 100000

let cost store name =
  let w = Nbe.create store in
  Nbe.check w ~fuel (Hashtbl.find store.ids name);
  fuel - Nbe.get_fuel w

let () =
  let short = chain 4 and long = chain 256 in
  List.iter (fun name ->
    if cost short name <> cost long name then
      failwith ("comparison followed the alias chain: " ^ name))
    ["forward";"backward"];
  (* Same abbreviation with distinct arguments still needs conversion. *)
  List.iter (fun jobs ->
    let errors = Kernel.run_store ~jobs ~fuel long |> Iarray.to_list
      |> List.filter_map Fun.id in
    match errors with
    | [message] when message = "type mismatch for different" -> ()
    | _ -> failwith "expected only the distinct arguments to fail") [1;8]

(* A closed operation should wait for its wrapper to unfold before
   evaluating the common argument. Compare both directions from cold. *)
let () =
  let env = Export.file ~jobs:2 "../lib/primitives.ndjson" in
  let add = Names.find "Nat.add" env.names in
  let a = {(arena ~shared:true) with next=env.last_id} in
  let wrapper = {add with name="wrappedAdd"; line=Iarray.length env.decls + 1;
    kind=Definition (1,make a (Const ("Nat.add",[])))} in
  let store = Store.of_env (of_list ~last_id:a.next (Iarray.to_list env.decls @ [wrapper])) in
  let cost reverse n =
    let w = Nbe.create store in
    Nbe.start w ~fuel store.decls.(Hashtbl.find store.ids wrapper.name);
    w.limit <- wrapper.line + 1;
    let apply name x y =
      let f = Nbe.mk_const w (Hashtbl.find store.ids name) 0 in
      Nbe.mk_app w (Nbe.mk_app w f x) y in
    let one = Nbe.of_z w Z.one in
    let rec sum n x = if n = 0 then x else sum (n-1) (apply add.name x one) in
    let x = sum n one in
    let lhs = apply add.name x one and rhs = apply wrapper.name x one in
    let before = Nbe.get_nvals w in
    let equal = if reverse then Nbe.defeq w rhs lhs else Nbe.defeq w lhs rhs in
    if not equal then failwith "wrapper changed addition";
    let growth = Nbe.get_nvals w - before in
    let two = Nbe.of_z w (Z.of_int 2) in
    let wrapped = apply wrapper.name two one in
    if Nbe.defeq w (apply add.name one one) wrapped then failwith "ignored unequal operands";
    if not (Nbe.defeq w (apply add.name one two) wrapped) then failwith "missed equal sums";
    growth in
  List.iter (fun rev ->
    if cost rev 256 <> cost rev 4 then failwith "forced the shared argument") [false;true]
