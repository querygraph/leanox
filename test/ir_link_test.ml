(* Every machine must see one immutable declaration, even when
   several domains ask for its body before any has decoded it. *)
open Leanox

let () =
  let dir = Sys.argv.(1) in
  let path = Filename.concat dir "Init/Prelude.ir" in
  let program = Ir_eval.link ~dirs:[dir ^ "/"] ~jobs:8 [path] in
  let m = Hashtbl.find program.modules "Init.Prelude" in
  let resolve = Ir.initializer_module program.modules in
  assert (resolve ["Init"; "Prelude"] = Some "Init.Prelude");
  assert (resolve ["Other"; "Init"; "Prelude"] = None);
  let packaged = Hashtbl.copy program.modules in
  Hashtbl.replace packaged m.module_name {m with package=Some "pkg"};
  let resolve = Ir.initializer_module packaged in
  assert (resolve ["pkg"; "Init"; "Prelude"] = Some "Init.Prelude");
  assert (resolve ["Other"; "Init"; "Prelude"] = None);
  assert (resolve ["Init"; "Prelude"] = None);
  assert (Iarray.length m.decls > 0);
  assert (List.assoc "Lean.IR.declMapExt" (Ir.entries path) = Iarray.length m.decls);
  let main = Filename.concat dir "Init/Prelude.olean" in
  let public = Ir.entries main in
  assert (List.assoc "Lean.exportAttr" public = List.length m.exports);
  assert (List.assoc "lean_name_mk_string" m.exports = "Lean.Name.mkStr");
  assert (List.assoc "lean_name_mk_numeral" m.exports = "Lean.Name.mkNum");
  let server = Ir.entries (main ^ ".server") in
  let private_ = Ir.entries (main ^ ".private") in
  assert (public <> server && server <> private_ && public <> private_);
  (* Distinct loads give different entries for equal names. Whichever
     module comes first must supply every lookup, including collisions. *)
  let second = fst (Ir.load ~dirs:[dir] path) in
  let check_first first last =
    let index = Ir_index.build [:first;last:] in
    Iarray.iter (fun e ->
      assert (Option.get (Ir_index.find_opt index (Ir.id e)) == e)) first.decls in
  check_first m second;
  check_first second m;
  assert (not (Ir_index.mem (Ir_index.build [::]) "missing"));
  let copies = Leanox_core.Parallel.init ~jobs:8 ~grain:1 8 (fun _ ->
    Iarray.map (fun e ->
      let id = Ir.id e in
      assert (Ir_eval.compiled_in program id = Some m.module_name);
      Option.get (Ir_eval.compiled_decl program id)) m.decls) in
  Iarray.iteri (fun i entry ->
    let d = Ir.decode entry in
    assert (d.id = Ir.id entry);
    Iarray.iter (fun ds -> assert (Iarray.get ds i == d)) copies) m.decls;
  assert (Ir_eval.compiled_in program "No.such.function" = None)

(* The root is already in progress when an imported action asks for
   it again. The second branch must also skip the shared dependency. *)
let () =
  let modules = Hashtbl.create 4 and started = Hashtbl.create 4 in
  let add module_name imports inits =
    let md : Ir.t = {module_name; package=None; imports; inits; path=""; decls=[: :]; exports=[]} in
    Hashtbl.add modules module_name md in
  add "Base" [] ["counter",Some "seed"; "register",None];
  add "Left" ["Base"] ["left",None];
  add "Right" ["Base"] ["right",None];
  add "Main" ["Left";"Right"] ["main",None];
  let visit = Ir.iter_initializers ~modules ~started in
  let events = ref [] in
  let rec run ~decl ~action ~stores =
    events := (decl,action,stores)::!events;
    if action = "seed" then visit "Main" run in
  visit "Main" run;
  visit "Right" run;
  assert (List.rev !events = [
    "counter","seed",true; "register","register",false;
    "left","left",false; "right","right",false; "main","main",false]);

  (* A failed import must stop both its own actions and the parent
     before the next sibling starts. *)
  Hashtbl.clear started;
  events := [];
  let reject ~decl ~action ~stores =
    events := (decl,action,stores)::!events;
    if action = "seed" then raise Exit in
  (match visit "Main" reject with exception Exit -> () | () -> assert false);
  assert (!events = ["counter","seed",true])
