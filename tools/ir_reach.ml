(* Static calls and captured functions reachable from a program and
   its initializer actions. Dynamic lookup by name is outside this graph. *)
open Leanox
open Leanox_core

let family name =
  match String.split_on_char '.' name with
  | a :: b :: _ :: _ -> a ^ "." ^ b
  | a :: _ -> a
  | [] -> name

module Names = Set.Make(String)

let report callers =
  let fams = Hashtbl.create 64 in
  Hashtbl.iter (fun name _ -> let f = family name in
    Hashtbl.replace fams f (name :: Option.value ~default:[] (Hashtbl.find_opt fams f))) callers;
  let ranked = Hashtbl.fold (fun f names acc -> (List.length names, f, names) :: acc) fams []
    |> List.sort (fun (a,x,_) (b,y,_) -> if a=b then compare x y else compare b a) in
  print_endline "open externs by family:";
  List.iter (fun (n,f,names) ->
    let count name = Names.cardinal (Hashtbl.find callers name) in
    let names = List.sort (fun a b ->
      let c = compare (count b) (count a) in if c=0 then compare a b else c) names in
    Printf.printf "  %4d %s: %s%s\n" n f
      (String.concat ", " (List.filteri (fun i _ -> i < 6) names))
      (if n > 6 then ", ..." else "")) ranked

(* The evaluator computes nullary definitions on demand. Include them
   separately when estimating the cost of compiling constants eagerly. *)
let constants ~jobs (p:Ir_eval.program) started add =
  let modules = Hashtbl.to_seq_keys started
    |> Seq.map (Hashtbl.find p.modules) |> Iarray.of_seq in
  let collect i =
    let md : Ir.t = Iarray.get modules i in
    Iarray.fold_left (fun names entry ->
      let d = Ir.decode entry in
      if Iarray.length d.params=0 && Option.is_some d.code then d.id::names
      else names) [] md.decls in
  let groups = Parallel.init ~jobs ~grain:1 (Iarray.length modules) collect in
  Iarray.iter (List.iter add) groups

let startup ~jobs ~eager (p:Ir_eval.program) root entries =
  let started = Hashtbl.create 1024 and actions = ref 0 and values = ref 0 in
  let roots = Hashtbl.create 1024 in
  let add name = Hashtbl.replace roots name () in
  let start name =
    if not (Hashtbl.mem p.modules name) then failwith ("unknown module " ^ name);
    Ir.iter_initializers ~modules:p.modules ~started name (fun ~decl:_ ~action ~stores ->
      incr actions;
      if stores then incr values;
      add action) in
  start root;
  List.iter (fun entry ->
    match Ir_eval.compiled_in p entry with
    | None -> failwith ("unknown entry " ^ entry)
    | Some owner -> start owner; add entry) entries;
  (* A runner may use a partial library. Its missing imports cannot
     count as inspected modules in a coverage report. *)
  Hashtbl.iter (fun name () ->
    if not (Hashtbl.mem p.modules name) then failwith ("missing import " ^ name)) started;
  Printf.printf "%d modules, %d initialization actions, %d initialized values\n"
    (Hashtbl.length started) !actions !values;
  if eager then begin
    let before = Hashtbl.length roots in
    constants ~jobs p started add;
    Printf.printf "%d additional constant roots\n" (Hashtbl.length roots - before)
  end;
  roots

let reach p roots =
  let seen = Hashtbl.create 200_000 and callers = Hashtbl.create 16 in
  let rec visit name =
    if not (Hashtbl.mem seen name) then begin
      Hashtbl.add seen name ();
      match Ir_eval.compiled_decl p name with
      | Some ({code=Some _;_} as d) ->
          List.iter (fun f ->
            visit f;
            (* Count a caller once, even for repeated calls in its body. *)
            match Hashtbl.find_opt callers f with
            | Some names -> Hashtbl.replace callers f (Names.add name names)
            | None -> ()) (Ir.callees d)
      | Some d when Ir_runtime.resolve name = None ->
          (match Option.bind d.symbol (Hashtbl.find_opt p.exported) with
           | Some target when target <> name -> visit target
           | _ -> Hashtbl.add callers name Names.empty)
      | Some _ -> ()
      | None -> Hashtbl.add callers name Names.empty
    end in
  Hashtbl.iter (fun name () -> visit name) roots;
  Printf.printf "%d roots, %d functions reached, %d open externs reached\n"
    (Hashtbl.length roots) (Hashtbl.length seen) (Hashtbl.length callers);
  report callers

let () =
  let eager = ref false and args = ref [] in
  let usage = "ir_reach [--constants] DIR [JOBS [MODULE [ENTRY ...]]]" in
  Arg.parse ["--constants",Arg.Set eager,"include lazy constants in the module closure"]
    (fun arg -> args := arg :: !args) usage;
  let dir,jobs,roots = match List.rev !args with
    | [dir] -> dir,Parallel.capacity,[]
    | dir::jobs::roots -> dir,int_of_string jobs,roots
    | _ -> failwith usage in
  let root,entries = match roots with
    | [] -> "Lean",["Lean.Elab.runFrontend"]
    | root::entries -> root,entries in
  let p = Ir_eval.link_dirs ~jobs [dir] in
  reach p (startup ~jobs ~eager:!eager p root entries)
