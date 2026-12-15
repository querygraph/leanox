(* Which runtime functions does running Lean's own front end need?
   Decode every IR companion below a directory in parallel, then follow
   calls from the roots: the front end's entry and every module's
   initializers and built-in registrations, which fill the registries the
   front end looks its parsers and elaborators up in. An extern without
   an OxCaml definition is followed into the Lean code exported under its
   symbol, if any; otherwise it is open. Prints the reached open externs
   by family and by how many reached functions call them. *)
open Leanox
open Leanox_core

let rec companions dir acc =
  Array.fold_left (fun acc entry ->
    let path = Filename.concat dir entry in
    if Sys.is_directory path then companions path acc
    else if Filename.check_suffix entry ".ir" then path::acc else acc)
    acc (Sys.readdir dir)

let callees (d : Ir.decl) =
  let out = ref [] in
  let expr = function
    | Ir.Fap (f,_) | Pap (f,_) -> out := f :: !out
    | _ -> () in
  let rec body = function
    | Ir.Let (_,_,e,b) -> expr e; body b
    | Join (_,_,v,b) -> body v; body b
    | Set (_,_,_,b) | SetTag (_,_,b) | USet (_,_,_,b) | SSet (_,_,_,_,_,b)
    | Inc (_,_,b) | Dec (_,_,b) | Del (_,b) -> body b
    | Case (_,_,_,alts) -> Iarray.iter (function Ir.Alt (_,b) | Default b -> body b) alts
    | Ret _ | Jump _ | Unreachable -> () in
  Option.iter body d.code; !out

(* Initializers and built-in registrations, by Lean's naming. *)
let is_root name =
  let has s = let n = String.length s and m = String.length name in
    let rec go i = i + n <= m && (String.sub name i n = s || go (i+1)) in go 0 in
  name = "Lean.Elab.runFrontend" || has "initFn" || has "_regBuiltin"
  || has "declare_builtin" || has "addBuiltin" || has "._builtin"

let family name =
  match String.index_opt name '.' with
  | None -> name
  | Some _ ->
      let parts = String.split_on_char '.' name in
      (match parts with
       | a :: b :: _ :: _ -> a ^ "." ^ b
       | a :: _ -> a
       | [] -> name)

let () =
  let dir,jobs = match Array.to_list Sys.argv with
    | [_;dir] -> dir,Parallel.capacity
    | [_;dir;jobs] -> dir,int_of_string jobs
    | _ -> failwith "usage: ir_reach DIR [JOBS]" in
  let paths = Iarray.of_list (List.sort compare (companions dir [])) in
  let modules = Parallel.init ~jobs ~grain:8 (Iarray.length paths) (fun i ->
    fst (Ir.load (Iarray.get paths i))) in
  let decls = Hashtbl.create 500_000 and exported = Hashtbl.create 1024 in
  Iarray.iter (fun (m : Ir.t) ->
    Iarray.iter (fun (d : Ir.decl) ->
      if d.code <> None || not (Hashtbl.mem decls d.id) then Hashtbl.replace decls d.id d) (Ir.decoded m);
    List.iter (fun (c,name) -> Hashtbl.replace exported c name) m.exports) modules;
  let seen = Hashtbl.create 200_000 and open_ = Hashtbl.create 512 in
  let queue = Queue.create () in
  let visit name = if not (Hashtbl.mem seen name) then begin Hashtbl.add seen name (); Queue.add name queue end in
  Hashtbl.iter (fun name _ -> if is_root name then visit name) decls;
  let roots = Hashtbl.length seen in
  while not (Queue.is_empty queue) do
    let name = Queue.pop queue in
    match Hashtbl.find_opt decls name with
    | None -> Hashtbl.replace open_ name (1 + Option.value ~default:0 (Hashtbl.find_opt open_ name))
    | Some d when d.code <> None -> List.iter (fun f ->
        visit f;
        if Hashtbl.mem open_ f then Hashtbl.replace open_ f (1 + Hashtbl.find open_ f)) (callees d)
    | Some d ->
        if Ir_runtime.resolve name = None then begin
          match Option.bind d.symbol (Hashtbl.find_opt exported) with
          | Some target when target <> name -> visit target
          | _ -> Hashtbl.replace open_ name (Option.value ~default:0 (Hashtbl.find_opt open_ name))
        end
  done;
  (* Count, for each open extern, the reached functions that call it. *)
  let callers = Hashtbl.create 512 in
  Hashtbl.iter (fun name () -> match Hashtbl.find_opt decls name with
    | Some d when d.code <> None ->
        List.iter (fun f -> if Hashtbl.mem open_ f then
          Hashtbl.replace callers f (1 + Option.value ~default:0 (Hashtbl.find_opt callers f)))
          (List.sort_uniq compare (callees d))
    | _ -> ()) seen;
  Printf.printf "%d roots, %d functions reached, %d open externs reached\n"
    roots (Hashtbl.length seen) (Hashtbl.length open_);
  let fams = Hashtbl.create 64 in
  Hashtbl.iter (fun name _ -> let f = family name in
    Hashtbl.replace fams f (name :: Option.value ~default:[] (Hashtbl.find_opt fams f))) open_;
  let ranked = Hashtbl.fold (fun f names acc -> (List.length names, f, names) :: acc) fams []
    |> List.sort (fun (a,_,_) (b,_,_) -> compare b a) in
  print_endline "open externs by family:";
  List.iter (fun (n,f,names) ->
    let names = List.sort (fun a b -> compare (Hashtbl.find_opt callers b) (Hashtbl.find_opt callers a)) names in
    Printf.printf "  %4d %s: %s%s\n" n f
      (String.concat ", " (List.filteri (fun i _ -> i < 6) names))
      (if n > 6 then ", ..." else "")) ranked
