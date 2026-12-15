(* Decode every IR companion below a directory in parallel and summarize
   what an interpreter must support: constructs by frequency and the
   functions that have no IR body anywhere and need a runtime definition. *)
open Leanox
open Leanox_core

type summary = {
  exports : (string * string) list;
  symbols : (string * string) list; (* extern name, C symbol *)
  defined : (string * bool) list; (* name, has a body *)
  shapes : (string * int) list;
  calls : (string * int) list;
}

let summarize (m:Ir.t) =
  let shapes = Hashtbl.create 32 and calls = Hashtbl.create 64 in
  let bump table key = Hashtbl.replace table key
    (1 + Option.value ~default:0 (Hashtbl.find_opt table key)) in
  let expr = function
    | Ir.Ctor _ -> "ctor" | Reset _ -> "reset" | Reuse _ -> "reuse" | Proj _ -> "proj"
    | UProj _ -> "uproj" | SProj _ -> "sproj"
    | Fap (f,_) -> bump calls f; "fap" | Pap (f,_) -> bump calls f; "pap"
    | Ap _ -> "ap" | Box _ -> "box" | Unbox _ -> "unbox" | Num _ -> "num" | Str _ -> "str"
    | IsShared _ -> "isShared" in
  let rec body b =
    let seen kind next = bump shapes kind; body next in
    match b with
    | Ir.Let (_,_,e,b) -> seen (expr e) b
    | Join (_,_,v,b) -> body v; seen "join" b
    | Set (_,_,_,b) -> seen "set" b | SetTag (_,_,b) -> seen "setTag" b
    | USet (_,_,_,b) -> seen "uset" b | SSet (_,_,_,_,_,b) -> seen "sset" b
    | Inc (_,_,b) -> seen "inc" b | Dec (_,_,b) -> seen "dec" b | Del (_,b) -> seen "del" b
    | Case (_,_,_,alts) ->
        bump shapes "case";
        Iarray.iter (function Ir.Alt (_,b) | Default b -> body b) alts
    | Ret _ -> bump shapes "ret" | Jump _ -> bump shapes "jump"
    | Unreachable -> bump shapes "unreachable" in
  let decls = Ir.decoded m in
  Iarray.iter (fun (d:Ir.decl) -> Option.iter body d.code) decls;
  let list table = List.of_seq (Hashtbl.to_seq table) in
  {exports=m.exports;
   symbols=List.filter_map (fun (d:Ir.decl) ->
     if d.code=None then Option.map (fun c -> d.id,c) d.symbol else None)
     (Iarray.to_list decls);
   defined=Iarray.to_list (Iarray.map (fun (d:Ir.decl) -> d.id,d.code<>None) decls);
   shapes=list shapes;calls=list calls}

let rec companions dir acc =
  Array.fold_left (fun acc entry ->
    let path = Filename.concat dir entry in
    if Sys.is_directory path then companions path acc
    else if Filename.check_suffix entry ".ir" then path::acc else acc)
    acc (Sys.readdir dir)

let () =
  let dir,jobs,top = match Array.to_list Sys.argv with
    | [_;dir] -> dir,Parallel.capacity,40
    | [_;dir;jobs] -> dir,int_of_string jobs,40
    | [_;dir;jobs;top] -> dir,int_of_string jobs,int_of_string top
    | _ -> failwith "usage: ir_census DIR [JOBS [TOP]]" in
  let paths = Iarray.of_list (List.sort compare (companions dir [])) in
  let start = Unix.gettimeofday () in
  let results = Parallel.init ~jobs ~grain:8 (Iarray.length paths) (fun i ->
    match Ir.load (Iarray.get paths i) with
    | m,_ -> Ok (summarize m)
    | exception Failure msg -> Error msg) in
  let seconds = Unix.gettimeofday () -. start in
  let bodies = Hashtbl.create 4096 and externs = Hashtbl.create 512 in
  let shapes = Hashtbl.create 32 and calls = Hashtbl.create 4096 in
  let add table (key,n) = Hashtbl.replace table key
    (n + Option.value ~default:0 (Hashtbl.find_opt table key)) in
  let failures = ref [] in
  let exported = Hashtbl.create 256 and symbols = Hashtbl.create 1024 in
  Iarray.iter (function
    | Error msg -> failures := msg :: !failures
    | Ok s ->
        List.iter (fun (name,body) ->
          Hashtbl.replace (if body then bodies else externs) name ()) s.defined;
        List.iter (fun (c,name) -> Hashtbl.replace exported c name) s.exports;
        List.iter (fun (name,c) -> Hashtbl.replace symbols name c) s.symbols;
        List.iter (add shapes) s.shapes;
        List.iter (add calls) s.calls) results;
  let ranked table keep =
    Hashtbl.fold (fun k n acc -> if keep k then (n,k)::acc else acc) table []
    |> List.sort (fun a b -> compare b a) in
  let runtime = ranked calls (fun f -> not (Hashtbl.mem bodies f)) in
  let undeclared = List.filter (fun (_,f) -> not (Hashtbl.mem externs f)) runtime in
  Printf.printf "%d companions decoded in %.3fs on %d domains, %d failures\n"
    (Iarray.length paths) seconds jobs (List.length !failures);
  List.iter (Printf.printf "  failed: %s\n") (List.rev !failures);
  Printf.printf "%d functions with bodies, %d extern declarations\n"
    (Hashtbl.length bodies) (Hashtbl.length externs);
  Printf.printf "%d called functions without a body, %d of them undeclared\n"
    (List.length runtime) (List.length undeclared);
  let native = ref 0 and lean = ref 0 in
  Hashtbl.iter (fun name () ->
    if Ir_runtime.resolve name <> None then incr native
    else match Option.bind (Hashtbl.find_opt symbols name) (Hashtbl.find_opt exported) with
      | Some target when target <> name -> incr lean
      | _ -> ()) externs;
  Printf.printf "externs with an OxCaml definition or family: %d, implemented by exported Lean code: %d, open: %d\n"
    !native !lean (Hashtbl.length externs - !native - !lean);
  print_endline "constructs:";
  List.iter (fun (n,k) -> Printf.printf "  %9d %s\n" n k) (ranked shapes (fun _ -> true));
  Printf.printf "most called functions without a body (top %d):\n" top;
  List.iteri (fun i (n,f) -> if i<top then
    Printf.printf "  %9d %s%s\n" n f (if Hashtbl.mem externs f then "" else "  (undeclared)")) runtime;
  let open_ = List.filter (fun (_,f) ->
    Ir_runtime.resolve f = None
    && (match Option.bind (Hashtbl.find_opt symbols f) (Hashtbl.find_opt exported) with
        | Some target -> target = f | None -> true)) runtime in
  Printf.printf "most called externs still open (top %d):\n" top;
  List.iteri (fun i (n,f) -> if i<top then Printf.printf "  %9d %s\n" n f) open_;
  if !failures<>[] then exit 1
