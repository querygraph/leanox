(* Run one function from compiled Lean modules in the OxCaml evaluator.
   Arguments are natural numbers or, with a leading quote, strings.
   Functions in IO receive the world token automatically. *)
open Leanox

let rec show = function
  | Ir_value.Int n -> Z.to_string n
  | Float f -> string_of_float f
  | Str s -> Printf.sprintf "%S" s
  | Array a -> "#[" ^ String.concat ", " (List.map show (Array.to_list (Ir_value.Varray.to_array a))) ^ "]"
  | Bytes s -> Printf.sprintf "bytes %S" s
  | Obj o -> Printf.sprintf "(ctor_%d%s)" o.tag
      (String.concat "" (List.map (fun v -> " " ^ show v) (Array.to_list o.fields)))
  | Closure {fn=Named name;_} -> "<closure " ^ name ^ ">"
  | Closure _ -> "<closure>"
  | Cell _ -> "<ref>" | Thunk _ -> "<thunk>" | Foreign _ -> "<host object>"
  | Packed _ as v -> show (Ir_value.view v)

let render v = match Ir_value.view v with
  | Ir_value.Str s -> s
  | Obj {tag=0;fields=[|s|];_} as v -> (match Ir_value.view s with Str s -> s | _ -> show v)
  | v -> show v

let invoke ~fuel program fn args =
  let m = Ir_eval.machine ~fuel program in
  let d = match Hashtbl.find_opt program.Ir_eval.decls fn with
    | Some d -> d | None -> failwith ("unknown function " ^ fn) in
  let values = List.map (fun a ->
    if String.starts_with ~prefix:"'" a
    then Ir_value.Str (String.sub a 1 (String.length a - 1))
    else Ir_value.Int (Z.of_string a)) args in
  let missing = Iarray.length d.params - List.length values in
  let values = values @ List.init (max 0 missing) (fun _ -> Ir_value.unit) in
  let result = Ir_eval.call m fn values in
  render result,fuel - m.fuel

(* With --calls, each line of the file is one call. Calls run on separate
   domains over the shared program and print in input order. A failed
   call prints its error and the others continue. *)
let () =
  let dirs = ref [] and jobs = ref Leanox_core.Parallel.capacity and fuel = ref 100_000_000 in
  let rest = ref [] and calls = ref None and inits = ref [] in
  Arg.parse ["-I",Arg.String (fun d -> dirs := d :: !dirs),"DIR compiled modules";
             "-j",Arg.Set_int jobs,"N domains";
             "--fuel",Arg.Set_int fuel,"N step budget for each call";
             "--calls",Arg.String (fun f -> calls := Some f),"FILE one call per line";
             "--init",Arg.String (fun m -> inits := m :: !inits),
             "MODULE initialize MODULE first, as a program linking it does (e.g. Lean for the front end)"]
    (fun a -> rest := a :: !rest) "ir_run -I DIR (FUNCTION [ARG ...] | --calls FILE)";
  let start = Unix.gettimeofday () in
  let program = Ir_eval.link_dirs ~jobs:!jobs (List.rev !dirs) in
  let linked = Unix.gettimeofday () in
  let init_program lines =
    (* The modules of the called functions, with their imports, are
       initialized first, on this domain. *)
    let m = Ir_eval.machine ~fuel:max_int program in
    List.iter (fun name ->
      if not (Hashtbl.mem program.Ir_eval.modules name) then failwith ("unknown module " ^ name);
      Ir_eval.initialize m name) (List.rev !inits);
    Iarray.iter (function
      | fn::_ -> Option.iter (Ir_eval.initialize m) (Hashtbl.find_opt program.Ir_eval.owner fn)
      | [] -> ()) lines in
  let lines = match !calls,List.rev !rest with
    | Some file,[] ->
        List.filter (fun l -> String.trim l <> "")
          (In_channel.with_open_text file In_channel.input_lines)
        |> List.map (fun l -> List.filter ((<>) "") (String.split_on_char ' ' l))
    | None,(_::_ as call) -> [call]
    | _ -> failwith "expected one function or --calls FILE" in
  let lines = Iarray.of_list lines in
  (try init_program lines with Failure msg -> print_endline ("error: " ^ msg); exit 1);
  let initialized = Unix.gettimeofday () in
  if Sys.getenv_opt "LEANOX_INIT_COUNT" <> None then
    Printf.eprintf "initialized %d modules, %d values\n%!" (Hashtbl.length program.Ir_eval.started)
      (Hashtbl.length program.Ir_eval.initialized);
  let results = Leanox_core.Parallel.init ~jobs:!jobs ~grain:1 (Iarray.length lines) (fun i ->
    match Iarray.get lines i with
    | fn::args ->
        (try let text,steps = invoke ~fuel:!fuel program fn args in Ok text,steps
         with Failure msg -> Error msg,0
            | Stack_overflow -> Error "stack overflow",0)
    | [] -> Error "empty call",0) in
  let failed = ref 0 and steps = ref 0 in
  Iarray.iter (fun (r,n) ->
    steps := !steps + n;
    match r with
    | Ok text -> print_endline text
    | Error msg -> incr failed; print_endline ("error: " ^ msg)) results;
  Printf.eprintf "link %.3fs  init %.3fs  run %.3fs  %d steps  %d calls  %d failed\n" (linked -. start)
    (initialized -. linked) (Unix.gettimeofday () -. initialized) !steps (Iarray.length lines) !failed;
  if !failed > 0 then exit 1
