(* Run one function from compiled Lean modules in the OxCaml evaluator.
   Arguments are natural numbers or, with a leading quote, strings.
   Functions in IO receive the world token automatically. *)

let rec show v = match Ir_value.classify v with
  | Number n | Bignum n -> Z.to_string n
  | Floating f -> string_of_float f
  | String s -> Printf.sprintf "%S" s
  | Elements a -> "#[" ^ String.concat ", " (List.map show (Array.to_list (Ir_value.Varray.to_array a))) ^ "]"
  | Byte_array s -> Printf.sprintf "bytes %S" s
  | Constructor -> Printf.sprintf "(ctor_%d%s)" (Ir_value.tag v)
      (String.concat "" (List.map (fun v -> " " ^ show v) (Array.to_list (Ir_value.fields v))))
  | Function (Named name) -> "<closure " ^ name ^ ">"
  | Function _ -> "<closure>"
  | Reference -> "<ref>" | Suspension _ -> "<thunk>" | Opaque _ -> "<host object>"

(* A string, or a structure whose one field is a string, prints bare. *)
let render v =
  let v = Ir_value.view v in
  let text v = let v = Ir_value.view v in if Ir_value.is_string v then Some (Ir_value.to_string v) else None in
  match text v with
  | Some s -> s
  | None when Ir_value.is_ctor v && Ir_value.tag v = 0 && Ir_value.nfields v = 1 ->
      Option.value (text (Ir_value.field v 0)) ~default:(show v)
  | None -> show v

let invoke ~fuel program fn args =
  Ir_task.set_kernel_ticks 0;
  let m = Ir_eval.machine ~fuel program in
  let d = match Ir_eval.compiled_decl program fn with
    | Some d -> d | None -> failwith ("unknown function " ^ fn) in
  let values = List.map (fun a ->
    if String.starts_with ~prefix:"'" a
    then Ir_value.of_string (String.sub a 1 (String.length a - 1))
    else
      let n = Z.of_string a in
      if Z.sign n < 0 then Ir_value.Integer.of_z n else Ir_value.of_z n) args in
  let missing = Iarray.length d.params - List.length values in
  let values = values @ List.init (max 0 missing) (fun _ -> Ir_value.unit) in
  let result = Ir_eval.call m fn values in
  render result,fuel - m.fuel

(* With --calls, each line of the file is one call. Calls run on separate
   domains over the shared program and print in input order. A failed
   call prints its error and the others continue. *)
let main () =
  let dirs = ref [] and jobs = ref Parallel.capacity and fuel = ref 100_000_000 in
  let rest = ref [] and calls = ref None and inits = ref [] in
  let plugins = ref [] and library = ref "" and symbol = ref "" in
  Arg.parse ["--plugin-ir",Arg.Tuple [Arg.Set_string library; Arg.Set_string symbol;
               Arg.String (fun name -> plugins := (!library,!symbol,name) :: !plugins)],
             "LIB SYMBOL MODULE bind a plugin initializer to a linked IR module";
             "-I",Arg.String (fun d -> dirs := d :: !dirs),"DIR compiled modules";
             "-j",Arg.Set_int jobs,"N domains";
             "--fuel",Arg.Set_int fuel,"N step budget for each call";
             "--calls",Arg.String (fun f -> calls := Some f),"FILE one call per line";
             "--init",Arg.String (fun m -> inits := m :: !inits),
             "MODULE initialize MODULE first, as a program linking it does (e.g. Lean for the front end)"]
    (fun a -> rest := a :: !rest) "ir_run -I DIR (FUNCTION [ARG ...] | --calls FILE)";
  let start = Unix.gettimeofday () in
  let program = Ir_eval.link_dirs ~plugins:!plugins ~jobs:!jobs (List.rev !dirs) in
  let linked = Unix.gettimeofday () in
  let init_program lines =
    (* The modules of the called functions, with their imports, are
       initialized first, on this domain. *)
    let m = Ir_eval.machine ~fuel:max_int program in
    List.iter (fun name ->
      if not (Hashtbl.mem program.Ir_eval.modules name) then failwith ("unknown module " ^ name);
      Ir_eval.initialize m name) (List.rev !inits);
    Iarray.iter (function
      | fn::_ -> Option.iter (Ir_eval.initialize m) (Ir_eval.compiled_in program fn)
      | [] -> ()) lines in
  let lines = match !calls,List.rev !rest with
    | Some file,[] ->
        List.filter (fun l -> String.trim l <> "")
          (In_channel.with_open_text file In_channel.input_lines)
        |> List.map (fun l -> List.filter ((<>) "") (String.split_on_char ' ' l))
    | None,(_::_ as call) -> [call]
    | _ -> failwith "expected one function or --calls FILE" in
  let lines = Iarray.of_list lines in
  (try Ir_task_call.run (fun () -> init_program lines)
   with Failure msg -> print_endline ("error: " ^ msg); exit 1);
  let initialized = Unix.gettimeofday () in
  if Sys.getenv_opt "LEANOX_INIT_COUNT" <> None then
    Printf.eprintf "initialized %d modules, %d values\n%!" (Hashtbl.length program.Ir_eval.started)
      (Hashtbl.length program.Ir_eval.initialized);
  let results = Parallel.init ~jobs:!jobs ~grain:1 (Iarray.length lines) (fun i ->
    match Iarray.get lines i with
    | fn::args ->
        (try
           let text,steps = Ir_task_call.run (fun () -> invoke ~fuel:!fuel program fn args) in
           Ok text,steps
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
