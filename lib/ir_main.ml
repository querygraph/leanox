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
  | Function (Named s) -> "<closure " ^ s.name ^ ">"
  | Function _ -> "<closure>"
  | Reference -> "<ref>" | Suspension -> "<thunk>" | Opaque _ -> "<host object>"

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

type entry =
  | Main of string * string list
  | Compile of string * string * string list
  (* Lines of SOURCE OUTPUT [-Dname=value ...] from a file, or from stdin
     for "-", compiled in turn as they arrive after one link and one
     initialization. After each, "leanox-done STATUS SOURCE" goes to
     stderr, so a driver can schedule dependents. The status is the
     first nonzero one. *)
  | Compile_many of string
type request =
  | Entry of entry
  | Calls of string list iarray

let usage =
  "ir_run -I DIR (FUNCTION [ARG ...] | --calls FILE | --entry NAME [ARGS...] | --compile SOURCE OUTPUT [-Dname=value ...])"

let request entry calls rest = match entry,calls,rest with
  | Some command,None,[] -> Entry command
  | None,Some file,[] ->
      In_channel.with_open_text file In_channel.input_lines
      |> List.filter (fun l -> String.trim l <> "")
      |> List.map (fun l -> List.filter ((<>) "") (String.split_on_char ' ' l))
      |> Iarray.of_list |> fun lines -> Calls lines
  | None,None,(_::_ as call) -> Calls [:call:]
  | _ -> prerr_endline usage; exit 1

let run_entry ~fuel program entry =
  let run () =
    let m = Ir_eval.machine ~fuel program in
    let status = match entry with
      | Compile (source,output,options) -> Ir_compile.compile m source output options
      | Compile_many file ->
          let ic = if file = "-" then stdin else open_in file in
          Atomic.set Ir_os.exit_returns true;
          let rec loop status = match In_channel.input_line ic with
            | None -> status
            | Some l -> match List.filter ((<>) "") (String.split_on_char ' ' l) with
              | src::out::opts ->
                  let opts = List.map (fun s -> String.sub s 2 (String.length s - 2)) opts in
                  let s = Ir_primitive.with_lifetime (fun () ->
                    try Ir_value.to_int (Ir_compile.compile m src out opts)
                    with Ir_os.Exit_requested c -> c) in
            Ir_kernel_env.forget ();
                  Printf.eprintf "leanox-done %d %s\n%!" s src;
                  loop (if status <> 0 then status else s)
              | _ -> loop status in
          Ir_value.of_int (loop 0)
      | Main (name,args) ->
          let d = match Ir_eval.compiled_decl program name with
            | Some d -> d | None -> failwith ("unknown entry " ^ name) in
          let argv = Ir_value.to_list (List.map Ir_value.of_string args) in
          Ir_env.execute_main (Ir_eval.call m) name d argv in
    Ir_value.to_int status in
  match Sys.with_async_exns (fun () -> Ir_task_call.run run) with
  | status -> exit status
  | exception Failure msg -> prerr_endline msg; exit 1
  | exception Stack_overflow -> prerr_endline "stack overflow"; exit 1

(* With --calls, each line of the file is one call. Calls run on separate
   domains over the shared program and print in input order. A failed
   call prints its error and the others continue. *)
let main ?(prepare=fun ~jobs:_ _ -> ()) () =
  Alloc_profile.start ();
  let dirs = ref [] and jobs = ref Parallel.capacity and fuel = ref 100_000_000 in
  let rest = ref [] and calls = ref None and inits = ref [] in
  let entry = ref None and roots = ref [] in
  let plugins = ref [] and library = ref "" and symbol = ref "" in
  let select command =
    if Option.is_some !entry then raise (Arg.Bad "multiple entry points");
    entry := Some command in
  Arg.parse ["--plugin-ir",Arg.Tuple [Arg.Set_string library; Arg.Set_string symbol;
               Arg.String (fun name -> plugins := (!library,!symbol,name) :: !plugins)],
             "LIB SYMBOL MODULE bind a plugin initializer to a linked IR module";
             "-I",Arg.String (fun d -> dirs := d :: !dirs),"DIR compiled modules";
             "-j",Arg.Set_int jobs,"N domains";
             "--fuel",Arg.Set_int fuel,"N step budget for each call";
             "--root",Arg.String (fun m -> roots := m :: !roots),
             "MODULE link only the imports of these roots, including the roots (repeatable)";
             "--compile",Arg.Rest_all (function
               | src::out::args when List.for_all (String.starts_with ~prefix:"-D") args ->
                   let options = List.map (fun s -> String.sub s 2 (String.length s - 2)) args in
                   select (Compile (src,out,options))
               | _ -> raise (Arg.Bad "expected --compile SOURCE OUTPUT [-Dname=value ...]")),
             "SOURCE OUTPUT [-Dname=value ...] compile using the linked compiler";
             "--compile-many",Arg.String (fun f -> select (Compile_many f)),
             "FILE compile each line's SOURCE OUTPUT [-Dname=value ...] in turn";
             "--entry",Arg.Rest_all (function
               | name::args -> select (Main (name,args))
               | [] -> raise (Arg.Bad "expected --entry NAME [ARGS...]")),
             "NAME [ARGS...] run a List String → IO UInt32 entry and exit with its status";
             "--calls",Arg.String (fun f -> calls := Some f),"FILE one call per line";
             "--init",Arg.String (fun m -> inits := m :: !inits),
             "MODULE initialize MODULE first, as a program linking it does (e.g. Lean for the front end)"]
    (fun a -> rest := a :: !rest) usage;
  let request = request !entry !calls (List.rev !rest) in
  let start = Unix.gettimeofday () in
  let roots = match request with
    | Entry (Compile _ | Compile_many _) -> "Lean" :: List.rev !roots @ List.rev !inits
    | _ -> if !roots = [] then [] else List.rev !roots @ List.rev !inits in
  let program =
    try Ir_eval.link_dirs ~roots ~plugins:!plugins ~jobs:!jobs (List.rev !dirs)
    with Failure msg -> prerr_endline msg; exit 1 in
  (try prepare ~jobs:!jobs program with Failure msg -> prerr_endline msg; exit 1);
  let linked = Unix.gettimeofday () in
  let init_program () =
    (* The modules of the called functions, with their imports, are
       initialized first, on this domain. *)
    let m = Ir_eval.machine ~fuel:max_int program in
    List.iter (fun name ->
      if not (Hashtbl.mem program.Ir_eval.modules name) then failwith ("unknown module " ^ name);
      Ir_eval.initialize m name) (List.rev !inits);
    let start fn = Option.iter (Ir_eval.initialize m) (Ir_eval.compiled_in program fn) in
    match request with
    | Entry (Main (name,_)) -> start name
    | Entry (Compile _ | Compile_many _) -> Ir_eval.initialize m "Lean"
    | Calls lines -> Iarray.iter (function fn::_ -> start fn | [] -> ()) lines in
  (try Ir_task_call.run init_program
   with Failure msg -> print_endline ("error: " ^ msg); exit 1);
  let initialized = Unix.gettimeofday () in
  if Ir_environment.get "LEANOX_INIT_COUNT" <> None then
    Printf.eprintf "initialized %d modules, %d values\n%!" (Hashtbl.length program.Ir_eval.started)
      (Hashtbl.length program.Ir_eval.initialized);
  let lines = match request with
    | Entry entry -> run_entry ~fuel:!fuel program entry
    | Calls lines -> lines in
  let results = Parallel.init ~jobs:!jobs ~grain:1 (Iarray.length lines) (fun i ->
    match Iarray.get lines i with
    | fn::args ->
        (try
           let text,steps = Sys.with_async_exns (fun () ->
             Ir_task_call.run (fun () -> invoke ~fuel:!fuel program fn args)) in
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
  (* An unlimited budget is not charged (Ir_eval.step), so not counted. *)
  let counted = if !fuel = max_int then "uncounted" else string_of_int !steps in
  Printf.eprintf "link %.3fs  init %.3fs  run %.3fs  %s steps  %d calls  %d failed\n" (linked -. start)
    (initialized -. linked) (Unix.gettimeofday () -. initialized) counted (Iarray.length lines) !failed;
  if !failed > 0 then exit 1
