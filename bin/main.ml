open Leanox

exception Rejected

(* Exit status 1 says that the input was read and refused, 2 that it was
   not judged. An export that is not well formed is refused. *)
let well_formed read =
  try read () with Failure s | Invalid_argument s | Yojson.Json_error s ->
    Printf.eprintf "leanox: %s\n" s; raise Rejected

let usage =
  "leanox check [options] (FILE.(ndjson|olean) | MODULE) [DECL ...]\n\
   leanox cache [options] (FILE.olean | MODULE)\n\
   leanox verify [options] FILE.lean [DECL ...]\n\
   leanox build [options] [--ir DECL ...] -o DIR FILE.lean\n\
   leanox native [options] FILE.lean\n\
   leanox serve [options] FILE.lean\n\
   leanox export [options] FILE.(lean|olean) [DECL ...] > FILE.ndjson\n\
   leanox compile [options] -o OUTPUT FILE.(lean|olean|ndjson) DECL [DECL ...]\n\
   leanox eval [options] FILE.(lean|olean|ndjson) DECL [NAT ...]"

let copy ic oc =
  let buf = Bytes.create 65536 in
  let rec loop () = match input ic buf 0 (Bytes.length buf) with
    | 0 -> ()
    | n -> output oc buf 0 n; loop () in
  loop ()

let main () =
  let jobs = ref Parallel.capacity and fuel = ref 500000 and files = ref [] in
  let includes = ref [] and prelude_roots = ref [] in
  let ir = ref [] in
  let report = ref false and report_files = ref [] in
  let no_axioms = ref false in
  let bounds = ref [] and background = ref false and trust = ref false in
  let proofs = ref [] and allowed = ref [] in
  let output = ref None and format = ref `Executable in
  let emit kind () =
    if !format <> `Executable && !format <> kind then
      failwith "choose either --emit-ml or --emit-module";
    format := kind in
  let oracle = ref false and native = ref false and prelude = ref None and root = ref None in
  let positional s = files := s :: !files in
  let args = [
    "-",Arg.Unit (fun () -> positional "-")," read an NDJSON export from standard input";
    "--version",Arg.Unit (fun () -> Printf.printf "leanox %s (Lean %s)\n" Config.version Leanox.lean_version; exit 0)," print version and targeted Lean release";
    "--ir",Arg.String (fun name -> ir := name :: !ir),"DECL include Lean interpreter code for a local entry in build (repeatable)";
    "--module-report",Arg.Set report,"write verified evidence then the checked NDJSON export";
    "--no-axioms",Arg.Set no_axioms,"reject any axiom in the checked environment";
    "--oracle",Arg.Set oracle,"also run the standard Lean checker";
    "--native",Arg.Set native,"use the native source parser for eval or compile";
    "-o",Arg.String (fun s -> output := Some s),"PATH executable path or module output directory";
    "--emit-ml",Arg.Unit (emit `Source),"write OxCaml source instead of an executable";
    "--allow-axiom",Arg.String (fun name -> allowed := name :: !allowed),
      "NAME explicitly trust a named axiom for --verified-module (repeatable)";
    "--int-bound",Arg.String (fun name -> emit `Module (); bounds := name :: !bounds),
      "THEOREM prove a Nat result fits a machine input and expose int (repeatable)";
    "--verified-module",Arg.String (fun name -> emit `Module (); proofs := name :: !proofs),
      "THEOREM require a checked theorem and emit a native .ml/.mli pair (repeatable)";
    "--emit-module",Arg.Unit (emit `Module),"write a typed OxCaml module for use in another program";
    "-I",Arg.String (fun path -> includes := path :: !includes),"DIR search path for imported .olean modules (repeatable)";
    "-R",Arg.String (fun path -> root := Some path),"DIR native module root (default entry file directory)";
    "--prelude-root",Arg.String (fun s -> prelude_roots := s :: !prelude_roots),"DECL include this .olean prelude dependency closure (repeatable)";
    "--prelude",Arg.String (fun path -> prelude := Some path),"FILE replace native prelude with NDJSON or .olean";
    "-j",Arg.Set_int jobs,"N maximum domains, including the caller";
    "--trust-dependencies",Arg.Set trust,"check only the library FILE.olean is in; the others are listed as trusted, not checked";
    "--background",Arg.Set background,"write the cache at low priority, unless another process is writing";
    "--fuel",Arg.Set_int fuel,"N kernel steps per declaration";
  ] in
  Arg.parse args positional usage;
  let contract =
    if !proofs=[] && !bounds=[] then None
    else Some Module_contract.{proofs= !proofs; bounds= !bounds; allowed= !allowed} in
  let verified = Option.is_some contract in
  if !allowed <> [] && (not verified || !no_axioms) then
    failwith "--allow-axiom requires --verified-module and conflicts with --no-axioms";
  if !report && not verified then failwith "--module-report requires a verified module";
  if verified then native := true;
  if !jobs < 1 || !fuel < 1 then failwith "jobs and fuel must be positive";
  let includes = List.rev !includes and prelude_roots = List.rev !prelude_roots in
  let jobs = min !jobs Parallel.capacity and fuel = !fuel in
  let start = Unix.gettimeofday () in
  let run file label env =
    let loaded = Unix.gettimeofday () in
    let results = Kernel.run ~jobs ~fuel env in
    let finish = Unix.gettimeofday () in
    let errors = ref 0 and assumptions = ref 0 and imports = ref 0 in
    Iarray.iter (fun (d:Env.decl) -> match d.kind with
      | Axiom ->
          incr assumptions;
          if !no_axioms then Printf.eprintf "disallowed axiom %s\n" d.name
      | Inductive _ | Quotient -> incr imports
      | _ -> ()) env.decls;
    Iarray.iter (function None -> () | Some (d,msg) ->
      incr errors;
      Printf.eprintf "%s (%s %d): %s: %s\n" file label d.Env.line d.name msg) results;
    Printf.eprintf "%d declarations, %d errors, %d axioms, %d inductives/quotients\n"
      (Iarray.length results) !errors !assumptions !imports;
    Printf.eprintf "load %.4fs  kernel %.4fs  total %.4fs  max domains %d\n%!"
      (loaded -. start) (finish -. loaded) (finish -. start) jobs;
    if !errors > 0 || (!no_axioms && !assumptions > 0) then raise Rejected
  in
  let check_export_options () =
    if includes <> [] || prelude_roots <> [] || !prelude <> None || !root <> None || !native then failwith "native options require native source input"
  in
  let exported file action path =
    check_export_options ();
    let check path =
      let env = well_formed (fun () ->
        if path = "-" then Export.read ~jobs stdin else Export.file ~jobs path) in
      if !oracle then Frontend.replay path;
      run file "export line" env; action env in
    (* leanchecker reopens its input. Give both readers the same bytes. *)
    if path = "-" && !oracle then
      Frontend.temp ".ndjson" (fun snapshot ->
        Out_channel.with_open_bin snapshot (copy stdin);
        check snapshot)
    else check path
  in
  let emit ~export env =
    if !oracle then
      Frontend.temp ".ndjson" (fun path ->
        Out_channel.with_open_bin path (fun oc -> Emit.write ~jobs oc env);
        Frontend.replay path;
        if export then In_channel.with_open_bin path (fun ic -> copy ic stdout))
    else if export then Emit.write ~jobs stdout env
  in
  let compiled_module ?(export=false) file roots action =
    if prelude_roots <> [] || !native || !root <> None || !prelude <> None then
      failwith "native source flags do not apply to .olean input";
    let metadata = Option.map (fun _ -> Olean_extensions.for_compilation ~jobs) !output in
    let env,inputs = Olean.load ~jobs ~includes ~roots ?metadata file in
    Option.iter (fun out ->
      if Sys.file_exists out && List.mem (Unix.realpath out) inputs then
        failwith "refusing to overwrite an input module") !output;
    run file "environment position" env;
    emit ~export env;
    action env
  in
  let binary file = Filename.check_suffix file ".olean" in
  let standalone ?(export=false) ?(display=false) file action =
    let project = Project.load ~jobs ?root:!root ~includes file in
    Option.iter (fun path ->
      if Sys.file_exists path then begin
        let out = Unix.realpath path in
        if Iarray.exists (fun (src:Project.source) -> src.path = out) project.sources then
          failwith "refusing to overwrite a source module"
      end) !output;
    let inputs = ref [] in
    let protect path =
      if !oracle || !report then inputs := Unix.realpath path :: !inputs;
      Option.iter (fun output ->
        if Sys.file_exists output && Unix.realpath output = Unix.realpath path then
          failwith "refusing to overwrite an input module") !output in
    let messages = Dynarray.create () in
    let env = Native.elaborate ~on_eval:(Dynarray.add_last messages) ~jobs ~fuel ?prelude:!prelude ~includes ~roots:prelude_roots ~protect project in
    if !oracle then Frontend.compare_source ~jobs ~inputs:!inputs project;
    run file "environment position" env;
    if !report then
      report_files := Iarray.fold_left (fun paths (s:Project.source) -> s.path :: paths)
        !inputs project.sources;
    if display then Dynarray.iter print_endline messages;
    emit ~export env;
    action env
  in
  let load file roots action =
    if binary file then compiled_module file roots action
    else if !native then standalone file action
    else if Filename.check_suffix file ".lean" then
      Frontend.with_source ~jobs file roots (exported file action)
    else exported file action file
  in
  let check_store ?trust file label (store : Store.t) check =
    let loaded = Unix.gettimeofday () in
    if Sys.getenv_opt "LEANOX_STATS" <> None then begin
      let g = Gc.quick_stat () in
      Printf.eprintf "  after load: minor collections %d, major %d, minor words %.0fM, promoted %.0fM\n"
        g.minor_collections g.major_collections (g.minor_words /. 1e6) (g.promoted_words /. 1e6)
    end;
    let counts = Kernel.counts () in
    let results = check counts in
    let finish = Unix.gettimeofday () in
    let errors = ref 0 and assumptions = ref 0 and imports = ref 0 in
    Array.iteri (fun i c ->
      let d = store.decls.(c) in
      (match d.kind with
       (* An unsafe axiom is out of reach of every safe declaration. *)
       | Store.Axiom when d.safety <> Store.unsafe ->
           incr assumptions;
           if !no_axioms then Printf.eprintf "disallowed axiom %s\n" d.name
       | Induct _ | Quot _ -> incr imports
       | _ -> ());
      match Iarray.get results i with
      | None -> ()
      | Some msg ->
          incr errors;
          Printf.eprintf "%s (%s %d): %s: %s\n" file label d.line d.name msg) store.order;
    let total = Array.length store.order in
    let checked = match trust with
      | None -> string_of_int total
      | Some t -> Trust.report t; Printf.sprintf "%d of %d" (total - Trust.declarations t) total in
    Printf.eprintf "%s declarations%s, %d errors, %d axioms, %d inductives/quotients\n"
      checked (if Option.is_none trust then "" else " checked") !errors !assumptions !imports;
    Printf.eprintf "load %.4fs  kernel %.4fs  total %.4fs  max domains %d\n%!"
      (loaded -. start) (finish -. loaded) (finish -. start) jobs;
    if Sys.getenv_opt "LEANOX_STATS" <> None then begin
      let g = Gc.quick_stat () in
      Printf.eprintf "  minor collections %d, major %d, minor words %.0fM, promoted %.0fM\n"
        g.minor_collections g.major_collections (g.minor_words /. 1e6) (g.promoted_words /. 1e6);
      Printf.eprintf "  store terms %d, arena term ids claimed %d\n"
        store.terms (Atomic.get store.chunks.next - store.terms);
      (* Where the footprint goes: the OCaml heap at its peak, and the
         term arrays up to the highest id handed out (5 words of nodes
         and one of latest, 4 bytes each). *)
      let ids = Atomic.get store.chunks.next in
      Printf.eprintf "  peak heap %.0f MB, terms up to id %d: %.0f MB\n"
        (float (g.top_heap_words * (Sys.word_size / 8)) /. 1e6)
        ids (float (ids * (Store.width + 1) * 4) /. 1e6);
      Kernel.report_counts counts
    end;
    if !errors > 0 || (!no_axioms && !assumptions > 0) then raise Rejected
  in
  (* check, export and cache also take a module by name, as leanchecker does:
     an argument that is no file and has no path is looked up in -I,
     LEAN_PATH and LEAN_SYSROOT. *)
  let named file =
    if file = "-" || (Sys.file_exists file && not (Sys.is_directory file)) || String.contains file '/'
       || List.exists (Filename.check_suffix file) [".olean"; ".ndjson"; ".lean"] then file
    else match Olean.module_file includes file with
      | Some path -> path
      | None -> failwith (Printf.sprintf "no file or module %s (set -I DIR, LEAN_PATH or LEAN_SYSROOT)" file) in
  let inputs = match List.rev !files with
    | ("check" | "export" | "cache" as command) :: file :: rest -> command :: named file :: rest
    | inputs -> inputs in
  (match inputs with
   | ["check";file] when binary file && not !oracle && Kernel.evaluating -> ()
   | _ -> if !trust then failwith "--trust-dependencies is for a whole check of an .olean file");
  match inputs with
  | ["build";file] ->
      let output = match !output with
        | Some path when path <> "" -> path | _ -> failwith "build requires -o DIR" in
      if !prelude <> None || prelude_roots <> [] || !format <> `Executable then
        failwith "build uses source imports and the standard prelude";
      let project = Project.load ~jobs ?root:!root ~includes file in
      let inputs = ref [] in
      let units = Array.make (Iarray.length project.sources) None in
      let interfaces = Array.make (Iarray.length project.sources) None in
      let capture i env exported cmds ds aliases public_aliases =
        let src = Iarray.get project.sources i in
        if src.modular then interfaces.(i) <- Some (Olean_write.capture ~env:(Option.get exported) ~public:true ~aliases:public_aliases src cmds ds);
        units.(i) <- Some (Olean_write.capture ~env ~aliases src cmds ds) in
      let abi = ref None in
      let on_binary = if !ir=[] then None else
        Some (fun graph -> abi := Some (Lean_abi.collect ~jobs graph)) in
      let env = Native.elaborate ~jobs ~fuel ~includes ~capture ?on_binary
        ~protect:(fun p -> inputs := Unix.realpath p :: !inputs) project in
      run file "environment position" env;
      if !oracle then Frontend.compare_source ~jobs ~inputs:!inputs project;
      let units = Iarray.init (Array.length units) (fun i -> Option.get units.(i)) in
      Modules.publish ~interfaces:(Iarray.of_array interfaces) ~jobs ~fuel ~env ~abi:!abi ~roots:(List.rev !ir) ~oracle:!oracle ~inputs:!inputs ~output project units
  | _ when !ir <> [] -> failwith "--ir requires build"
  | "compile"::file::(_::_ as names) ->
      let output = match !output with
        | Some path -> path | None -> failwith "compile requires -o OUTPUT" in
      if verified then begin
        if not (Filename.check_suffix output ".ml" && Filename.check_suffix file ".lean") then
          failwith "--verified-module requires a .lean source and -o NAME.ml";
        List.iter (fun path ->
          if Sys.file_exists path && (Sys.is_directory path ||
              Option.fold ~none:false ~some:(fun p -> Unix.realpath path = Unix.realpath p) !prelude)
          then failwith ("invalid module output " ^ path)) [output;output ^ "i"]
      end;
      if Sys.file_exists output &&
         (Unix.realpath output = Unix.realpath file ||
          Option.fold ~none:false ~some:(fun p -> Unix.realpath output = Unix.realpath p) !prelude)
      then failwith "refusing to overwrite an input file";
      load file names (fun env ->
        let start = Unix.gettimeofday () in
        let evidence = ref None in
        let report = if not !report then None else
          Some (fun audit entries ->
            evidence := Some (Module_report.encode env !report_files (Option.get contract) audit entries)) in
        let prepare target = Codegen.prepare ?contract ?report target ~jobs ~fuel env names in
        let unit_ = match !format with
          | `Module -> prepare Library
          | `Source | `Executable -> prepare Program in
        let lowered = Unix.gettimeofday () in
        Compiler.write ~jobs ~source:(!format <> `Executable) ~output unit_;
        Option.iter (fun header ->
          print_endline header;
          Emit.write ~jobs stdout env) !evidence;
        Printf.eprintf "code generation %.4fs  build %.4fs  wrote %s\n%!"
          (lowered -. start) (Unix.gettimeofday () -. lowered) output)
  | _ when !output <> None || !format <> `Executable ->
      failwith "-o requires build or compile and --emit-ml or --emit-module requires compile"
  | ["check";file] when binary file && not !oracle && Sys.getenv_opt "LEANOX_KERNEL" <> Some "subst" ->
      (* Decode straight into the flat store and check from there. *)
      (* -j is the number of domains that check, as in slean, whose
         loader also uses every core. LEANOX_LOAD_JOBS sets the loader's. *)
      let load_jobs = match Option.bind (Sys.getenv_opt "LEANOX_LOAD_JOBS") int_of_string_opt with
        | Some n when n > 0 -> n
        | _ -> max jobs (Domain.recommended_domain_count ()) in
      let store,uncached = Store_cache.load ~jobs:load_jobs ~includes file in
      (* The cache is for the next check: write it after this one's
         verdict, whatever that is, on half the cores. *)
      let write_cache () = if uncached then
        Store_cache.refresh_later
          ("cache" :: "--background" :: "-j" :: string_of_int (max 1 (load_jobs / 2))
           :: List.concat_map (fun d -> ["-I";d]) includes @ [file]) in
      Fun.protect ~finally:write_cache (fun () ->
        let trust = if not !trust then None else
          let root = Unix.realpath file in
          Some (Trust.plan ~dirs:(Olean.search_path root includes) root store) in
        check_store ?trust file "environment position" store (fun counts ->
          Kernel.run_store ~counts ?trusted:(Option.map Trust.trusted trust) ~jobs ~fuel store))
  | ["cache";file] when binary file ->
      if !background then Cache_io.retire ();
      prerr_endline ("cache " ^ Store_cache.refresh ~wait:(not !background) ~jobs ~includes file)
  | ["check";file] when not (binary file) && not !oracle && Kernel.evaluating ->
      check_export_options ();
      let input = well_formed (fun () ->
        if file = "-" then Export_store.read ~jobs stdin else Export_store.file ~jobs file) in
      check_store file "export line" (Export_store.store input) (fun counts -> Kernel.run_graph ~counts ~jobs ~fuel input)
  | "check"::file::roots when binary file -> compiled_module file roots ignore
  | "export"::file::roots when binary file -> compiled_module ~export:true file roots ignore
  | ["check";file] -> exported file ignore file
  | ["export";file] -> standalone ~export:true file ignore
  | ["native";file] -> standalone ~display:true file ignore
  | ["serve";file] -> Serve.run ~jobs ~fuel ~includes ~roots:prelude_roots ~oracle:!oracle ~no_axioms:!no_axioms
      ?root:!root ?prelude:!prelude file
  | "verify"::file::roots -> Frontend.with_source ~jobs file roots (exported file ignore)
  | "eval"::file::name::args ->
      load file [name] (fun env -> print_endline (Kernel.evaluate ~fuel env name args))
  | _ -> Arg.usage args usage; exit 2

let () =
  try main () with
  | Rejected -> exit 1
  | End_of_file -> prerr_endline "empty export"; exit 2
  | Yojson.Json_error s | Failure s | Sys_error s | Invalid_argument s | Reader.Unsupported s ->
      Printf.eprintf "leanox: %s\n" s; exit 2
  | Unix.Unix_error (e,fn,path) ->
      Printf.eprintf "leanox: %s %s: %s\n" fn path (Unix.error_message e); exit 2
