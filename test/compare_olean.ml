(* Compare two independent paths to the same logical environment.
   Ignore object ids and declaration ordering, which differ by format. *)
open Leanox
open Env

let compare_env a b =
  let failures = ref 0 and binders = ref 0 in
  let error msg name =
    incr failures;
    if !failures < 25 then Printf.eprintf "%s: %s\n%!" msg name in
  Iarray.iter (fun d ->
    match Names.find_opt d.name b.names with
    | None -> error "only in binary module" d.name
    | Some e ->
        if d.params <> e.params then error "universe parameters" d.name;
        if d.binders <> e.binders then incr binders;
        if not (Term.same d.ty e.ty) then error "type" d.name;
        if not (same_kind d.kind e.kind) then error "body or declaration metadata" d.name) a.decls;
  Names.iter (fun name _ -> if not (Names.mem name a.names) then error "only in export" name) b.names;
  Printf.printf "%d binder lists differ from the JSON export\n" !binders;
  Printf.printf "%d module declarations, %d export declarations, %d mismatches\n%!"
    (Iarray.length a.decls) (Iarray.length b.decls) !failures;
  if !failures <> 0 then exit 1

let compare_binders env file =
  let metadata = Export.binder_metadata file in
  Iarray.iter (fun d ->
    let bs,labels = metadata d.name in
    if bs<>d.binders || labels<>d.labels then failwith ("binder mismatch " ^ d.name)) env.decls;
  Printf.printf "All %d binder lists match Lean's environment\n%!" (Iarray.length env.decls)

let () = match Array.to_list Sys.argv with
  | _::path::json::binder_file::roots ->
      let jobs = 8 in
      let a = Olean.file ~jobs ~roots path in
      let b = Export.file ~jobs json in
      compare_env a b;
      if binder_file <> "-" then compare_binders a binder_file
  | _ -> failwith "expected FILE.olean FILE.ndjson BINDERS [DECL ...]"
