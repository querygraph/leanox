(* Only for the repository's fixed NDJSON inputs. Both producer and
   consumer link the same compiled data types. Never read a user-provided
   Marshal stream. Preserve sharing, which is essential for id-based caches. *)
open Leanox_core

let () =
  let env : Env.t = Reader.file ~jobs:Parallel.capacity Sys.argv.(1) in
  let env = if Array.length Sys.argv < 3 then env else
    let metadata = Reader.binder_metadata Sys.argv.(2) in
    Env.of_list ~last_id:env.last_id (List.map (fun (d:Env.decl) ->
      let binders,labels = metadata d.name in
      {d with binders;labels}) (Iarray.to_list env.decls)) in
  let packed = Marshal.to_string env [] in
  Printf.printf {|let load =
  let cache = Atomic.make None in
  fun () ->
    match Atomic.get cache with
    | Some env -> env
    | None ->
        let env : Leanox_core.Env.t = Marshal.from_string %S 0 in
        ignore (Atomic.compare_and_set cache None (Some env));
        env
|} packed
