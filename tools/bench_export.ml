(* Time loading via an environment or directly from the compact graph
   (LEANOX_GRAPH=1). Snapshots are outside both timers. The allocation
   counter measures the coordinating domain. *)
open Leanox

let snapshot path (s : Store.t) =
  Out_channel.with_open_bin path (fun oc ->
    let write x = Marshal.to_channel oc x [Marshal.No_sharing] in
    write (Ints.sub s.nodes (Store.width * s.terms));
    write (Ints.sub s.latest s.terms);
    write (s.levels,s.lists,s.nats,s.strs,s.params);
    write (s.decls,s.order,s.cases,s.matchers,s.shapes,s.known,s.proofs))

let () =
  let jobs = int_of_string Sys.argv.(1) in
  let start = Unix.gettimeofday () in
  let initial = Gc.allocated_bytes () in
  let store = if Sys.getenv_opt "LEANOX_GRAPH" <> None then
    Export_store.store (Export_store.file ~jobs Sys.argv.(2))
  else begin
    let env = Export.file ~jobs Sys.argv.(2) in
    let loaded = Unix.gettimeofday () and allocated = Gc.allocated_bytes () in
    let store = Store.of_env env in
    let packed = Unix.gettimeofday () and bytes = Gc.allocated_bytes () -. allocated in
    Printf.printf "read %.4fs, pack %.4fs, pack %.0f bytes\n" (loaded -. start) (packed -. loaded) bytes;
    store
  end in
  Printf.printf "%d declarations, %d terms, total %.4fs, %.0f bytes\n%!"
    (Array.length store.decls) store.terms (Unix.gettimeofday () -. start) (Gc.allocated_bytes () -. initial);
  if Array.length Sys.argv = 4 then snapshot Sys.argv.(3) store
