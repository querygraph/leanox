(* Time the two stages of loading an export. An optional snapshot
   compares the packed terms, declaration order and side tables across
   implementations, outside both timers. *)
open Leanox

let snapshot path (s : Store.t) =
  Out_channel.with_open_bin path (fun oc ->
    let write x = Marshal.to_channel oc x [Marshal.No_sharing] in
    write (Ints.sub s.nodes (Store.width * s.terms));
    write (Ints.sub s.latest s.terms);
    write (s.levels,s.lists,s.nats,s.strs,s.params);
    write (s.decls,s.order,s.cases,s.matchers,s.known,s.proofs))

let () =
  let jobs = int_of_string Sys.argv.(1) in
  let start = Unix.gettimeofday () in
  let env = Export.file ~jobs Sys.argv.(2) in
  let loaded = Unix.gettimeofday () and allocated = Gc.allocated_bytes () in
  let store = Store.of_env env in
  let packed = Unix.gettimeofday () and bytes = Gc.allocated_bytes () -. allocated in
  Printf.printf "%d declarations, %d terms, read %.4fs, pack %.4fs, pack %.0f bytes\n%!"
    (Array.length store.decls) store.terms (loaded -. start) (packed -. loaded) bytes;
  if Array.length Sys.argv = 4 then snapshot Sys.argv.(3) store
