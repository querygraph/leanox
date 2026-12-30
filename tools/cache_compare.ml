(* The store a cache maps against the store decoded from the files: the
   same tables, and every theorem's proof relocated from its block the
   same terms, with the same ids, as decoded from its file. Proofs are
   taken in order in sessions of [session] proofs, so that the arena's
   memo is shared between proofs as in the kernel.
   cache_compare FILE.olean [session] *)
open Leanox
module S = Store

let () =
  let path = Unix.realpath Sys.argv.(1) in
  let session = if Array.length Sys.argv > 2 then int_of_string Sys.argv.(2) else 64 in
  let jobs = Domain.recommended_domain_count () in
  let dirs = Olean.search_path path [] in
  let fail fmt = Printf.ksprintf (fun s -> prerr_endline s; exit 1) fmt in
  (* A directory of its own: writing a cache evicts its namesakes. *)
  let dir = Filename.temp_dir "leanox" "" in
  let file = Filename.concat dir (Store_cache.file_name path dirs) in
  let a,_,b = Store_cache.rebuild ~jobs file path dirs in
  Sys.remove file; Sys.rmdir dir;
  let b = match b with Ok b -> b | Error why -> fail "%s" why in
  if a.terms <> b.terms then fail "terms %d %d" a.terms b.terms;
  for i = 0 to S.width * a.terms - 1 do
    if Ints.get a.nodes i <> Ints.get b.nodes i then fail "node word %d" i done;
  for i = 0 to a.terms - 1 do if Ints.get a.latest i <> Ints.get b.latest i then fail "latest %d" i done;
  if a.levels <> b.levels then fail "levels";
  if a.lists <> b.lists then fail "lists";
  if a.strs <> b.strs then fail "strs";
  if a.params <> b.params then fail "params %d %d" (Array.length a.params) (Array.length b.params);
  if not (Array.for_all2 Z.equal a.nats b.nats) then fail "nats";
  if a.decls <> b.decls || a.order <> b.order || a.files <> b.files || a.home <> b.home || a.cases <> b.cases || a.matchers <> b.matchers
     || a.shapes <> b.shapes     || a.known <> b.known then fail "declarations";
  if Hashtbl.length a.ids <> Hashtbl.length b.ids
     || Hashtbl.fold (fun k v ok -> ok && Hashtbl.find_opt b.ids k = Some v) a.ids true = false then fail "ids";
  (* The write took term ids of [a]: both now hand them out afresh. *)
  a.chunks.free <- []; Atomic.set a.chunks.next a.terms;
  let xa = S.arena () and xb = S.arena () in
  let checked = ref 0 and compared = ref 0 in
  let seen = Hashtbl.create 1024 in
  let rec same x y =
    if x <> y then fail "proof %d: term %d against %d" !checked x y;
    if x >= a.terms && not (Hashtbl.mem seen x) then begin
      Hashtbl.add seen x ();
      incr compared;
      for k = 0 to S.width - 1 do
        if Ints.get a.nodes (S.width*x+k) <> Ints.get b.nodes (S.width*x+k) then
          fail "proof %d: term %d word %d: %d against %d" !checked x k
            (Ints.get a.nodes (S.width*x+k)) (Ints.get b.nodes (S.width*x+k))
      done;
      if Ints.get a.latest x <> Ints.get b.latest x then fail "proof %d: latest of %d" !checked x;
      let w k = Ints.get a.nodes (S.width*x+k) in
      let kd = w 0 land 15 in
      if kd = S.app || kd = S.lam || kd = S.pi then (same (w 1) (w 1); same (w 2) (w 2))
      else if kd = S.let_ then (same (w 1) (w 1); same (w 2) (w 2); same (w 3) (w 3))
      else if kd = S.proj then same (w 3) (w 3)
    end in
  let tables () =
    if Ints.sub xa.alevels.data xa.alevels.len <> Ints.sub xb.alevels.data xb.alevels.len
       || Dynarray.to_list xa.alists <> Dynarray.to_list xb.alists
       || Dynarray.to_list xa.astrs <> Dynarray.to_list xb.astrs
       || Dynarray.to_list xa.aparams <> Dynarray.to_list xb.aparams
       || not (List.for_all2 Z.equal (Dynarray.to_list xa.anats) (Dynarray.to_list xb.anats))
    then fail "proof %d: arena tables" !checked in
  Array.iter (fun c -> match a.decls.(c).kind with
    | S.Thm p ->
        let x = S.proof a xa p and y = S.proof b xb p in
        Hashtbl.reset seen;
        same x y; incr checked;
        if !checked mod session = 0 then (tables (); S.clear a xa; S.clear b xb)
    | _ -> ()) a.order;
  tables ();
  Printf.printf "%d proofs, %d arena terms compared: the same\n" !checked !compared
