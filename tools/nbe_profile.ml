(* Replay the declarations picked by LEANOX_SLOWEST, each with a fresh
   session. Count values after evaluation, off the checker's hot path.
   This diagnoses definitions and proofs. It does not verify a library. *)
open Leanox
module V = Nbe

type head = Constant of int | Projection of int * int | Other of int

let kind worker value =
  let h = V.head worker value in
  let tag = V.tag worker h in
  let head =
    if tag = V.vconst then Constant (V.va worker h)
    else if tag = V.vproj then Projection (V.va worker h, V.vb worker h)
    else Other tag in
  head, V.nargs worker value

let describe (store : Store.t) (head, arity) =
  let name id = store.decls.(id).name in
  let label = match head with
    | Constant id -> name id
    | Projection (id, field) -> Printf.sprintf "%s.%d" (name id) field
    | Other tag ->
        List.assoc tag V.[vsort,"sort"; vnat,"nat"; vbig,"big nat"; vstr,"string";
                          vlam,"lambda"; vpi,"pi"; vpit,"lambda type"; vfvar,"variable";
                          vdummy,"placeholder"] in
  if arity = 0 then label else Printf.sprintf "%s/%d" label arity

let profile worker id =
  V.reset worker;
  V.check worker ~fuel:V.unlimited id;
  let total = V.get_nvals worker in
  let counts = Hashtbl.create 256 in
  for i = 0 to total - 1 do
    let k = kind worker i in
    Hashtbl.replace counts k (1 + Option.value (Hashtbl.find_opt counts k) ~default:0)
  done;
  let ranked = Hashtbl.fold (fun k n acc -> (n, describe worker.store k) :: acc) counts []
    |> List.sort (fun a b -> compare b a) in
  total, V.unlimited - V.get_fuel worker, List.take 10 ranked

let () =
  let jobs = ref Parallel.capacity and args = ref [] in
  let usage = "nbe_profile [-j JOBS] FILE.olean DECL..." in
  Arg.parse ["-j", Arg.Set_int jobs, "N domains"] (fun s -> args := s :: !args) usage;
  let jobs = min !jobs Parallel.capacity in
  let file, names = match List.rev !args with
    | file :: (_ :: _ as names) when jobs > 0 -> file, List.sort_uniq String.compare names
    | _ -> prerr_endline usage; exit 2 in
  let store,_ = Store_cache.load ~jobs file in
  let lookup name =
    let reject reason = Printf.eprintf "%s: %s\n" name reason; exit 2 in
    match Hashtbl.find_opt store.ids name with
    | None -> reject "unknown declaration"
    | Some id -> match store.decls.(id).kind with
      | Store.Thm _ | Defn _ | Opaque _ -> id
      | _ -> reject "expected a theorem, definition or opaque declaration" in
  let ids = Iarray.of_list (List.map lookup names) in
  let workers = Kernel.workers ~jobs ~crowded:(jobs > 2) store in
  let n = Iarray.length ids in
  let release () =
    Array.iter (fun w -> if Lazy.is_val w then
      Store.release_chunks store (Lazy.force w).V.arena) workers in
  let results = Fun.protect ~finally:release (fun () ->
    Parallel.init_near_indexed ~jobs ~singles:n ~grain:1 n (fun slot i ->
      profile (Lazy.force workers.(slot)) (Iarray.get ids i))) in
  Iarray.iteri (fun i (total, steps, ranked) ->
    Printf.printf "%s  %d values  %d steps\n" store.decls.(Iarray.get ids i).name total steps;
    List.iter (fun (count, label) -> Printf.printf "%10d  %s\n" count label) ranked) results
