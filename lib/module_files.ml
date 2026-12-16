(* Shared discovery for kernel modules and executable companions.
   The resolver decides whether paths must be canonicalized. *)
let locate ?fallback dirs name suffix =
  if name = "" || String.contains name '/' || String.contains name '\000' ||
     List.mem "" (String.split_on_char '.' name) then Compact.fail "invalid module name %S" name;
  let rel = (String.map (function '.' -> '/' | c -> c) name) ^ suffix in
  List.find_map (fun dir ->
    let file = Filename.concat dir rel in
    if Sys.file_exists file then Some file else
    Option.bind fallback (fun suffix ->
      let other = Filename.remove_extension file ^ suffix in
      if Sys.file_exists other then Some other else None)) dirs

(* Open all roots together. Canonical paths deduplicate shared imports
   even when one of them is also a top-level input. *)
let discover ~jobs ~kind ~read ~imports ~resolve paths =
  let files = Hashtbl.create 128 and modules = Hashtbl.create 128 in
  (* Discovery is a shared queue, not a sequence of levels: a file's
     imports are read as soon as the file is, so a domain never waits
     for the slowest file of a level. The lock guards the tables, the
     queue and the count of files being read; reading and resolving
     happen outside it. The order is fixed afterwards from the roots. *)
  let lock = Mutex.create () and wake = Condition.create () in
  let queue = Queue.create () and reading = ref 0 and failure = ref None in
  let offer p = if not (Hashtbl.mem files p) then begin Hashtbl.add files p None; Queue.add p queue end in
  List.iter offer paths;
  let rec work () =
    Mutex.lock lock;
    while Queue.is_empty queue && !reading > 0 && !failure = None do Condition.wait wake lock done;
    if Queue.is_empty queue || !failure <> None then begin
      Condition.broadcast wake; Mutex.unlock lock
    end else begin
      let p = Queue.pop queue in
      incr reading;
      Mutex.unlock lock;
      let found = try Ok (read p) with ex -> Error ex in
      Mutex.lock lock;
      let fresh = match found with
        | Error ex -> if !failure = None then failure := Some ex; []
        | Ok src ->
            Hashtbl.replace files p (Some src);
            List.filter (fun name ->
              not (Hashtbl.mem modules name) && (Hashtbl.add modules name ""; true)) (imports src) in
      Mutex.unlock lock;
      let resolved = try Ok (List.map (fun name -> name,resolve name) fresh) with ex -> Error ex in
      Mutex.lock lock;
      (match resolved with
       | Error ex -> if !failure = None then failure := Some ex
       | Ok rs -> List.iter (fun (name,q) -> Hashtbl.replace modules name q; offer q) rs);
      decr reading;
      Condition.broadcast wake;
      Mutex.unlock lock;
      work ()
    end in
  let jobs = max 1 (min jobs Parallel.capacity) in
  if jobs = 1 then work () else Parallel.with_pool (fun dispatch -> dispatch (jobs - 1) work);
  Option.iter raise !failure;
  let seen = Hashtbl.create 128 and ordered = Dynarray.create () in
  let ids = Hashtbl.create 128 in
  let rec visit p =
    match Hashtbl.find_opt seen p with
    | Some true -> ()
    | Some false -> Compact.fail "cyclic %s import at %s" kind p
    | None ->
        Hashtbl.add seen p false;
        let src = Option.get (Hashtbl.find files p) in
        List.iter (fun n -> visit (Hashtbl.find modules n)) (imports src);
        Hashtbl.add ids p (Dynarray.length ordered);
        Dynarray.add_last ordered src;
        Hashtbl.replace seen p true in
  List.iter visit paths;
  let sources = Iarray.init (Dynarray.length ordered) (Dynarray.get ordered) in
  sources,ids,modules
