(* Claim chunk numbers, publish directly into disjoint output slots and
   read them only after the batch has finished. See proofs/Scheduler.lean. *)
(* Respect a shared machine's allocation even when a build step or
   a generated executable would otherwise use every hardware thread. *)
let capacity =
  let hardware = Domain.recommended_domain_count () in
  match Sys.getenv_opt "LEANOX_MAX_DOMAINS" with
  | None -> hardware
  | Some s ->
      match int_of_string_opt s with
      | Some n when n>0 -> min n hardware
      | _ -> invalid_arg "LEANOX_MAX_DOMAINS must be a positive integer"

let chunks ~grain n =
  if grain < 1 || n < 0 || n > Sys.max_array_length then invalid_arg "invalid parallel range";
  if n = 0 then 0 else 1 + (n-1) / grain

let range ~grain n k =
  let start = k * grain in
  #(start, start + min grain (n - start))

(* One coordinator submits batches synchronously. Grow on demand and wake
   only the workers needed for this batch. The coordinator also does work.
   The lock protects the mailboxes, completion count and shutdown flag. *)
let with_workers use =
  let lock = Mutex.create () and finished = Condition.create () in
  let workers = Dynarray.create () and closed = ref false in
  let remaining = ref 0 and failure = ref None in
  let add_worker () =
    let ready = Condition.create () and task = ref None in
    let rec loop () =
      match !task with
      | None ->
        if not !closed then (Condition.wait ready lock; loop ())
      | Some run ->
        task := None;
        Mutex.unlock lock;
        let error = try run (); None with ex -> Some ex in
        Mutex.lock lock;
        if Option.is_some error then failure := error;
        decr remaining;
        if !remaining = 0 then Condition.signal finished;
        loop ()
    in
    let spawn = (Domain.spawn [@alert "-do_not_spawn_domains-unsafe_multidomain"]) in
    let worker = spawn (fun () -> Mutex.protect lock loop) in
    Dynarray.add_last workers (worker,ready,task)
  in
  let owner = Domain.self () and busy = ref false in
  let dispatch extra ~main run =
    if Domain.self () <> owner || !busy || !closed then invalid_arg "inactive or busy pool";
    while Dynarray.length workers < extra do add_worker () done;
    busy := true;
    Mutex.protect lock (fun () ->
      remaining := extra;
      for i = 0 to extra - 1 do
        let _,ready,task = Dynarray.get workers i in
        task := Some run;
        Condition.signal ready
      done);
    let error = try main (); None with ex -> Some ex in
    Mutex.protect lock (fun () ->
      while !remaining > 0 do Condition.wait finished lock done);
    busy := false;
    let worker_error = !failure in
    failure := None;
    Option.iter raise error;
    Option.iter raise worker_error
  in
  Fun.protect (fun () -> use dispatch) ~finally:(fun () ->
    Mutex.protect lock (fun () ->
      closed := true;
      Dynarray.iter (fun (_,ready,_) -> Condition.signal ready) workers);
    Dynarray.iter (fun (worker,_,_) -> Domain.join worker) workers)

let with_pool use =
  with_workers (fun dispatch -> use (fun n work -> dispatch n ~main:work work))

let init ?pool ~jobs ~grain n f =
  if jobs < 1 then invalid_arg "invalid parallelism";
  let chunks = chunks ~grain n in
  let count = min chunks (min jobs capacity) in
  if count <= 1 then Iarray.init n f
  else begin
    let cursor = Atomic.make 0 in
    let slots = Array.make n (Error (Failure "unclaimed work item")) in
    let rec work () =
      let k = Atomic.fetch_and_add cursor 1 in
      if k < chunks then begin
        let #(start,stop) = range ~grain n k in
        for i = start to stop - 1 do
          slots.(i) <- (try Ok (f i) with ex -> Error ex)
        done;
        work ()
      end in
    (* Callbacks use libraries without portability annotations. Inputs
       are frozen and each output slot has exactly one writer. *)
    (match pool with
    | Some dispatch -> dispatch (count-1) work
    | None ->
      let spawn = (Domain.spawn [@alert "-do_not_spawn_domains-unsafe_multidomain"]) in
      let workers = List.init (count-1) (fun _ -> spawn work) in
      work ();
      List.iter Domain.join workers);
    Iarray.init n (fun i -> match slots.(i) with Ok x -> x | Error ex -> raise ex)
  end

(* Like [init], for items whose neighbours share work. The first
   [singles] items are claimed one at a time from a common cursor. The
   rest are cut into one contiguous share per domain, which its domain
   takes in order; a domain that finishes its share helps with the
   others', from their cursors. So neighbours mostly stay on one
   domain and nothing waits while work is left. A claim is [grain]
   items while a share has plenty left and shrinks towards one item as
   it runs out, so the end of a share is never one long claim running
   on alone. *)
(* The first argument to [f] identifies a worker for this batch only.
   It stays the same when the worker helps with another share. *)
let init_near_indexed ?pool ~jobs ~singles ~grain n f =
  if jobs < 1 || grain < 1 || singles < 0 || singles > n then invalid_arg "invalid parallelism";
  let count = min n (min jobs capacity) in
  if count <= 1 then Iarray.init n (f 0)
  else begin
    let rest = n - singles in
    let lo s = singles + s * rest / count in
    let next = Array.init count (fun s -> Atomic.make (lo s)) in
    let single = Atomic.make 0 and ids = Atomic.make 0 in
    let slots = Array.make n (Error (Failure "unclaimed work item")) in
    let run me i = slots.(i) <- (try Ok (f me i) with ex -> Error ex) in
    let rec singles_ me =
      let i = Atomic.fetch_and_add single 1 in
      if i < singles then (run me i; singles_ me) in
    let rec share me s =
      let c = Atomic.get next.(s) and stop = lo (s+1) in
      if c < stop then begin
        let k = max 1 (min grain ((stop - c) / (2 * count))) in
        if Atomic.compare_and_set next.(s) c (c + k) then
          for i = c to c + k - 1 do run me i done;
        share me s
      end in
    let work () =
      let me = Atomic.fetch_and_add ids 1 mod count in
      singles_ me;
      for k = 0 to count - 1 do share me ((me + k) mod count) done in
    (match pool with
    | Some dispatch -> dispatch (count-1) work
    | None ->
      let spawn = (Domain.spawn [@alert "-do_not_spawn_domains-unsafe_multidomain"]) in
      let workers = List.init (count-1) (fun _ -> spawn work) in
      work ();
      List.iter Domain.join workers);
    Iarray.init n (fun i -> match slots.(i) with Ok x -> x | Error ex -> raise ex)
  end

let init_near ?pool ~jobs ~singles ~grain n f =
  init_near_indexed ?pool ~jobs ~singles ~grain n (fun _ -> f)
