(* One shared queue for new work, one private queue per worker for
   continuations. Never run a job or its effect handler under the lock. *)
[@@@alert "-unsafe_multidomain"]

type job = unit -> unit
type worker = {
  resumes : job Queue.t;
  wake : Condition.t;
  mutable slot : int;
}

let size = max 1 (Parallel.capacity - 1)
let workers = Array.init size (fun _ ->
  {resumes=Queue.create (); wake=Condition.create (); slot= -1})
let fresh : job Queue.t = Queue.create ()
let lock = Mutex.create ()
let started = Atomic.make false
let on_worker = Domain.DLS.new_key (fun () -> false)
let inside () = Domain.DLS.get on_worker

(* Count jobs from publication until they finish or suspend. Taking
   one from a queue cannot temporarily make the pool look idle. *)
let outstanding = Atomic.make 0
let idle () = Atomic.get outstanding = 0

(* Under lock, a sleeper's slot is its index, or -1 after a wakeup.
   Swap the last sleeper into the opening so that both "wake any"
   and "wake this worker" remove one entry in constant time. *)
let sleepers = Dynarray.create ()

let wake w =
  if w.slot >= 0 then begin
    let last = Dynarray.pop_last sleepers in
    if last != w then begin
      last.slot <- w.slot;
      Dynarray.set sleepers last.slot last
    end;
    w.slot <- -1;
    Condition.signal w.wake
  end

let wake_any () =
  if not (Dynarray.is_empty sleepers) then wake (Dynarray.get_last sleepers)

let sleep w =
  w.slot <- Dynarray.length sleepers;
  Dynarray.add_last sleepers w;
  while w.slot >= 0 do Condition.wait w.wake lock done

let resume w job =
  Mutex.protect lock (fun () ->
    Atomic.incr outstanding;
    Queue.push job w.resumes;
    wake w)

let take queue =
  let job = Queue.pop queue in
  Mutex.unlock lock;
  job

let rec run_next fiber w =
  if not (Queue.is_empty w.resumes) then begin
    (* Fresh work may have woken us just before our continuation became
       ready. Pass that wakeup on before entering the continuation. *)
    if not (Queue.is_empty fresh) then wake_any ();
    let continue = take w.resumes in
    continue ()
  end else if not (Queue.is_empty fresh) then begin
    let job = take fresh in
    fiber w job
  end else (sleep w; run_next fiber w)

let run fiber on_idle w =
  Domain.DLS.set on_worker true;
  while true do
    Mutex.lock lock;
    run_next fiber w;
    if Atomic.fetch_and_add outstanding (-1) = 1 then on_idle ()
  done

let start ~fiber ~on_idle =
  if not (Atomic.get started) && Atomic.compare_and_set started false true then
    Array.iter (fun w ->
      let spawn = (Domain.spawn [@alert "-do_not_spawn_domains"]) in
      ignore (spawn (fun () -> run fiber on_idle w))) workers

let submit job =
  Mutex.protect lock (fun () ->
    Atomic.incr outstanding;
    Queue.push job fresh;
    wake_any ())
