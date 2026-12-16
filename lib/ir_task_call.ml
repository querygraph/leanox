(* A top-level IR call has one blocking caller. Lean reports its errors
   as values. A host exception in a worker can strand that caller on
   a different cell, for example a promise the worker could not resolve.
   Wake it on the first exception as well as on normal completion. *)
type t = {
  lock : Mutex.t;
  changed : Condition.t;
  failure : exn option Atomic.t;
  supervised : bool;
}

let create supervised =
  {lock=Mutex.create (); changed=Condition.create (); failure=Atomic.make None; supervised}

let root = (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> create false)
let caller () = (Domain.DLS.get [@alert "-unsafe_multidomain"]) root

let check t = match Atomic.get t.failure with
  | None -> ()
  | Some exn -> raise exn

let run f =
  let previous = caller () and t = create true in
  let set v = (Domain.DLS.set [@alert "-unsafe_multidomain"]) root v in
  set t;
  Fun.protect ~finally:(fun () -> set previous) (fun () ->
    let value = f () in
    check t;
    value)

let wake t = Mutex.protect t.lock (fun () -> Condition.signal t.changed)

let failed t exn =
  if not t.supervised then true
  else if Atomic.compare_and_set t.failure None (Some exn) then (wake t; true)
  else false

let wait t pending =
  Mutex.protect t.lock (fun () ->
    while pending () do
      check t;
      Condition.wait t.changed t.lock
    done;
    check t)
