open Leanox
open Ir_signal
[@@@alert "-unsafe_multidomain"]

(* SIGWINCH on the Unix platforms targeted by Std.Async.Signal. *)
let number = 28
let fire () = Unix.kill (Unix.getpid ()) number
let pending (p:Ir_task.promise) = Ir_task.pending p.result

let until f =
  let deadline = Unix.gettimeofday () +. 5. in
  while not (f ()) do
    if Unix.gettimeofday () > deadline then failwith "signal timeout";
    Unix.sleepf 0.001
  done

let parallel f = Parallel.init ~jobs:8 ~grain:1 64 f

let () =
  let old = Sys.signal number (Sys.Signal_handle (fun _ -> ())) in
  let s = create number true in
  (match next s with
   | exception Unix.Unix_error (Unix.EBUSY,_,_) -> ()
   | _ -> failwith "replaced host handler");
  assert (not (listening ()));
  (match Sys.signal number Sys.Signal_ignore with
   | Sys.Signal_handle _ -> ()
   | _ -> failwith "lost host handler");
  let promises = parallel (fun _ -> next s) in
  Iarray.iter (fun p -> assert (p == Iarray.get promises 0)) promises;
  let subscribers = parallel (fun _ -> next (create number false)) in
  Gc.full_major ();
  fire ();
  until (fun () -> not (pending (Iarray.get promises 0) || Iarray.exists pending subscribers));
  (* No waiting promise. Each one-shot listener fences a separate
     arrival, but the repeating listener only buffers one notification. *)
  for _ = 1 to 3 do
    let fence = next (create number false) in
    fire ();
    until (fun () -> not (pending fence))
  done;
  cancel s;
  assert (not (pending (next s)));
  assert (pending (next s));
  stop s;
  assert (not (listening ()));
  assert (Sys.signal number old = Sys.Signal_ignore)

let[@inline never] abandon () =
  let s = create number true in
  let p = next s in
  cancel s;
  p

let () =
  let abandoned = Array.init 64 (fun _ -> abandon ()) in
  until (fun () -> Gc.full_major (); not (listening ()));
  assert (not (Ir_async.alive ()));
  assert (Array.for_all pending abandoned)
