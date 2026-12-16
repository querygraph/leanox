open Leanox
open Ir_async
[@@@alert "-unsafe_multidomain"]

let until f =
  let limit = Unix.gettimeofday () +. 5. in
  while not (f ()) do
    if Unix.gettimeofday () > limit then failwith "activity timeout";
    Unix.sleepf 0.001
  done

(* Occupy all four resolver workers. The fifth request must remain
   active after leaving the queue and until it publishes its result. *)
let () =
  assert (not (alive ()));
  let started = Atomic.make 0 and release = Atomic.make false in
  let request () =
    Ir_blocking.request (fun () ->
      Atomic.incr started;
      until (fun () -> Atomic.get release);
      Ir_value.unit)
    |> Ir_task.the_promise in
  let tasks = Array.init 5 (fun _ -> request ()) in
  until (fun () -> Atomic.get started = 4);
  assert (alive ());
  Atomic.set release true;
  until (fun () -> Array.for_all (fun (p:Ir_task.promise) -> not (Ir_task.pending p.result)) tasks);
  assert (not (alive ()));
  (match async (fun _ -> raise Exit) with
   | exception Exit -> ()
   | _ -> assert false);
  assert (not (alive ()))

(* Repeating timers remain active between ticks. Their last caller can
   disappear without an explicit stop. *)
let () =
  let waits = Array.init 32 (fun _ ->
    Ir_timer.Live.next (Ir_timer.Live.create (Z.of_int 60000) true)) in
  until (fun () -> Array.for_all (fun (p:Ir_task.promise) -> not (Ir_task.pending p.result)) waits);
  until (fun () -> Gc.full_major (); not (alive ()))

(* Each listening descriptor counts once even after another listen.
   Dropping the socket must both retire the listener and close the fd. *)
let listener _ =
  let addr = Unix.ADDR_INET (Unix.inet_addr_loopback,0) in
  match Ir_value.to_foreign (socket None) with
  | Socket s ->
      let fd = open_for s addr in
      Unix.bind fd addr;
      ignore (listen s 8);
      ignore (listen s 16);
      assert (alive ());
      ignore (Sys.opaque_identity s);
      fd
  | _ -> assert false

let () =
  let fds = Array.init 16 listener in
  until (fun () -> Gc.full_major (); not (alive ()));
  Array.iter (fun fd ->
    match Unix.getsockname fd with
    | exception Unix.Unix_error (Unix.EBADF,_,_) -> ()
    | _ -> failwith "listener leaked its descriptor") fds
