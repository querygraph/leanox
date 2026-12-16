(* A monitor protects a lock's state and the queue of callers that could
   not take it. The guard covers the test and enqueue together. Sleeping
   and waking can run Lean code, so both happen outside the guard. *)
module Make (Cell : sig
  type t
  val create : unit -> t
  val await : t -> unit
  val wake : t -> unit
end) : sig
  type t
  (* Retry coalesces successive releases of an exclusive lock.
     Each One sends a separate notification, even before resumption. *)
  type wake = Stay | Retry | One | All
  val create : unit -> t
  val attempt : t -> (unit -> bool) -> bool
  val acquire : t -> (unit -> bool) -> unit
  val release : t -> (unit -> wake) -> unit
  val wait : t -> unlock:(unit -> unit) -> unit
end = struct
  type t = {guard : Mutex.t; queue : Cell.t Queue.t; mutable retrying : bool}
  type wake = Stay | Retry | One | All

  let create () = {guard=Mutex.create (); queue=Queue.create ();retrying=false}
  let attempt m take = Mutex.protect m.guard take

  let enqueue m =
    let c = Cell.create () in
    Queue.push c m.queue;
    c

  let release m change =
    Mutex.lock m.guard;
    let wake = change () in
    if Queue.is_empty m.queue then Mutex.unlock m.guard
    else match wake with
      | Stay -> Mutex.unlock m.guard
      | Retry when m.retrying -> Mutex.unlock m.guard
      | Retry | One ->
          if wake = Retry then m.retrying <- true;
          let c = Queue.pop m.queue in
          Mutex.unlock m.guard;
          Cell.wake c
      | All ->
          let ready = Queue.create () in
          Queue.transfer m.queue ready;
          Mutex.unlock m.guard;
          Queue.iter Cell.wake ready

  (* A caller can take and release several times before a worker
     resumes. Keep one retry in flight until it retests the lock. *)
  let rec enter m take resuming =
    Mutex.lock m.guard;
    if resuming then m.retrying <- false;
    if take () then Mutex.unlock m.guard
    else begin
      let c = enqueue m in
      Mutex.unlock m.guard;
      match Cell.await c with
      | () -> enter m take true
      | exception e ->
          (* A host error can abort a blocking caller before or after its
             cell was selected. Let every other contender retry. *)
          release m (fun () -> m.retrying <- false; All);
          raise e
    end

  let acquire m take = enter m take false

  (* Register while still holding the Lean mutex. A notification between
     unlock and await is remembered by the cell. *)
  let wait m ~unlock =
    let c = Mutex.protect m.guard (fun () -> enqueue m) in
    unlock ();
    Cell.await c
end
