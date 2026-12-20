(* Lean resolves a promise to none when its last owner lets go. An
   entry pairs the promise, held weakly, with its result cell, held
   until the cell is filled: a fiber waiting for the cell is reachable
   only through it, and a filled cell kept here would keep its value
   (an environment, say) alive. The pool calls check after its last
   active worker suspends. *)
[@@@alert "-unsafe_multidomain"]

module Make (P : sig
  type t
  type cell
  val cell : t -> cell
  val pending : cell -> bool
  val on_fill : cell -> (unit -> unit) -> unit
  val dropped : cell -> unit
end) : sig
  val watch : P.t -> unit
  val begin_wait : unit -> unit
  val end_wait : unit -> unit
  val check : unit -> unit
end = struct
  let waiters = Atomic.make 0
  let begin_wait () = Atomic.incr waiters
  let end_wait () = Atomic.decr waiters

  let promises : (P.t Weak.t * P.cell option Atomic.t) list ref = ref []
  let waiting (_,c) = match Atomic.get c with Some c -> P.pending c | None -> false
  (* Resolved entries leave at each collection, and whenever the table has
     doubled since it was last pruned. *)
  let pruned = ref 0 and entries = Atomic.make 0
  let promises_lock = Mutex.create ()

  let stuck () =
    Atomic.get waiters > 0 && Atomic.get entries > 0 && Ir_task_pool.idle ()

  (* Resolve the promises the collector reclaimed; say whether there were any. *)
  let sweep () =
    let dropped = Mutex.protect promises_lock (fun () ->
      let live,dropped = List.partition (fun (w,_) -> Weak.check w 0)
          (List.filter waiting !promises) in
      promises := live; pruned := List.length live; Atomic.set entries !pruned; dropped) in
    List.iter (fun (_,c) -> Option.iter P.dropped (Atomic.get c)) dropped;
    dropped <> []

  let minors = Atomic.make 0 and majors = Atomic.make 0

  (* A dropped promise is usually young, so a minor collection comes first. *)
  let collect ~full =
    Gc.minor (); Atomic.incr minors;
    if not (sweep ()) && full && stuck () then begin
      Gc.full_major ();
      Atomic.incr majors;
      ignore (sweep ())
    end

  let requested = ref false and earliest = ref 0.
  let collector_lock = Mutex.create () and collector_wake = Condition.create ()
  (* Started by the first request, from whichever domain makes it. *)
  let collector_started = Atomic.make false
  let collector () = (Domain.spawn [@alert "-do_not_spawn_domains"]) (fun () ->
    while true do
      Mutex.lock collector_lock;
      while not !requested do Condition.wait collector_wake collector_lock done;
      requested := false;
      Mutex.unlock collector_lock;
      if stuck () then collect ~full:false;
      let pause = !earliest -. Unix.gettimeofday () in
      if pause > 0. then Unix.sleepf pause;
      if stuck () then begin
        let t = Unix.gettimeofday () in
        collect ~full:true;
        let now = Unix.gettimeofday () in
        earliest := now +. 9. *. (now -. t)
      end
    done)

  let check () =
    if stuck () then begin
      if not (Atomic.exchange collector_started true) then ignore (collector ());
      Mutex.protect collector_lock (fun () -> requested := true; Condition.signal collector_wake)
    end

  let watch p =
    let w = Weak.create 1 and c = Atomic.make (Some (P.cell p)) in
    Weak.set w 0 (Some p);
    P.on_fill (P.cell p) (fun () -> Atomic.set c None);
    Mutex.protect promises_lock (fun () ->
      promises := (w,c) :: !promises;
      let count = Atomic.get entries + 1 in
      if count > 2 * max 64 !pruned then begin
        promises := List.filter waiting !promises;
        pruned := List.length !promises;
        Atomic.set entries !pruned
      end else Atomic.set entries count)

  let () = at_exit (fun () -> if Ir_environment.get "LEANOX_GC_TRACE" <> None then
    Printf.eprintf "collections: %d minor, %d full\n%!" (Atomic.get minors) (Atomic.get majors))
end
