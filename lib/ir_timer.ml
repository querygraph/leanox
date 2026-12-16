(* An armed timer owns exactly one promise. A repeating timer between
   requests remembers its next tick without keeping anything on the loop.
   Consequently a discarded timer is retained only for a pending tick. *)
open Ir_value

module Make (Clock : sig
  type alarm
  val now : unit -> Z.t
  val deadline : alarm -> Z.t
  val at : ?replace:alarm -> Z.t -> (alarm -> unit) -> alarm
  val disarm : alarm -> unit
end) : sig
  type timer
  val create : Z.t -> bool -> timer
  val next : timer -> Ir_task.promise
  val reset : timer -> unit
  val stop : timer -> unit
  val cancel : timer -> unit
end = struct
  type phase =
    | Initial
    | Armed of Clock.alarm * Ir_task.promise
    | Idle of Z.t
    | Finished of Ir_task.promise option

  type timer = {
    period : Z.t;
    repeating : bool;
    lock : Mutex.t;
    mutable phase : phase;
  }

  let active = function Armed _ | Idle _ -> true | Initial | Finished _ -> false

  (* A repeating timer can be collected while idle. Only its first
     activation needs a finalizer. A one-shot always ends explicitly. *)
  let transition t phase =
    (match active t.phase,active phase with
     | false,true ->
         if t.repeating then
           Gc.finalise (fun t -> if active t.phase then Ir_loop.deactivate ()) t;
         Ir_loop.activate ()
     | true,false -> Ir_loop.deactivate ()
     | _ -> ());
    t.phase <- phase

  let create ms repeating =
    (* Repeating timers start immediately, then tick at least 1 ms apart. *)
    let ms = if repeating then Z.max Z.one ms else ms in
    let period = Z.mul ms (Z.of_int 1_000_000) in
    {period;repeating;lock=Mutex.create ();phase=Initial}

  let later t = Z.add (Clock.now ()) t.period

  let fire t key =
    Mutex.protect t.lock (fun () ->
      (* A reset, stop or cancellation can invalidate a callback after
         the loop has taken it off the queue. *)
      match t.phase with
      | Armed (current,p) when current == key ->
          transition t (if t.repeating then Idle (later t) else Finished (Some p));
          (* Publish before another next can observe the idle state.
             Observers only wake callers or enqueue work on the pool. *)
          Ir_task.fill p.result (Done (of_option (Some unit)))
      | _ -> ())

  let arm ?replace t deadline p =
    transition t (Armed (Clock.at ?replace deadline (fire t),p))

  (* Drop missed ticks in one operation, preserving the original phase. *)
  let next_tick t first =
    let now = Clock.now () in
    if Z.gt first now then first
    else Z.sub (Z.add now t.period) (Z.rem (Z.sub now first) t.period)

  let next t = Mutex.protect t.lock (fun () ->
    let start deadline =
      let p = Ir_task.owned_promise () in arm t deadline p; p in
    match t.phase with
    | Initial -> start (if t.repeating then Clock.now () else later t)
    | Idle first -> start (next_tick t first)
    | Armed (key,p) when t.repeating && not (Ir_task.pending p.result) ->
        (* The caller resolved the promise before the timer fired. *)
        let fresh = Ir_task.owned_promise () in t.phase <- Armed (key,fresh); fresh
    | Armed (_,p) | Finished (Some p) -> p
    | Finished None -> Ir_task.promise ())

  let reset t = Mutex.protect t.lock (fun () ->
    match t.phase with
    | Armed (key,p) -> arm ~replace:key t (later t) p
    | Idle _ -> t.phase <- Idle (later t)
    | Initial | Finished _ -> ())

  let stop t = Mutex.protect t.lock (fun () ->
    match t.phase with
    | Armed (key,p) -> Clock.disarm key; transition t (Finished None); Ir_task.release p
    | Idle _ -> transition t (Finished None)
    | Initial | Finished _ -> ())

  let cancel t = Mutex.protect t.lock (fun () ->
    match t.phase with
    | Armed (key,p) ->
        Clock.disarm key;
        transition t (if t.repeating then Idle (Clock.deadline key) else Initial);
        Ir_task.release p
    | Initial | Idle _ | Finished _ -> ())
end

module Live = Make (Ir_loop)
type foreign += Timer of Live.timer

let resolve name : (context -> value list -> value option) option =
  let open Live in
  let io f = Some (fun _ args -> Some (Ir_os.result (fun () -> f args))) in
  let unary f = io (function
    | [v] -> (match to_foreign v with Timer t -> f t | _ -> fail "%s: expected a timer" name)
    | _ -> fail "%s: expected a timer" name) in
  match name with
  | "Std.Internal.UV.Timer.mk" -> io (function
      | [ms;r] -> of_foreign (Timer (create (to_z ms) (to_bool r)))
      | _ -> fail "%s: unexpected arguments" name)
  | "Std.Internal.UV.Timer.next" -> unary (fun t -> of_foreign (Ir_task.Promise (next t)))
  | "Std.Internal.UV.Timer.reset" -> unary (fun t -> reset t; unit)
  | "Std.Internal.UV.Timer.stop" -> unary (fun t -> stop t; unit)
  | "Std.Internal.UV.Timer.cancel" -> unary (fun t -> cancel t; unit)
  | _ -> None
