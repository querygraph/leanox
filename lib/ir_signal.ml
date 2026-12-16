(* One process handler per signal number. The loop owns a subscription
   until stop, one-shot delivery or collection after cancellation. *)
open Ir_value
[@@@alert "-unsafe_multidomain"]

external install : int -> Unix.file_descr -> unit = "leanox_signal_install"
external take : int -> bool = "leanox_signal_take" [@@noalloc]
external restore : int -> unit = "leanox_signal_restore" [@@noalloc]
external wake : unit -> unit = "leanox_signal_wake" [@@noalloc]

type owner = Loop | Caller
type arrival = Empty | Buffered
type phase =
  | Initial
  | Waiting of Ir_task.promise
  | Idle of owner * arrival
  | Delivered of Ir_task.promise
  | Stopped

type subscription = {
  number : int;
  repeating : bool;
  mutable phase : phase;
  dropped : bool Atomic.t;
}
(* Only the caller holds the handle. The registry retains its state. *)
type t = { state : subscription }
type foreign += Signal of t

let create number repeating =
  {state={number;repeating;phase=Initial;dropped=Atomic.make false}}

let resolve_promise s (p:Ir_task.promise) =
  let result = Ir_task.Done (of_option (Some (of_int s.number))) in
  Ir_task.try_fill p.result result

let resolved s =
  let p = Ir_task.promise () in
  ignore (resolve_promise s p); p

let deliver s =
  if not s.repeating then Ir_loop.deactivate ();
  match s.phase with
  | Waiting p ->
      let consumed = resolve_promise s p in
      s.phase <- (if not s.repeating then Delivered p
                  else Idle (Loop, if consumed then Empty else Buffered))
  | Idle (owner,_) ->
      s.phase <- (if s.repeating then Idle (owner,Buffered) else Delivered (resolved s))
  | Initial | Stopped | Delivered _ -> assert false

module Numbers = Map.Make (Int)
let lock = Mutex.create ()
let active = ref Numbers.empty

let listening () = Mutex.protect lock (fun () -> not (Numbers.is_empty !active))

let retain s = match s.phase with
  | Idle (Caller,_) when Atomic.get s.dropped -> Ir_loop.deactivate (); false
  | Waiting _ | Idle _ -> true
  | Initial | Stopped | Delivered _ -> false

let sweep number listeners =
  if take number then List.iter deliver listeners;
  List.filter retain listeners

let dispatch number listeners =
  match sweep number listeners with
  | [] -> restore number; None
  | live -> Some live

(* One permanent pipe, allocated on first use. GC finalizers can wake
   this loop even while the collecting domain holds the registry lock. *)
let pipe = lazy (
  let r,w = Unix.pipe ~cloexec:true () in
  Unix.set_nonblock w;
  let scratch = Bytes.create 256 in
  let rec drain () =
    ignore (Ir_os.retry (fun () -> Unix.read r scratch 0 256));
    Mutex.protect lock (fun () -> active := Numbers.filter_map dispatch !active);
    Ir_loop.watch_read r drain in
  Ir_loop.watch_read r drain;
  w)

let start handle s =
  let w = Lazy.force pipe in
  let add old =
    (* An arrival before registration belongs only to older listeners. *)
    let live = match old with
      | None -> install s.number w; []
      | Some listeners -> sweep s.number listeners in
    Some (s :: live) in
  active := Numbers.update s.number add !active;
  Ir_loop.activate ();
  Gc.finalise (fun h -> Atomic.set h.state.dropped true; wake ()) handle

let with_handle handle f =
  let result = Mutex.protect lock (fun () -> f handle.state) in
  ignore (Sys.opaque_identity handle);
  result

let next handle = with_handle handle (fun s ->
  let wait () =
    let p = Ir_task.owned_promise () in s.phase <- Waiting p; p in
  match s.phase with
  | Initial -> start handle s; wait ()
  | Idle (_,Empty) -> wait ()
  | Idle (_,Buffered) -> s.phase <- Idle (Loop,Empty); resolved s
  | Waiting p when s.repeating && not (Ir_task.pending p.result) -> wait ()
  | Waiting p | Delivered p -> p
  | Stopped -> Ir_task.promise ())

let finish s phase =
  (match s.phase with Waiting p -> Ir_task.release p | _ -> ());
  s.phase <- phase

let stop handle = with_handle handle (fun s -> match s.phase with
  | Initial | Delivered _ | Stopped -> ()
  | _ ->
      Ir_loop.deactivate ();
      finish s Stopped;
      let remove listeners = match List.filter (fun t -> t != s) listeners with
        | [] -> restore s.number; None
        | rest -> Some rest in
      active := Numbers.update s.number (fun old -> Option.bind old remove) !active)

let cancel handle = with_handle handle (fun s -> match s.phase with
  | Waiting _ -> finish s (Idle (Caller,Empty))
  | Idle (_,arrival) -> s.phase <- Idle (Caller,arrival)
  | _ -> ())

let resolve name : (context -> value list -> value option) option =
  let io f = Some (fun _ args -> Some (Ir_os.result (fun () -> f args))) in
  let bad () = fail "%s: unexpected arguments" name in
  let unary f = io (function
    | [v] -> (match to_foreign v with Signal h -> f h | _ -> bad ())
    | _ -> bad ()) in
  match name with
  | "Std.Internal.UV.Signal.mk" -> io (function
      | [n;r] ->
          let number = Int32.to_int (Int32.of_int (to_int n)) in
          of_foreign (Signal (create number (to_bool r)))
      | _ -> bad ())
  | "Std.Internal.UV.Signal.next" -> unary (fun h -> of_foreign (Ir_task.Promise (next h)))
  | "Std.Internal.UV.Signal.stop" -> unary (fun s -> stop s; unit)
  | "Std.Internal.UV.Signal.cancel" -> unary (fun s -> cancel s; unit)
  | _ -> None
