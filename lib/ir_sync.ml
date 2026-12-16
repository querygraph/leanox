(* Lean locks use task cells so waiting suspends just the current fiber. *)
open Ir_value

module Monitor = Ir_monitor.Make (struct
  type t = Ir_task.cell
  let create = Ir_task.cell
  let await c = ignore (Ir_task.get c)
  let wake c = Ir_task.fill c (Done unit)
end)

(* A recursive owner is a task, even when another task runs on the
   same worker. Outside the pool the domain itself owns the lock. *)
type who = Free | On_domain of int | In_task of Ir_task.cell
let me () =
  match Ir_task.current_task () with
  | Some c -> In_task c
  | None -> On_domain (Domain.self () :> int)

let same a b = match a,b with
  | On_domain x,On_domain y -> x = y
  | In_task x,In_task y -> x == y
  | _ -> false

type lock = {m : Monitor.t; mutable held : bool}
type recursive = {r : Monitor.t; mutable owner : who; mutable depth : int}
type shared = {s : Monitor.t; mutable readers : int; mutable writing : bool}
type foreign += Lock of lock | Recursive of recursive | Shared of shared | Condvar of Monitor.t

let take_lock l () = not l.held && (l.held <- true; true)
let lock l = Monitor.acquire l.m (take_lock l)
let unlock l = Monitor.release l.m (fun () -> l.held <- false; Retry)

let recursive_mutex () = {r=Monitor.create ();owner=Free;depth=0}

let take_recursive r () =
  let caller = me () in
  if r.depth > 0 && not (same r.owner caller) then false
  else (r.owner <- caller; r.depth <- r.depth + 1; true)

let lock_recursive r = Monitor.acquire r.r (take_recursive r)

let unlock_recursive r =
  Monitor.release r.r (fun () ->
    r.depth <- r.depth - 1;
    if r.depth = 0 then (r.owner <- Free; Retry) else Stay)

let protect_recursive r f =
  lock_recursive r;
  Fun.protect f ~finally:(fun () -> unlock_recursive r)

let take_read s () = not s.writing && (s.readers <- s.readers + 1; true)
let take_write s () = not s.writing && s.readers = 0 && (s.writing <- true; true)

(* Only writers wait behind readers. A writer may have both kinds
   queued behind it, including several readers that can all proceed. *)
let unlock_read s =
  Monitor.release s.s (fun () ->
    s.readers <- s.readers - 1;
    if s.readers = 0 then One else Stay)

let unlock_write s =
  Monitor.release s.s (fun () -> s.writing <- false; All)

let resolve name : (context -> value list -> value option) option =
  let bad () = fail "%s: unexpected arguments" name in
  let create f = Some (fun _ _ -> Some (of_foreign (f ()))) in
  let unary project f = Some (fun _ -> function
    | [v] -> Some (f (project (to_foreign v)))
    | _ -> bad ()) in
  let mutex = function Lock l -> l | _ -> bad () in
  let recursive = function Recursive r -> r | _ -> bad () in
  let shared = function Shared s -> s | _ -> bad () in
  let condvar = function Condvar cv -> cv | _ -> bad () in
  let action project f = unary project (fun x -> f x; unit) in
  let attempt project f = unary project (fun x -> of_bool (f x)) in
  match name with
  | "Std.BaseMutex.new" -> create (fun () -> Lock {m=Monitor.create ();held=false})
  | "Std.BaseMutex.lock" -> action mutex lock
  | "Std.BaseMutex.tryLock" -> attempt mutex (fun l -> Monitor.attempt l.m (take_lock l))
  | "Std.BaseMutex.unlock" -> action mutex unlock
  | "Std.BaseRecursiveMutex.new" -> create (fun () -> Recursive (recursive_mutex ()))
  | "Std.BaseRecursiveMutex.lock" -> action recursive lock_recursive
  | "Std.BaseRecursiveMutex.tryLock" -> attempt recursive (fun r -> Monitor.attempt r.r (take_recursive r))
  | "Std.BaseRecursiveMutex.unlock" -> action recursive unlock_recursive
  | "Std.BaseSharedMutex.new" -> create (fun () ->
      Shared {s=Monitor.create ();readers=0;writing=false})
  | "Std.BaseSharedMutex.read" -> action shared (fun s -> Monitor.acquire s.s (take_read s))
  | "Std.BaseSharedMutex.tryRead" -> attempt shared (fun s -> Monitor.attempt s.s (take_read s))
  | "Std.BaseSharedMutex.write" -> action shared (fun s -> Monitor.acquire s.s (take_write s))
  | "Std.BaseSharedMutex.tryWrite" -> attempt shared (fun s -> Monitor.attempt s.s (take_write s))
  | "Std.BaseSharedMutex.unlockRead" -> action shared unlock_read
  | "Std.BaseSharedMutex.unlockWrite" -> action shared unlock_write
  | "Std.Condvar.new" -> create (fun () -> Condvar (Monitor.create ()))
  | "Std.Condvar.wait" -> Some (fun _ -> function
      | [cv;v] ->
          let l = mutex (to_foreign v) in
          Monitor.wait (condvar (to_foreign cv)) ~unlock:(fun () -> unlock l);
          lock l;
          Some unit
      | _ -> bad ())
  | "Std.Condvar.notifyOne" -> action condvar (fun cv -> Monitor.release cv (fun () -> One))
  | "Std.Condvar.notifyAll" -> action condvar (fun cv -> Monitor.release cv (fun () -> All))
  | _ -> None
