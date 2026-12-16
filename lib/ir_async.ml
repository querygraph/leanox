(* Lean's event loop (Std.Internal.UV, libuv in Lean's runtime) on one
   OxCaml domain. The loop waits in select on the descriptors that have
   watchers and on a pipe that wakes it, with the nearest timer deadline
   as its timeout. Its callbacks only fill task cells, so Lean code never
   runs on the loop domain: it waits on the promises the loop resolves,
   on the task pool. *)
[@@@alert "-unsafe_multidomain"]
open Ir_value

let ok = Option.some

(* The loop's state, under one lock. Alarms are ordered by deadline and
   a sequence number; watchers fire once. *)
module Alarms = Map.Make (struct
  type t = int * int
  let compare (a,b) (c,d) = if a <> c then Int.compare a c else Int.compare b d
end)

let lock = Mutex.create ()
let alarms = ref Alarms.empty
let sequence = ref 0
let readers : (Unix.file_descr * (unit -> unit)) list ref = ref []
let writers : (Unix.file_descr * (unit -> unit)) list ref = ref []
(* The pipe that wakes the loop exists before the loop does. *)
let wake : (Unix.file_descr * Unix.file_descr) option Atomic.t = Atomic.make None
let starting = Mutex.create ()

let poke () = match Atomic.get wake with
  | Some (_,w) -> (try ignore (Unix.single_write w (Bytes.make 1 'x') 0 1) with Unix.Unix_error _ -> ())
  | None -> ()

let run_loop r () =
  Unix.set_nonblock r;
  let scratch = Bytes.create 64 in
  while true do
    let timeout,rd,wr = Mutex.protect lock (fun () ->
      let timeout = match Alarms.min_binding_opt !alarms with
        | Some ((deadline,_),_) -> max 0. (float_of_int (deadline - Ir_os.mono_nanos ()) /. 1e9)
        | None -> -1. in
      timeout,!readers,!writers) in
    let rd,wr,_ =
      (* A cancelled UDP watch may own the last reference to its socket.
         Keep both snapshots alive until select has released the fds. *)
      try
        let result = Unix.select (r :: List.map fst rd) (List.map fst wr) [] timeout in
        ignore (Sys.opaque_identity rd);
        ignore (Sys.opaque_identity wr);
        result
      with Unix.Unix_error (Unix.EINTR,_,_) -> [],[],[] in
    if List.mem r rd then
      (try while Unix.read r scratch 0 64 > 0 do () done with Unix.Unix_error _ -> ());
    let due = Mutex.protect lock (fun () ->
      let now = Ir_os.mono_nanos () in
      let due,later = Alarms.partition (fun (d,_) _ -> d <= now) !alarms in
      alarms := later;
      let take ready watchers =
        let fire,keep = List.partition (fun (fd,_) -> List.mem fd ready) !watchers in
        watchers := keep; List.map snd fire in
      List.map snd (Alarms.bindings due) @ take rd readers @ take wr writers) in
    List.iter (fun f -> f ()) due
  done

let start () =
  if Atomic.get wake = None then
    Mutex.protect starting (fun () ->
      if Atomic.get wake = None then begin
        let r,w = Unix.pipe ~cloexec:true () in
        Atomic.set wake (Some (r,w));
        (* A write to a closed peer reports EPIPE instead of ending the
           process, as in Lean's runtime. *)
        Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
        ignore ((Domain.spawn [@alert "-do_not_spawn_domains"]) (run_loop r))
      end)

(* Give the callback the same key the caller uses to disarm it. *)
let at ms f =
  start ();
  let key = Mutex.protect lock (fun () ->
    incr sequence;
    let key = (Ir_os.mono_nanos () + ms * 1_000_000,!sequence) in
    alarms := Alarms.add key (fun () -> f key) !alarms; key) in
  poke (); key
let disarm key = Mutex.protect lock (fun () -> alarms := Alarms.remove key !alarms)

(* Timers. A timer is initial, running or finished; [promise] is what
   the last call to next returned, unless the timer dropped it. *)
type phase = Initial | Running | Finished
type timer = {
  ms : int;
  repeating : bool;
  mutable phase : phase;
  mutable promise : Ir_task.promise option;
  mutable alarm : (int * int) option;
}
type foreign += Timer of timer

let timers = Mutex.create ()
let resolved = Ir_task.(fun p -> fill p.result (Done (of_option (Some unit))))

let rec arm t = t.alarm <- Some (at t.ms (fire t))
and fire t key =
  let p = Mutex.protect timers (fun () ->
    (* The loop removes due alarms before running their callbacks. A
       reset, cancellation or stop in between invalidates this key. *)
    match t.alarm with
    | Some current when current = key ->
        t.alarm <- None;
        if t.repeating then arm t else t.phase <- Finished;
        t.promise
    | _ -> None) in
  Option.iter resolved p

let stop_alarm t = Option.iter disarm t.alarm; t.alarm <- None

(* A repeating timer's first tick, the 0th multiple of its period, is
   resolved by the loop like every other. *)
let next t =
  let fresh () = let p = Ir_task.promise () in t.promise <- Some p; p in
  Mutex.protect timers (fun () ->
    match t.phase,t.repeating,t.promise with
    | Initial,false,_ -> t.phase <- Running; arm t; fresh ()
    | Initial,true,_ ->
        t.phase <- Running;
        let p = fresh () in
        ignore (at 0 (fun _ -> resolved p));
        arm t; p
    | Running,true,Some p when Ir_task.pending p.result -> p
    | Running,_,None | Running,true,_ -> fresh ()
    | Running,false,Some p | Finished,_,Some p -> p
    | Finished,_,None -> Ir_task.promise ())

let reset t = Mutex.protect timers (fun () ->
  if t.phase = Running then (stop_alarm t; arm t))
let stop t = Mutex.protect timers (fun () ->
  if t.phase = Running then (stop_alarm t; t.phase <- Finished; t.promise <- None))
let cancel t = Mutex.protect timers (fun () ->
  if t.phase = Running then begin
    t.promise <- None;
    if not t.repeating then (stop_alarm t; t.phase <- Initial)
  end)

(* TCP sockets. A socket gets its descriptor, nonblocking, when it is
   bound or connected and so knows its address family. Each operation
   that waits registers a one-shot watcher whose callback resolves the
   operation's promise with an Except. *)
external keepalive : Unix.file_descr -> bool -> int -> unit = "leanox_keepalive"

type socket = {
  mutable fd : Unix.file_descr option;
  mutable options : (Unix.file_descr -> unit) list;
  mutable reading : Ir_task.promise option;
  mutable accepting : Ir_task.promise option;
  mutable shut : bool;
}
type foreign += Socket of socket

let socket fd = of_foreign (Socket {fd=Some fd;options=[];reading=None;accepting=None;shut=false})
let watch list fd f =
  start ();
  Mutex.protect lock (fun () -> list := (fd,f) :: !list);
  poke ()
let unwatch list fd = Mutex.protect lock (fun () -> list := List.filter (fun (d,_) -> d <> fd) !list)

let except_error e = obj 0 [|e|]
let except_ok v = obj 1 [|v|]
let failure e = except_error (Ir_os.io_error e)
let settle (p:Ir_task.promise) v = Ir_task.fill p.result (Done (of_option (Some v)))
let dropped (p:Ir_task.promise) = Ir_task.fill p.result (Done unit)
let async f = let p = Ir_task.promise () in f p; of_foreign (Ir_task.Promise p)
let blocked = function Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR -> true | _ -> false

(* Socket addresses: v4 and v6, each an address and a 16-bit port. *)
let inet_addr what family addr =
  let ws = Array.to_list (Ir_os.words what addr) in
  let text = if family = 0 then String.concat "." (List.map string_of_int ws)
    else String.concat ":" (List.map (Printf.sprintf "%x") ws) in
  Unix.inet_addr_of_string text

let to_sockaddr what v =
  if not (is_ctor v && is_ctor (field v 0)) then
    fail "%s: expected a socket address, found a %s" what (kind v);
  let a = field v 0 in
  (* The port is a scalar after the address's one object field. *)
  Unix.ADDR_INET (inet_addr what (tag v) (field a 0),to_int (scalar a 8 Ir.UInt16))

let ip_address a =
  let text = Unix.string_of_inet_addr a in
  let tag,ws = if String.contains text ':' then 1,Option.get (Ir_os.ipv6_of_string text)
    else 0,Option.get (Ir_os.ipv4_of_string text) in
  tag,of_array (Array.map of_int ws)

let of_sockaddr = function
  | Unix.ADDR_INET (a,port) ->
      let tag,ip = ip_address a in
      let scalars = Bytes.create 2 in
      Bytes.set_uint16_le scalars 0 port;
      obj tag [|with_scalars 0 [|ip|] scalars|]
  | Unix.ADDR_UNIX _ -> raise (Unix.Unix_error (Unix.EAFNOSUPPORT,"",""))

let descriptor s = match s.fd with Some fd -> fd | None -> raise (Unix.Unix_error (Unix.ENOTCONN,"",""))
let open_for s addr =
  match s.fd with
  | Some fd -> fd
  | None ->
      let domain = Unix.domain_of_sockaddr addr in
      let fd = Unix.socket ~cloexec:true domain Unix.SOCK_STREAM 0 in
      Unix.set_nonblock fd;
      List.iter (fun f -> f fd) (List.rev s.options);
      s.fd <- Some fd;
      fd
let configure s f = match s.fd with Some fd -> f fd | None -> s.options <- f :: s.options

let connect s addr =
  let addr = to_sockaddr "connect" addr in
  let fd = open_for s addr in
  async (fun p ->
    match Unix.connect fd addr with
    | () -> settle p (except_ok unit)
    | exception Unix.Unix_error ((Unix.EINPROGRESS | Unix.EAGAIN | Unix.EWOULDBLOCK),_,_) ->
        watch writers fd (fun () ->
          settle p (match Unix.getsockopt_error fd with None -> except_ok unit | Some e -> failure e))
    | exception Unix.Unix_error (e,_,_) -> settle p (failure e))

let payload data = String.concat "" (List.map to_bytes (Array.to_list data))

let send s data =
  let data = payload data in
  let fd = descriptor s in
  async (fun p ->
    let n = String.length data in
    let rec go off =
      if off >= n then settle p (except_ok unit)
      else match Unix.write_substring fd data off (n - off) with
        | k -> go (off + k)
        | exception Unix.Unix_error (e,_,_) when blocked e -> watch writers fd (fun () -> go off)
        | exception Unix.Unix_error (e,_,_) -> settle p (failure e) in
    go 0)

(* Wait until fd is readable, then [f] gives the result or None to wait
   again. *)
let when_readable set fd f =
  async (fun p ->
    set (Some p);
    let rec ready () =
      match f () with
      | Some v -> set None; settle p v
      | None -> watch readers fd ready
      | exception Unix.Unix_error (e,_,_) when blocked e -> watch readers fd ready
      | exception Unix.Unix_error (e,_,_) -> set None; settle p (failure e) in
    watch readers fd ready)

let recv s size =
  let fd = descriptor s in
  when_readable (fun p -> s.reading <- p) fd (fun () ->
    let buf = Bytes.create (max 1 (min size (1 lsl 20))) in
    match Unix.read fd buf 0 (Bytes.length buf) with
    | 0 -> Some (except_ok unit)
    | k -> Some (except_ok (of_option (Some (of_bytes (Bytes.sub_string buf 0 k))))))

let accept_now fd =
  let c,_ = Unix.accept ~cloexec:true fd in
  Unix.set_nonblock c;
  socket c

let cancel_wait slot clear fd =
  match slot with
  | Some p -> clear (); unwatch readers fd; dropped p
  | None -> ()

let socket_op name : (context -> value list -> value option) option =
  let io f = Some (fun _ args -> ok (Ir_os.result (fun () -> f args))) in
  let bad () = fail "%s: unexpected arguments" name in
  let sock v = match to_foreign v with
    | Socket s -> s
    | _ -> fail "%s: expected a socket, found a %s" name (kind v) in
  let prefix = "Std.Internal.UV.TCP.Socket." in
  if not (String.starts_with ~prefix name) then None else
  match String.sub name (String.length prefix) (String.length name - String.length prefix) with
  | "new" -> io (fun _ -> of_foreign (Socket {fd=None;options=[];reading=None;accepting=None;shut=false}))
  | "connect" -> io (function [s;a] -> connect (sock s) a | _ -> bad ())
  | "send" -> io (function [s;d] -> send (sock s) (to_array d) | _ -> bad ())
  | "recv?" -> io (function
      | [s;n] -> let n = to_z n in recv (sock s) (if Z.fits_int n then Z.to_int n else max_int)
      | _ -> bad ())
  | "waitReadable" -> io (function
      | [s] -> let s = sock s in
          when_readable (fun p -> s.reading <- p) (descriptor s) (fun () -> Some (except_ok (of_bool true)))
      | _ -> bad ())
  | "cancelRecv" -> io (function
      | [s] -> let s = sock s in
          Option.iter (fun fd -> cancel_wait s.reading (fun () -> s.reading <- None) fd) s.fd; unit
      | _ -> bad ())
  | "bind" -> io (function
      | [s;a] ->
          let addr = to_sockaddr name a in
          let fd = open_for (sock s) addr in
          Unix.setsockopt fd Unix.SO_REUSEADDR true;
          Unix.bind fd addr; unit
      | _ -> bad ())
  | "listen" -> io (function [s;n] -> Unix.listen (descriptor (sock s)) (to_int n); unit | _ -> bad ())
  | "accept" -> io (function
      | [s] -> let s = sock s in let fd = descriptor s in
          when_readable (fun p -> s.accepting <- p) fd (fun () -> Some (except_ok (accept_now fd)))
      | _ -> bad ())
  | "tryAccept" -> io (function
      | [s] ->
          (match accept_now (descriptor (sock s)) with
           | c -> except_ok (of_option (Some c))
           | exception Unix.Unix_error (e,_,_) when blocked e -> except_ok unit
           | exception Unix.Unix_error (e,_,_) -> failure e)
      | _ -> bad ())
  | "waitAcceptable" -> io (function
      | [s] -> let s = sock s in
          when_readable (fun p -> s.accepting <- p) (descriptor s) (fun () -> Some (except_ok unit))
      | _ -> bad ())
  | "cancelAccept" -> io (function
      | [s] -> let s = sock s in
          Option.iter (fun fd -> cancel_wait s.accepting (fun () -> s.accepting <- None) fd) s.fd; unit
      | _ -> bad ())
  | "shutdown" -> io (function
      | [s] -> let s = sock s in
          if s.shut then raise (Unix.Unix_error (Unix.EALREADY,"",""));
          s.shut <- true;
          let fd = descriptor s in
          async (fun p -> settle p (match Unix.shutdown fd Unix.SHUTDOWN_SEND with
            | () -> except_ok unit | exception Unix.Unix_error (e,_,_) -> failure e))
      | _ -> bad ())
  | "getPeerName" -> io (function [s] -> of_sockaddr (Unix.getpeername (descriptor (sock s))) | _ -> bad ())
  | "getSockName" -> io (function [s] -> of_sockaddr (Unix.getsockname (descriptor (sock s))) | _ -> bad ())
  | "noDelay" -> io (function
      | [s] -> configure (sock s) (fun fd -> Unix.setsockopt fd Unix.TCP_NODELAY true); unit | _ -> bad ())
  | "keepAlive" -> io (function
      | [s;on;d] ->
          let on = to_bool on and d = to_int d in
          configure (sock s) (fun fd -> keepalive fd on d); unit
      | _ -> bad ())
  | _ -> None

let resolve name : (context -> value list -> value option) option =
  let timer = function
    | [t] -> (match to_foreign t with Timer t -> t | _ -> fail "%s: expected a timer" name)
    | _ -> fail "%s: expected a timer" name in
  let io f = Some (fun _ args -> ok (Ir_os.result (fun () -> f args))) in
  match name with
  | "Std.Internal.UV.Timer.mk" -> io (function
      | [ms;r] ->
          of_foreign (Timer {ms=to_int ms;repeating=to_bool r;phase=Initial;promise=None;alarm=None})
      | _ -> fail "%s: unexpected arguments" name)
  | "Std.Internal.UV.Timer.next" -> io (fun a -> of_foreign (Ir_task.Promise (next (timer a))))
  | "Std.Internal.UV.Timer.reset" -> io (fun a -> reset (timer a); unit)
  | "Std.Internal.UV.Timer.stop" -> io (fun a -> stop (timer a); unit)
  | "Std.Internal.UV.Timer.cancel" -> io (fun a -> cancel (timer a); unit)
  | _ -> socket_op name

