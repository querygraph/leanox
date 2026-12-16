(* A resolver call can block in libc. Keep both the event loop and
   the Lean task pool free. As in libuv, four workers service a FIFO
   of requests. Start them only as concurrent demand grows. *)
[@@@alert "-unsafe_multidomain"]
open Ir_value

let lock = Mutex.create ()
let ready = Condition.create ()
let pending : (unit -> unit) Queue.t = Queue.create ()
let workers = ref 0
let busy = ref 0

let worker () =
  while true do
    let run = Mutex.protect lock (fun () ->
      while Queue.is_empty pending do Condition.wait ready lock done;
      incr busy;
      Queue.pop pending) in
    run ();
    Mutex.protect lock (fun () -> decr busy)
  done

let submit job = Mutex.protect lock (fun () ->
  if !workers < 4 && !busy + Queue.length pending >= !workers then begin
    ignore ((Domain.spawn [@alert "-do_not_spawn_domains"]) worker);
    incr workers
  end;
  Queue.push job pending;
  Condition.signal ready)

(* Keep the promise alive until completion. A Unix error is a Lean
   Except.error, while a host failure must also wake the owning call. *)
let request f =
  Ir_async.async (fun p -> submit (fun () ->
    match f () with
    | v -> Ir_async.settle p (Ir_async.except_ok v)
    | exception Unix.Unix_error (e,_,_) -> Ir_async.settle p (Ir_async.failure e)
    | exception exn ->
        ignore (Ir_task_call.failed p.result.call exn);
        Ir_task.fill p.result (Failed exn)))

external addresses : string -> string -> int -> Unix.inet_addr array = "leanox_getaddrinfo"
external names : Unix.sockaddr -> string * string = "leanox_getnameinfo"

let ip a =
  let tag,addr = Ir_async.ip_address a in
  obj tag [|addr|]

let resolve name : (context -> value list -> value option) option =
  let io f = Some (fun _ args -> Some (Ir_os.result (fun () -> f args))) in
  let bad () = fail "%s: unexpected arguments" name in
  match name with
  | "Std.Internal.UV.DNS.getAddrInfo" -> io (function
      | [host;service;family] ->
          let h = to_string host and s = to_string service and family = to_int family in
          if h = "" then raise (Unix.Unix_error (Unix.EINVAL,name,""));
          request (fun () -> of_array (Array.map ip (addresses h s family)))
      | _ -> bad ())
  | "Std.Internal.UV.DNS.getNameInfo" -> io (function
      | [addr] ->
          let addr = Ir_async.to_sockaddr name addr in
          request (fun () ->
            let host,service = names addr in
            obj 0 [|of_string host; of_string service|])
      | _ -> bad ())
  | "Std.Internal.UV.System.random" -> io (function
      | [size] ->
          let n = to_uint64 size in
          if Int64.unsigned_compare n 0x7fff_ffffL > 0 then
            raise (Unix.Unix_error (Unix.E2BIG,name,""));
          request (fun () -> of_bytes (Ir_os.random_bytes (Int64.to_int n)))
      | _ -> bad ())
  | _ -> None
