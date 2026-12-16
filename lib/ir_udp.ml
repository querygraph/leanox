(* A datagram is one operation even if Lean supplied multiple buffers.
   The socket lock serializes cancellation and the nonblocking read,
   including callbacks the event loop has already taken off its queue. *)
open Ir_value
module Socket_io = Ir_async

type option_kind = Ttl | Multicast_ttl | Multicast_loop
external sendto : Unix.file_descr -> string -> Unix.sockaddr option -> unit = "leanox_udp_send"
external receive : Unix.file_descr -> bytes -> int * Unix.sockaddr = "leanox_udp_recv"
external configure : Unix.file_descr -> bool -> option_kind -> int -> unit = "leanox_udp_option"
external interface : Unix.file_descr -> Unix.inet_addr -> unit = "leanox_udp_interface"
external membership : Unix.file_descr -> Unix.inet_addr -> Unix.inet_addr option -> bool -> unit
  = "leanox_udp_membership"

type socket = {
  lock : Mutex.t;
  mutable fd : Unix.file_descr option;
  mutable connected : bool;
  mutable reading : Ir_task.promise option;
}
type foreign += Datagram of socket

let create () =
  let s = {lock=Mutex.create ();fd=None;connected=false;reading=None} in
  Gc.finalise (fun s -> Option.iter (fun fd ->
    try Unix.close fd with Unix.Unix_error _ -> ()) s.fd) s;
  of_foreign (Datagram s)

let error e = raise (Unix.Unix_error (e,"udp",""))
let descriptor s = match s.fd with Some fd -> fd | None -> error Unix.EBADF
let open_for s addr = match s.fd with
  | Some fd -> fd
  | None ->
      let fd = Unix.socket ~cloexec:true (Unix.domain_of_sockaddr addr) Unix.SOCK_DGRAM 0 in
      (try Unix.set_nonblock fd with e -> Unix.close fd; raise e);
      s.fd <- Some fd;
      fd

let bound s addr = match s.fd with
  | Some fd -> fd
  | None ->
      let fd = open_for s addr in
      Unix.bind fd addr;
      fd

let any = Unix.ADDR_INET (Unix.inet_addr_any,0)

(* libuv uses SO_REUSEPORT on BSD sockets, SO_REUSEADDR on Linux. *)
let reuse = if Ir_os.on "linux" then Unix.SO_REUSEADDR else Unix.SO_REUSEPORT

let send s data dest =
  (match dest,s.connected with
    | None,false -> error Unix.EDESTADDRREQ
    | Some _,true -> error Unix.EISCONN
    | None,true -> ()
    | Some addr,false -> ignore (open_for s addr));
  let data = Socket_io.payload (to_array data) in
  Socket_io.async (fun p ->
    (* A queued retry owns the socket until its datagram is sent. *)
    let rec write () =
      let fd = descriptor s in
      match sendto fd data dest with
      | () -> Socket_io.settle p (Socket_io.except_ok unit)
      | exception Unix.Unix_error (e,_,_) when Socket_io.blocked e -> Ir_loop.watch_write fd write
      | exception Unix.Unix_error (e,_,_) -> Socket_io.settle p (Socket_io.failure e) in
    write ())

let read s f =
  if Option.is_some s.reading then error Unix.EALREADY;
  let fd = bound s any in
  Socket_io.async (fun p ->
    let rec ready () =
      let result = Mutex.protect s.lock (fun () ->
        match s.reading with
        | Some current when current == p ->
            let finish v = s.reading <- None; Some v in
            (match f fd with
             | v -> finish (Socket_io.except_ok v)
             | exception Unix.Unix_error (e,_,_) when Socket_io.blocked e ->
                 Ir_loop.watch_read fd ready; None
             | exception Unix.Unix_error (e,_,_) -> finish (Socket_io.failure e))
        | _ -> None) in
      Option.iter (Socket_io.settle p) result in
    s.reading <- Some p;
    Ir_loop.watch_read fd ready)

let recv size fd =
  (* The UDP length field is 16 bits. MSG_TRUNC reports any discarded suffix. *)
  let buf = Bytes.create (Z.to_int (Z.min (to_z size) (Z.of_int 65535))) in
  let n,src = receive fd buf in
  obj 0 [|of_bytes (Bytes.sub_string buf 0 n); Ir_os.some (Socket_io.of_sockaddr src)|]

let cancel s =
  if Option.is_some s.reading then begin
    s.reading <- None;
    Ir_loop.cancel_read (descriptor s)
  end;
  unit

let ipv6 fd = Unix.domain_of_sockaddr (Unix.getsockname fd) = Unix.PF_INET6

let check_family fd addr =
  if ipv6 fd <> (tag addr = 1) then error Unix.EINVAL

let set s kind n =
  if n < 0 || n > 255 || (kind = Ttl && n = 0) then error Unix.EINVAL;
  let fd = descriptor s in
  configure fd (ipv6 fd) kind n;
  unit

let resolve name : (context -> value list -> value option) option =
  let prefix = "Std.Internal.UV.UDP.Socket." in
  if not (String.starts_with ~prefix name) then None else
  let bad () = fail "%s: unexpected arguments" name in
  let addr = Socket_io.to_sockaddr name in
  let ip v = Socket_io.inet_addr name (tag v) (field v 0) in
  let method_ f = Some (fun _ -> function
    | v::args -> (match to_foreign v with
        | Datagram s ->
            let result = Ir_os.result (fun () -> Mutex.protect s.lock (fun () -> f s args)) in
            ignore (Sys.opaque_identity s);
            Some result
        | _ -> bad ())
    | [] -> bad ()) in
  let zero f = method_ (fun s -> function [] -> f s | _ -> bad ()) in
  let one f = method_ (fun s -> function [v] -> f s v | _ -> bad ()) in
  match String.sub name (String.length prefix) (String.length name - String.length prefix) with
  | "new" -> Some (fun _ _ -> Some (Ir_os.result create))
  | "bind" -> one (fun s a ->
      let a = addr a in
      let fd = open_for s a in
      Unix.setsockopt fd reuse true;
      Unix.bind fd a; unit)
  | "connect" -> one (fun s a ->
      if s.connected then error Unix.EISCONN;
      let a = addr a in Unix.connect (open_for s a) a; s.connected <- true; unit)
  | "getSockName" -> zero (fun s -> Socket_io.of_sockaddr (Unix.getsockname (descriptor s)))
  | "getPeerName" -> zero (fun s -> Socket_io.of_sockaddr (Unix.getpeername (descriptor s)))
  | "send" -> method_ (fun s -> function
      | [data;dest] -> send s data (Option.map addr (to_option dest))
      | _ -> bad ())
  | "recv" -> one (fun s size -> read s (recv size))
  | "waitReadable" -> zero (fun s -> read s (fun _ -> unit))
  | "cancelRecv" -> zero cancel
  | "setBroadcast" -> one (fun s v -> Unix.setsockopt (descriptor s) Unix.SO_BROADCAST (to_bool v); unit)
  | "setTTL" -> one (fun s v -> set s Ttl (to_int v))
  | "setMulticastTTL" -> one (fun s v -> set s Multicast_ttl (to_int v))
  | "setMulticastLoop" -> one (fun s v -> set s Multicast_loop (to_int v))
  | "setMulticastInterface" -> one (fun s v ->
      let fd = descriptor s in
      check_family fd v;
      interface fd (ip v); unit)
  | "setMembership" -> method_ (fun s -> function
      | [group;iface;join] ->
          let join = match to_int join with 0 -> false | 1 -> true | _ -> error Unix.EINVAL in
          let iface = to_option iface in
          Option.iter (fun a -> if tag a <> tag group then error Unix.EINVAL) iface;
          let local = if tag group = 0 then any else Unix.ADDR_INET (Unix.inet6_addr_any,0) in
          let fd = bound s local in
          check_family fd group;
          membership fd (ip group) (Option.map ip iface) join;
          unit
      | _ -> bad ())
  | _ -> None
