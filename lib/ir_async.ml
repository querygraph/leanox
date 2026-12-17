[@@@alert "-unsafe_multidomain"]
open Ir_value

let ok = Option.some

include Ir_socket_io

external keepalive : Unix.file_descr -> bool -> int -> unit = "leanox_keepalive"

type socket = {
  mutable fd : Ir_socket.t option;
  mutable options : (Unix.file_descr -> unit) list;
  reading : Read.t;
  mutable shut : bool;
  (* Set once by close; every later operation fails. *)
  mutable closed : bool;
}
type foreign += Socket of socket

let socket fd =
  let s = {fd;options=[];reading=Read.create ();shut=false;closed=false} in
  of_foreign (Socket s)

let closed () = raise (Unix.Unix_error (Unix.EBADF,"",""))

let owner s = match s.fd with
  | _ when s.closed -> closed ()
  | Some socket -> socket
  | None -> raise (Unix.Unix_error (Unix.ENOTCONN,"",""))

let descriptor s = Ir_socket.fd (owner s)
let open_for s addr = Read.protect s.reading (fun () -> match s.fd with
  | _ when s.closed -> closed ()
  | Some socket -> Ir_socket.fd socket
  | None ->
      let setup fd = List.iter (fun f -> f fd) (List.rev s.options) in
      let socket = Ir_socket.open_for Unix.SOCK_STREAM addr setup in
      s.fd <- Some socket;
      Ir_socket.fd socket)

let configure s f = Read.protect s.reading (fun () -> match s.fd with
  | _ when s.closed -> closed ()
  | Some socket -> f (Ir_socket.fd socket)
  | None -> s.options <- f :: s.options)

let listen s backlog =
  Read.protect s.reading (fun () -> Ir_socket.listen (owner s) backlog);
  unit

let connect s addr =
  let addr = to_sockaddr "connect" addr in
  let fd = open_for s addr in
  async (fun p ->
    match Unix.connect fd addr with
    | () -> settle p (except_ok unit)
    | exception Unix.Unix_error ((Unix.EINPROGRESS | Unix.EAGAIN | Unix.EWOULDBLOCK),_,_) ->
        Ir_loop.watch_write fd (fun () ->
          settle p (if s.closed then failure Unix.EBADF else
            match Unix.getsockopt_error fd with None -> except_ok unit | Some e -> failure e);
          ignore (Sys.opaque_identity s))
    | exception Unix.Unix_error (e,_,_) -> settle p (failure e))

let send s data =
  let data = payload data in
  let fd = descriptor s in
  async (fun p ->
    let n = String.length data in
    let rec go off =
      if off >= n then settle p (except_ok unit)
      else if s.closed then settle p (failure Unix.EBADF)
      else match Unix.write_substring fd data off (n - off) with
        | k -> go (off + k)
        | exception Unix.Unix_error (e,_,_) when blocked e ->
            Ir_loop.watch_write fd (fun () -> go off; ignore (Sys.opaque_identity s))
        | exception Unix.Unix_error (e,_,_) -> settle p (failure e) in
    go 0)

let when_readable s kind f =
  Read.protect s.reading (fun () -> Read.start s.reading ~owner:s kind (descriptor s) f)

let cancel s kind =
  Read.protect s.reading (fun () -> Read.cancel s.reading kind);
  unit

let recv s size =
  when_readable s Receive (fun fd ->
    let buf = Bytes.create (max 1 (min size (1 lsl 20))) in
    match Unix.read fd buf 0 (Bytes.length buf) with
    | 0 -> unit
    | k -> of_option (Some (of_bytes (Bytes.sub_string buf 0 k))))

(* Std.Internal.UV.TCP.Socket.close (Lean 4.37): a pending read or
   accept fails, pending writes fail, later operations fail, and a second
   close does nothing. The descriptor closes on the event loop domain. *)
let close s =
  let pending = Read.protect s.reading (fun () ->
    if s.closed then [] else begin
      s.closed <- true;
      Read.fail s.reading Unix.EBADF;
      match s.fd with
      | None -> []
      | Some socket ->
          let writes = Ir_loop.take_writes (Ir_socket.fd socket) in
          Ir_socket.close socket;
          writes
    end) in
  List.iter (fun fire -> fire ()) pending;
  unit

let accept_now fd =
  let c,_ = Unix.accept ~cloexec:true fd in
  socket (Some (Ir_socket.create c ignore))

let socket_op name : (context -> value list -> value option) option =
  let io f = Some (fun _ args ->
    let result = Ir_os.result (fun () -> f args) in
    (* Keep the descriptor owner live through synchronous syscalls too. *)
    ignore (Sys.opaque_identity args);
    ok result) in
  let bad () = fail "%s: unexpected arguments" name in
  let sock v = match to_foreign v with
    | Socket s -> s
    | _ -> fail "%s: expected a socket, found a %s" name (kind v) in
  let prefix = "Std.Internal.UV.TCP.Socket." in
  if not (String.starts_with ~prefix name) then None else
  match String.sub name (String.length prefix) (String.length name - String.length prefix) with
  | "new" -> io (fun _ -> socket None)
  | "connect" -> io (function [s;a] -> connect (sock s) a | _ -> bad ())
  | "send" -> io (function [s;d] -> send (sock s) (to_array d) | _ -> bad ())
  | "recv?" -> io (function
      | [s;n] -> let n = to_z n in recv (sock s) (if Z.fits_int n then Z.to_int n else max_int)
      | _ -> bad ())
  | "waitReadable" -> io (function
      | [s] -> when_readable (sock s) Receive (fun _ -> of_bool true)
      | _ -> bad ())
  | "cancelRecv" -> io (function
      | [s] -> cancel (sock s) Receive
      | _ -> bad ())
  | "bind" -> io (function
      | [s;a] ->
          let addr = to_sockaddr name a in
          let fd = open_for (sock s) addr in
          Unix.setsockopt fd Unix.SO_REUSEADDR true;
          Unix.bind fd addr; unit
      | _ -> bad ())
  | "listen" -> io (function [s;n] -> listen (sock s) (to_int n) | _ -> bad ())
  | "accept" -> io (function
      | [s] -> when_readable (sock s) Accept accept_now
      | _ -> bad ())
  | "tryAccept" -> io (function
      | [s] ->
          (match accept_now (descriptor (sock s)) with
           | c -> except_ok (of_option (Some c))
           | exception Unix.Unix_error (e,_,_) when blocked e -> except_ok unit
           | exception Unix.Unix_error (e,_,_) -> failure e)
      | _ -> bad ())
  | "waitAcceptable" -> io (function
      | [s] -> when_readable (sock s) Accept (fun _ -> unit)
      | _ -> bad ())
  | "cancelAccept" -> io (function
      | [s] -> cancel (sock s) Accept
      | _ -> bad ())
  | "shutdown" -> io (function
      | [s] -> let s = sock s in
          if s.shut then raise (Unix.Unix_error (Unix.EALREADY,"",""));
          s.shut <- true;
          let fd = descriptor s in
          async (fun p -> settle p (match Unix.shutdown fd Unix.SHUTDOWN_SEND with
            | () -> except_ok unit | exception Unix.Unix_error (e,_,_) -> failure e))
      | _ -> bad ())
  | "close" -> io (function [s] -> close (sock s) | _ -> bad ())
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

let resolve = function
  | "Std.Internal.UV.Loop.alive" when Sys.unix ->
      Some (fun _ _ -> ok (of_bool (alive ())))
  | "Std.Internal.UV.Loop.configure" when Sys.unix ->
      Some (fun _ -> function
        | [opts] -> ok (Ir_os.result (fun () ->
            Ir_loop.configure ~measure:(u8_of opts 0 <> 0) ~block_sigprof:(u8_of opts 1 <> 0);
            unit))
        | _ -> None)
  | name ->
      match Ir_timer.resolve name with
      | Some _ as op -> op
      | None -> socket_op name
