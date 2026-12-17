(* TCP, UDP and the resolver use the same asynchronous request,
   read slot and Lean socket representations. *)
open Ir_value

let except_error e = obj 0 [|e|]
let except_ok v = obj 1 [|v|]
let failure e = except_error (Ir_os.io_error e)

let alive = Ir_loop.alive

(* A request stays active through retries. Completion, cancellation and
   failed submission each retire the request before waking any waiters. *)
let complete (p:Ir_task.promise) result =
  Ir_loop.deactivate ();
  Ir_task.fill p.result result

let settle p v = complete p (Done (of_option (Some v)))

let async f =
  let p = Ir_task.owned_promise () in
  Ir_loop.activate ();
  (try f p with e -> Ir_loop.deactivate (); raise e);
  of_foreign (Ir_task.Promise p)

let blocked = function Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR -> true | _ -> false

(* One pending read per descriptor. A callback detached by select can
   outlive cancellation. It holds the socket but only a ticket for the
   operation, so it can neither keep a released promise alive nor consume
   data for a later read. Registration and cancellation hold the slot lock. *)
module Read = struct
  type kind = Receive | Accept
  type request = {
    kind : kind;
    ticket : unit ref;
    fd : Unix.file_descr;
    promise : Ir_task.promise;
  }
  type t = { lock : Mutex.t; mutable current : request option }
  let create () = {lock=Mutex.create ();current=None}
  let protect t f = Mutex.protect t.lock f

  let start t ~owner kind fd read =
    if Option.is_some t.current then raise (Unix.Unix_error (Unix.EALREADY,"",""));
    let ticket = ref () in
    let rec ready () =
      let result = protect t (fun () ->
        match t.current with
        | Some r when r.ticket == ticket ->
            let finish v = t.current <- None; Some (r.promise,v) in
            (match read fd with
             | v -> finish (except_ok v)
             | exception Unix.Unix_error (e,_,_) when blocked e ->
                 Ir_loop.watch_read fd ready; None
             | exception Unix.Unix_error (e,_,_) -> finish (failure e))
        | _ -> None) in
      ignore (Sys.opaque_identity owner);
      Option.iter (fun (p,v) -> settle p v) result in
    async (fun promise ->
      Ir_loop.watch_read fd ready;
      t.current <- Some {kind;ticket;fd;promise})

  (* Fail the pending read, if any, with [e]. *)
  let fail t e =
    match t.current with
    | Some r ->
        t.current <- None;
        Ir_loop.cancel_read r.fd;
        settle r.promise (failure e)
    | None -> ()

  let cancel t kind =
    match t.current with
    | Some r when r.kind = kind ->
        t.current <- None;
        Ir_loop.cancel_read r.fd;
        Ir_loop.deactivate ();
        Ir_task.release r.promise
    | _ -> ()
end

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

let of_ip a =
  let tag,addr = ip_address a in
  obj tag [|addr|]

let of_sockaddr = function
  | Unix.ADDR_INET (a,port) ->
      let tag,ip = ip_address a in
      let scalars = Bytes.create 2 in
      Bytes.set_uint16_le scalars 0 port;
      obj tag [|with_scalars 0 [|ip|] scalars|]
  | Unix.ADDR_UNIX _ -> raise (Unix.Unix_error (Unix.EAFNOSUPPORT,"",""))

let payload data = String.concat "" (List.map to_bytes (Array.to_list data))
