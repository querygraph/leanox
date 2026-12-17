(* Keep the owner reachable through the last operation on its descriptor.
   A queued callback holds the socket, including during a canceled poll. *)
type t
external own : Unix.file_descr -> t = "leanox_socket_own"
external fd : t -> Unix.file_descr = "leanox_socket_fd" [@@noalloc]
external listening : t -> unit = "leanox_socket_listening" [@@noalloc]
external close_now : t -> unit = "leanox_socket_close" [@@noalloc]

(* Close on the event loop domain, after any poll that may still hold the
   descriptor; the caller has already withdrawn its watchers. *)
let close socket = ignore (Ir_loop.at (Ir_loop.now ()) (fun _ -> close_now socket))

let create fd setup =
  match Unix.set_nonblock fd; setup fd; own fd with
  | socket -> socket
  | exception e -> Unix.close fd; raise e

let open_for kind addr setup =
  create (Unix.socket ~cloexec:true (Unix.domain_of_sockaddr addr) kind 0) setup

let listen socket backlog =
  Unix.listen (fd socket) backlog;
  listening socket
