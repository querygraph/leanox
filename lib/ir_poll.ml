(* Lean 4.36 enables libuv options cumulatively. Configuration can come
   from any domain, but only the event domain polls and adds idle time. *)
type options = { measure : bool; block_sigprof : bool }
type t = { options : options Atomic.t; idle : Z.t Atomic.t }

let create () =
  {options=Atomic.make {measure=false;block_sigprof=false};idle=Atomic.make Z.zero}

let rec enable t ~measure ~block_sigprof =
  let old = Atomic.get t.options in
  let next = {measure=old.measure || measure;
              block_sigprof=old.block_sigprof || block_sigprof} in
  if old = next then false
  else if Atomic.compare_and_set t.options old next then true
  else enable t ~measure ~block_sigprof

let idle_ns t = Atomic.get t.idle

let timed t (poll @ local) =
  let start = Ir_os.mono_nanos () in
  Fun.protect poll ~finally:(fun () ->
    let elapsed = Ir_os.mono_nanos () - start in
    Atomic.set t.idle (Z.add (idle_ns t) (Z.of_int elapsed)))

let masked (poll @ local) =
  let previous = Unix.sigprocmask Unix.SIG_BLOCK [Sys.sigprof] in
  Fun.protect poll ~finally:(fun () ->
    ignore (Unix.sigprocmask Unix.SIG_SETMASK previous))

let wait t (poll @ local) =
  let opts = Atomic.get t.options in
  let wait () = if opts.measure then timed t poll else poll () in
  if opts.block_sigprof then (masked wait [@nontail]) else (wait () [@nontail])

external poll_ready : Unix.file_descr list @ local -> Unix.file_descr list @ local ->
  int -> Unix.file_descr list * Unix.file_descr list * Unix.file_descr list = "leanox_poll"

(* Keep select's submillisecond waits on its supported descriptor range.
   On Unix it reports EINVAL for descriptors outside fd_set. The loop
   caps finite waits at one day, which fits the poll timeout in ms. *)
let poll (reads @ local) (writes @ local) timeout =
  match Unix.select reads writes [] timeout with
  | result -> result
  | exception Unix.Unix_error (Unix.EINVAL,_,_) ->
      let ms = if timeout < 0. then -1 else int_of_float (ceil (timeout *. 1000.)) in
      poll_ready reads writes ms

(* Construct a callback only for configured waits. Options can only be
   enabled, so a concurrent update may add work but cannot remove it. *)
let[@inline] select t (reads @ local) (writes @ local) timeout =
  let opts = Atomic.get t.options in
  if opts.measure || opts.block_sigprof then
    (wait t (fun () -> poll reads writes timeout) [@nontail])
  else poll reads writes timeout
