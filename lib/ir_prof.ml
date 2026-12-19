(* Where compiled code spends its time, by Lean function (numbered as
   Ir_symbol numbers names), for deciding
   what is worth translating by hand. Only a runner generated with
   LEANOX_AOT_PROFILE=1 calls it: each compiled function pushes its
   number on its domain's shadow stack on entry and pops it at each
   return and before each tail call, so a tail-called function replaces
   its caller as in Lean. A sampler domain reads every stack each
   millisecond. A function on top is charged self time for everything
   below it that is not compiled Lean (runtime helpers, the collector,
   the interpreter); every function on the stack is charged inclusive
   time once.

   The stacks are written by their own domain and read racily by the
   sampler: a sample may be torn, which only blurs it. Lean's own errors are
   values; an OCaml exception (a runtime failure) that unwinds compiled
   frames leaves their entries on the stack, overcharging them. Frames deeper than
   [capacity] are counted but not recorded. *)

let capacity = 1 lsl 16

(* [blocked]: the domain waits in the system (Ir_task.block), so its
   samples are idle, not charged to the frames below. *)
type stack = { ids : int array; mutable depth : int; mutable blocked : bool }

let stacks : stack list Atomic.t = Atomic.make []
let rec add s = let l = Atomic.get stacks in
  if not (Atomic.compare_and_set stacks l (s :: l)) then add s

let key = Domain.DLS.new_key (fun () ->
  let s = {ids = Array.make capacity (-1); depth = 0; blocked = false} in add s; s)

(* Entry: the depth to return to. *)
let[@inline never] enter id =
  let s = Domain.DLS.get key in
  let d = s.depth in
  if d < capacity then s.ids.(d) <- id;
  s.depth <- d + 1;
  d
let[@inline never] leave d = (Domain.DLS.get key).depth <- d

let running = Atomic.make false

(* A pool job is a fiber: when it awaits, its worker runs other jobs.
   Its frames leave the domain's stack and come back when it resumes, on
   the same worker. Free when not profiling. *)
let suspend () =
  if not (Atomic.get running) then Fun.id else begin
    let s = Domain.DLS.get key in
    let d = s.depth in
    let saved = Array.sub s.ids 0 (min d capacity) in
    s.depth <- 0;
    fun () ->
      let s = Domain.DLS.get key in
      Array.blit saved 0 s.ids 0 (Array.length saved);
      s.depth <- d
  end

let blocked f =
  if not (Atomic.get running) then f () else begin
    let s = Domain.DLS.get key in
    s.blocked <- true;
    Fun.protect ~finally:(fun () -> s.blocked <- false) f
  end

let self = Hashtbl.create 4096 and incl = Hashtbl.create 4096
let samples = ref 0 and outside = ref 0
let bump t k = Hashtbl.replace t k (1 + Option.value ~default:0 (Hashtbl.find_opt t k))

let sample () =
  List.iter (fun s ->
    let d = min s.depth capacity in
    if d = 0 || s.blocked then incr outside else begin
      incr samples;
      bump self s.ids.(d - 1);
      let seen = Hashtbl.create 16 in
      for i = 0 to d - 1 do
        let id = s.ids.(i) in
        if not (Hashtbl.mem seen id) then (Hashtbl.replace seen id (); bump incl id)
      done
    end) (Atomic.get stacks)

let report () =
  let total = max 1 !samples in
  let rank t = List.sort (fun (_,a) (_,b) -> compare b a) (List.of_seq (Hashtbl.to_seq t)) in
  let name = Ir_symbol.name in
  let show title t =
    Printf.eprintf "-- %s (of %d samples in compiled code; %d idle, blocked or outside)\n" title !samples !outside;
    List.iteri (fun i (id,n) -> if i < 1000 then
      Printf.eprintf "%6d %5.1f%%  %s\n" n (100. *. float n /. float total) (name id)) (rank t) in
  show "self, with the runtime it calls" self;
  show "inclusive" incl

let start () =
  if not (Atomic.exchange running true) then begin
    let stop = Atomic.make false in
    let sampler = (Domain.spawn [@alert "-do_not_spawn_domains"]) (fun () ->
      while not (Atomic.get stop) do Unix.sleepf 0.001; sample () done) in
    at_exit (fun () -> Atomic.set stop true; Domain.join sampler; report ())
  end
