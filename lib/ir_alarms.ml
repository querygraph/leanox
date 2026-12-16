(* Each scheduling domain owns a heap. An alarm keeps its original
   queue across resets, including those issued by a different domain.
   Only nonempty queues appear in the poller's snapshot. *)
[@@@alert "-unsafe_multidomain"]

type alarm = {
  queue : queue;
  deadline : Z.t;
  order : Z.t;
  fire : alarm -> unit;
  mutable slot : int;
}

and queue = { lock : Mutex.t; heap : alarm Dynarray.t }

type t = {
  local : queue Domain.DLS.key;
  active : queue list Atomic.t;
  sequence : Z.t Atomic.t;
}

let create () =
  let local = Domain.DLS.new_key (fun () -> {lock=Mutex.create ();heap=Dynarray.create ()}) in
  {local;active=Atomic.make [];sequence=Atomic.make_contended Z.zero}

let deadline a = a.deadline
let fire a = a.fire a

let compare a b =
  let c = Z.compare a.deadline b.deadline in
  if c = 0 then Z.compare a.order b.order else c

let before a b = compare a b < 0

let top q = if Dynarray.is_empty q.heap then None else Some (Dynarray.get q.heap 0)

let put heap i a =
  a.slot <- i;
  Dynarray.set heap i a

(* Move the hole rather than swapping two alarms at every level. *)
let rec rise heap i a =
  if i = 0 then put heap i a else
  let j = (i-1)/2 in
  let parent = Dynarray.get heap j in
  if before a parent then (put heap i parent; rise heap j a)
  else put heap i a

let rec sink heap i a =
  let n = Dynarray.length heap in
  let left = 2*i+1 in
  if left >= n then put heap i a else
  let j =
    if left+1 < n && before (Dynarray.get heap (left+1)) (Dynarray.get heap left)
    then left+1 else left in
  let child = Dynarray.get heap j in
  if before child a then (put heap i child; sink heap j a)
  else put heap i a

let replace heap old a =
  let i = old.slot in
  old.slot <- -1;
  if before a old then rise heap i a else sink heap i a

let unlink q a =
  if a.slot >= 0 then begin
    let last = Dynarray.pop_last q.heap in
    if last == a then a.slot <- -1 else replace q.heap a last;
    (* Release large backing arrays after bursts. *)
    if Dynarray.is_empty q.heap && Dynarray.capacity q.heap > 64 then Dynarray.reset q.heap
  end

(* Only empty/nonempty transitions publish a new list. The event
   domain takes a snapshot and locks one heap at a time. *)
let rec update cell f =
  let old = Atomic.get cell in
  let next = f old in
  if Atomic.compare_and_set cell old next then next else update cell f

let modify t q f = Mutex.protect q.lock (fun () ->
  let empty = Dynarray.is_empty q.heap in
  let result = f () in
  if empty <> Dynarray.is_empty q.heap then
    ignore (update t.active (fun qs ->
      if empty then q::qs else List.filter (fun other -> other != q) qs));
  result)

let schedule t ?replace:previous deadline fire =
  let q = match previous with Some a -> a.queue | None -> Domain.DLS.get t.local in
  modify t q (fun () ->
    let earlier = match top q with None -> true | Some a -> Z.lt deadline a.deadline in
    let order = update t.sequence Z.succ in
    let a = {queue=q;deadline;order;fire;slot=Dynarray.length q.heap} in
    (match previous with
     | Some old when old.slot >= 0 -> replace q.heap old a
     | _ -> Dynarray.add_last q.heap a; rise q.heap a.slot a);
    a,earlier)

let remove t a = modify t a.queue (fun () -> unlink a.queue a)

let first t =
  List.fold_left (fun best q ->
    match Mutex.protect q.lock (fun () -> top q),best with
    | Some a,Some b when before b a -> best
    | None,_ -> best
    | earlier,_ -> earlier) None (Atomic.get t.active)

let due t now =
  let batch q = modify t q (fun () ->
    let rec take acc = match top q with
      | Some a when Z.leq a.deadline now -> unlink q a; take (a::acc)
      | _ -> List.rev acc in
    take []) in
  match Atomic.get t.active with
  | [] -> []
  | [q] -> batch q
  | queues -> List.sort compare (List.concat_map batch queues)
