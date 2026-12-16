(* A single assignment and all its observers share one atomic state.
   Publishing a result detaches exactly the callbacks registered before
   it. A concurrent registration either joins them or sees the result. *)
type phase = Waiting | Running
type 'a observers = ('a -> unit) list
type 'a state = Pending of phase * 'a observers | Finished of 'a
type 'a t = 'a state Atomic.t

let create () = Atomic.make (Pending (Waiting, []))
let read = Atomic.get
let pending t = match read t with Pending _ -> true | Finished _ -> false

let rec start t =
  match read t with
  | Pending (Waiting, ks) as old ->
      if not (Atomic.compare_and_set t old (Pending (Running, ks))) then start t
  | Pending (Running, _) | Finished _ -> ()

let rec try_fill t result =
  match read t with
  | Finished _ -> false
  | Pending (_, ks) as old ->
      if Atomic.compare_and_set t old (Finished result) then begin
        List.iter (fun k -> k result) (List.rev ks);
        true
      end else try_fill t result

let[@inline] fill t result = ignore (try_fill t result)

let rec on_fill t k =
  match read t with
  | Finished result -> k result
  | Pending (phase, ks) as old ->
      if not (Atomic.compare_and_set t old (Pending (phase, k :: ks))) then on_fill t k
