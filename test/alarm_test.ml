(* Compare every extraction with a sorted reference. Small times create
   ties. Large times exercise the full UInt64 millisecond range. *)
open Leanox.Ir_alarms

let () =
  let q = create () and rng = Random.State.make [|17|] in
  let slots = Array.make 257 None and fired = ref [] in
  let live () =
    Array.to_list slots |> List.filter_map Fun.id
    |> List.sort (fun (t,i,_) (u,j,_) ->
      let c = Z.compare t u in if c = 0 then Int.compare i j else c) in
  let drain time =
    let expected = live () |> List.filter (fun (t,_,_) -> Z.leq t time) in
    let alarms = due q time in
    fired := [];
    List.iter (fun a -> remove q a; fire a) alarms;
    assert (List.rev !fired = List.map (fun (_,i,_) -> i) expected)
  in
  for i = 1 to 20000 do
    let index = Random.State.int rng (Array.length slots) in
    let old = Option.map (fun (_,_,key) -> key) slots.(index) in
    let time = Z.of_int (Random.State.int rng 32) in
    (match Random.State.int rng 10 with
     | 0 -> drain time
     | 1 -> Option.iter (remove q) old; slots.(index) <- None
     | n ->
         let time = if n = 2 then Z.shift_left time 78 else time in
         let key,_ = schedule q ?replace:old time (fun a ->
           let _,id,current = Option.get slots.(index) in
           assert (id = i && current == a);
           slots.(index) <- None;
           fired := i :: !fired) in
         Option.iter (remove q) old;
         slots.(index) <- Some (time,i,key));
    match first q,live () with
    | None,[] -> ()
    | Some a,(t,_,b)::_ -> assert (a == b && Z.equal (deadline a) t)
    | _ -> failwith "lost the first alarm"
  done;
  drain (Z.shift_left Z.one 100);
  assert (first q = None)

(* Producers can exit while their timers are still live. Replace keys
   from different domains and merge all due alarms by deadline. *)
let () =
  let q = create () in
  let parallel = Leanox.Parallel.init ~jobs:8 ~grain:1 4096 in
  let keys = parallel (fun i -> fst (schedule q (Z.of_int i) ignore)) in
  let count = ref 0 in
  let fire a =
    assert (Z.to_int (deadline a) = !count);
    incr count in
  ignore (Leanox.Parallel.init ~jobs:8 ~grain:1 4096 (fun i ->
    let old = Iarray.get keys (4095-i) in
    ignore (schedule q ~replace:old (Z.of_int i) fire);
    remove q old));
  List.iter Leanox.Ir_alarms.fire (due q (Z.of_int 4095));
  assert (!count = 4096 && first q = None)
