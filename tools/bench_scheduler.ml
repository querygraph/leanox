(* Scheduling overhead only. Both algorithms run the same callback and
   propagate the first exception in input order. *)
open Leanox_core

(* Previous implementation, retained only as a benchmark baseline. *)
let gather ~jobs ~grain n f =
  let chunks = (n + grain - 1) / grain in
  let count = min chunks (min jobs Parallel.capacity) in
  if count <= 1 then Iarray.init n f else
  let cursor = Atomic.make 0 in
  let rec loop acc =
    let start = Atomic.fetch_and_add cursor grain in
    if start >= n then acc else
    let batch = Iarray.init (min grain (n-start)) (fun i ->
      try Ok (f (start+i)) with ex -> Error ex) in
    loop ((start/grain,batch)::acc) in
  let spawn = (Domain.spawn [@alert "-do_not_spawn_domains-unsafe_multidomain"]) in
  let workers = List.init (count-1) (fun _ -> spawn (fun () -> loop [])) in
  let batches = Array.make chunks [: :] in
  let collect = List.iter (fun (i,batch) -> batches.(i) <- batch) in
  collect (loop []);
  List.iter (fun d -> collect (Domain.join d)) workers;
  Iarray.init n (fun i ->
    match Iarray.get batches.(i/grain) (i mod grain) with
    | Ok x -> x | Error ex -> raise ex)

let median samples =
  let sorted = List.sort Float.compare samples in
  (List.nth sorted 3 +. List.nth sorted 4) /. 2.

let compare jobs (n,grain) =
  let trial init times =
    Gc.full_major ();
    let start = Unix.gettimeofday () in
    let xs = init ~jobs ~grain n (fun i -> i*i) in
    let ms = (Unix.gettimeofday () -. start) *. 1000. in
    Iarray.iteri (fun i u -> if i*i <> u then failwith "incorrect result") xs;
    times := ms :: !times in
  let old = ref [] and direct = ref [] in
  for i=0 to 7 do
    if i mod 2 = 0 then (trial gather old; trial (Parallel.init ?pool:None) direct)
    else (trial (Parallel.init ?pool:None) direct; trial gather old)
  done;
  Printf.printf "%d items grain %d gather %.3f ms direct %.3f ms\n%!"
    n grain (median !old) (median !direct)

let () =
  let jobs = int_of_string Sys.argv.(1) in
  if jobs < 2 || jobs > Parallel.capacity then invalid_arg "choose 2 to capacity domains";
  List.iter (compare jobs) [1000,1;100000,1;1000000,64;1000000,256]
