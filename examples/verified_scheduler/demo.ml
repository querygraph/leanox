(* Lean supplies the partition. OxCaml assigns each range to a worker. *)
let map_chunks ~jobs ~grain f xs =
  if grain <= 0 then invalid_arg "positive grain required";
  let n = Z.of_int (Array.length xs) and g = Z.of_int grain in
  let count = Z.to_int (Plan.lean_chunks n g) in
  Leanox_core.Parallel.init ~jobs ~grain:1 count (fun k ->
    let first,stop = Plan.lean_bounds n g (Z.of_int k) in
    f xs (Z.to_int first) (Z.to_int stop))

let sum xs first stop =
  let total = ref 0 in
  for i = first to stop-1 do total := !total + xs.(i) done;
  !total

let () =
  let xs = Array.init 10 (fun i -> i+1) in
  let sums = map_chunks ~jobs:3 ~grain:4 sum xs in
  assert (sums = [:10;26;19:]);
  assert (map_chunks ~jobs:1 ~grain:4 sum xs = sums);
  assert (map_chunks ~jobs:3 ~grain:4 sum [||] = [: :]);
  assert (map_chunks ~jobs:3 ~grain:max_int sum xs = [:55:]);
  (match map_chunks ~jobs:3 ~grain:0 sum xs with
   | exception Invalid_argument _ -> ()
   | _ -> failwith "accepted zero grain");
  Iarray.iter (Printf.printf "%d ") sums;
  Printf.printf "=> %d\n" (Iarray.fold_left (+) 0 sums)
