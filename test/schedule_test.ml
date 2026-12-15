open Leanox
module Schedule = Kernel.Schedule

(* Compare the bounded queue to a stable sort, including many ties
   across the cutoff and weights that would overflow packed keys. *)
let plan n weight =
  let order = Schedule.spread n weight in
  let positions = List.init n Fun.id in
  let sorted = List.stable_sort (fun i j -> Int.compare (weight j) (weight i)) positions in
  let first,rest = List.take order.singles sorted,List.drop order.singles sorted in
  if Array.to_list order.items <> first @ List.sort Int.compare rest then
    failwith "wrong scheduling order";
  let calls = Array.init n (fun _ -> Atomic.make 0) in
  let results = Schedule.dispatch ~jobs:4 (Some order) n (fun _ i ->
    Atomic.incr calls.(i); i) in
  Iarray.iteri (fun i x ->
    if i <> x || Atomic.get calls.(i) <> 1 then failwith "lost or repeated job") results

let () =
  List.iter (fun n ->
    plan n (fun _ -> 1);
    plan n (fun i -> i mod 17);
    plan n (fun i -> if i mod 3 = 0 then max_int - i else i))
    [0; 1; 511; 512; 513; 10007]

(* Simulate a decoder that takes a private chunk, then finds the proof
   already in the store. A finished run must return all chunks and let
   the store itself go, even if the caller keeps the operation counts. *)
let[@inline never] check jobs =
  let s = Store.of_env (Export.file ~jobs "data/demo.ndjson") in
  let proofs = Array.map (fun (p : Store.proof) -> {p with source = 0}) s.proofs in
  let decode store arena (proof : Store.proof) =
    ignore (Store.alloc store arena);
    proof.root in
  let s = {s with proofs; decode} in
  let counts = Kernel.counts () in
  let results = Kernel.run_store ~counts ~jobs ~fuel:500000 s in
  if not (Iarray.for_all Option.is_none results) then failwith "store check failed";
  let claimed = Atomic.get s.chunks.next - s.terms in
  if claimed = 0 || claimed <> Store.chunk * List.length s.chunks.free then
    failwith "lost final session chunks";
  let weak = Weak.create 1 in
  Weak.set weak 0 (Some s);
  weak,counts

let () =
  List.iter (fun jobs ->
    let weak,counts = check jobs in
    Gc.full_major ();
    Gc.full_major ();
    if Weak.check weak 0 then failwith "worker retained its store";
    ignore (Sys.opaque_identity counts)) [1; 4]
