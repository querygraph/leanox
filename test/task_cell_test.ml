open Leanox.Ir_task_cell

let () =
  let c = create () and log = ref [] in
  let observe i = on_fill c (fun result -> log := (i, result) :: !log) in
  observe 1;
  start c;
  (match read c with Pending (Running, _) -> () | _ -> failwith "expected a running task");
  observe 2;
  assert (try_fill c 7);
  observe 3;
  assert (not (try_fill c 8));
  assert (List.rev !log = [1,7; 2,7; 3,7])

(* Race registration against startup and two competing publications.
   Every observer must run once and see the same winner, whether or not
   a worker managed to start the task before it finished. *)
let () =
  let jobs = 8 in
  let cells = Array.init 4096 (fun _ ->
    create (), Atomic.make 0, Array.init jobs (fun _ -> Atomic.make 0)) in
  ignore (Leanox_core.Parallel.init ~jobs ~grain:1 jobs (fun i ->
    Array.iteri (fun j (c, winner, seen) ->
      on_fill c (fun result ->
        if not (Atomic.compare_and_set seen.(i) 0 result) then
          failwith "task callback ran twice");
      match (i + j) mod jobs with
      | 0 -> start c
      | 1 | 2 ->
          if try_fill c (i+1) && not (Atomic.compare_and_set winner 0 (i+1)) then
            failwith "two publishers won"
      | _ -> ()) cells));
  Array.iter (fun (c, winner, seen) ->
    match read c with
    | Pending _ -> failwith "lost the result"
    | Finished result ->
        assert (Atomic.get winner = result);
        Array.iter (fun slot -> assert (Atomic.get slot = result)) seen) cells
