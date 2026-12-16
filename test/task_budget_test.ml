(* More waiting jobs than workers forces at least one worker to serve
   another job before resuming the first. No sleeps or timing guesses. *)
open Leanox
open Ir_task

let exercise () =
  let jobs = Array.init (2 * workers + 1) (fun _ -> cell ()) in
  let barriers = Array.init 16 (fun _ -> cell (), Atomic.make 0) in
  Array.iteri (fun i result ->
    submit result (fun () ->
      let owner = Domain.self () in
      if kernel_ticks () <> 0 then failwith "job inherited a heartbeat count";
      Array.iteri (fun round (gate, ready) ->
        let ticks = round * Array.length jobs + i + 1 in
        set_kernel_ticks ticks;
        if Atomic.fetch_and_add ready 1 = Array.length jobs - 1 then
          fill gate (Done Ir_value.unit);
        ignore (get gate);
        if Domain.self () <> owner then failwith "fiber switched domains";
        if kernel_ticks () <> ticks then failwith "lost count across suspension") barriers;
      Ir_value.unit)) jobs;
  Array.iter (fun result -> ignore (get result)) jobs

(* An assertion in a worker can strand peers at the next barrier. *)
let () = Ir_task_call.run exercise
