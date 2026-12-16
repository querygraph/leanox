(* More waiting jobs than workers forces at least one worker to serve
   another job before resuming the first. No sleeps or timing guesses. *)
open Leanox
open Ir_task

let () =
  let gate = cell () and ready = Atomic.make 0 in
  let jobs = Array.init (2 * workers + 1) (fun _ -> cell ()) in
  Array.iteri (fun i result ->
    submit result (fun () ->
      let initial = kernel_ticks () in
      set_kernel_ticks (i+1);
      if Atomic.fetch_and_add ready 1 = Array.length jobs - 1 then
        fill gate (Done Ir_value.unit);
      ignore (get gate);
      if initial <> 0 then failwith "job inherited a heartbeat count";
      if kernel_ticks () <> i+1 then failwith "lost count across suspension";
      Ir_value.unit)) jobs;
  Array.iter (fun result -> ignore (get result)) jobs
