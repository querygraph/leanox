(* Model the gap between removing a due alarm from the event loop and
   running its callback. No waits or assumptions about thread speed. *)
open Leanox
open Ir_async

let take_callback t =
  let key = Option.get t.alarm in
  Mutex.protect lock (fun () ->
    let callback = Alarms.find key !alarms in
    alarms := Alarms.remove key !alarms;
    callback)

let timer repeating =
  {ms=60_000;repeating;phase=Initial;promise=None;alarm=None}

let current t alarm p =
  if t.phase <> Running || t.alarm <> alarm || not (Ir_task.pending p.Ir_task.result)
  then failwith "stale callback changed the current timer"

let () =
  let t = timer false in
  let p = next t in
  let old = take_callback t in
  reset t;
  let replacement = t.alarm in
  old ();
  current t replacement p;
  let old = take_callback t in
  cancel t;
  let p = next t in
  let replacement = t.alarm in
  old ();
  current t replacement p;
  let due = take_callback t in
  due ();
  if t.phase <> Finished || Ir_task.pending p.result then
    failwith "current callback did not resolve its promise";
  let t = timer true in
  ignore (next t);
  let old = take_callback t in
  stop t;
  old ();
  if t.alarm <> None then failwith "stale callback restarted a stopped timer"
