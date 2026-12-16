(* Lean.Util.Profile. Nested actions report exclusive time. Each child
   subtracts its full interval from its immediate parent exactly once. *)
open Ir_value
[@@@alert "-unsafe_multidomain"]

external mono_nanos : unit -> int = "leanox_mono_nanos"

let elapsed seconds =
  if seconds < 1. then Printf.sprintf "%.3gms" (seconds *. 1000.)
  else Printf.sprintf "%.3gs" seconds

(* A worker can run unrelated jobs while an action is suspended. The
   continuation resumes on that worker with its original parent. *)
type frame = { mutable children : int }
let current = Domain.DLS.new_key (fun () -> None)
let suspend () =
  match Domain.DLS.get current with
  | None -> Fun.id
  | Some _ as frame ->
      Domain.DLS.set current None;
      fun () -> Domain.DLS.set current frame

(* Totals belong to the process. Take an immutable snapshot so that
   neither formatting nor output holds the lock. Display is repeatable. *)
module Times = Map.Make (String)
let totals = ref Times.empty
let lock = Mutex.create ()

let record category seconds =
  Mutex.protect lock (fun () ->
    totals := Times.update category (function
      | None -> Some seconds
      | Some t -> Some (t +. seconds)) !totals)

let display () =
  let times = Mutex.protect lock (fun () -> !totals) in
  if not (Times.is_empty times) then begin
    let b = Buffer.create 256 in
    Buffer.add_string b "cumulative profiling times:\n";
    Times.iter (fun name t -> Printf.bprintf b "\t%s %s\n" name (elapsed t)) times;
    flush stdout;
    output_string stderr (Buffer.contents b);
    flush stderr
  end

let measure ctx report category threshold action decl =
  let parent = Domain.DLS.get current in
  let frame = {children=0} in
  Domain.DLS.set current (Some frame);
  let start = mono_nanos () in
  Fun.protect (fun () -> ctx.apply action [unit]) ~finally:(fun () ->
    let duration = mono_nanos () - start in
    Domain.DLS.set current parent;
    Option.iter (fun p -> p.children <- p.children + duration) parent;
    let seconds = float_of_int (duration - frame.children) /. 1e9 in
    record category seconds;
    if seconds >= threshold then begin
      let b = Buffer.create 64 in
      Buffer.add_string b category;
      if not (is_num decl) then begin
        Buffer.add_string b " of ";
        Ir_expr.print_name (Buffer.add_string b) decl
      end;
      Printf.bprintf b " took %s\n" (elapsed seconds);
      report ctx (Buffer.contents b)
    end)

(* Externs are resolved once per machine. Lean options are immutable,
   so repeated actions with the same options can skip both IR calls. *)
let run report =
  let last = ref None in
  let setting ctx opts =
    match !last with
    | Some (previous, setting) when opts == previous -> setting
    | _ ->
        let setting =
          if to_bool (ctx.call "_private.Lean.Util.Profile.0.Lean.get_profiler" [opts])
          then Some (to_float (ctx.call "Lean.profiler.threshold.getSecs" [opts]))
          else None in
        last := Some (opts,setting);
        setting in
  fun ctx -> function
    | [category;opts;action;decl] ->
        (match setting ctx opts with
         | None -> ctx.apply action [unit]
         | Some threshold -> measure ctx report (to_string category) threshold action decl)
    | _ -> fail "profileit"
