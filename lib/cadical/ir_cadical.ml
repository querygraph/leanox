(* Lean.Cadical.Internal, including the low-level incremental API.
   Int32 crosses the IR boundary as the unsigned bits of a signed word. *)
open Ir_value
module S = Cadical_solver

type foreign += Solver of S.t

let solver v = match to_foreign v with
  | Solver s -> s
  | _ -> fail "expected a CaDiCaL solver"

let int32 v = Int32.to_int (Int32.of_int (to_int v))
let word n = of_int (n land 0xffff_ffff)
let count n = of_z (Z.of_int64_unsigned n)
let status = function 10 -> of_int 0 | 20 -> of_int 1 | _ -> of_int 2
let nonnegative v =
  let n = int32 v in
  if n < 0 then fail "negative CaDiCaL argument %d" n;
  n

let literal ?(zero=false) v =
  let n = int32 v in
  if n = -0x8000_0000 || (n = 0 && not zero) then fail "invalid CaDiCaL literal %d" n;
  n

let operation name : (context -> value list -> value option) option =
  let call f = Some (fun _ args -> Some (f args)) in
  let bad () = fail "wrong arguments for %s" name in
  let unary f = call (function [x] -> f x | _ -> bad ()) in
  let on_solver f = call (function s :: args -> f (solver s) args | [] -> bad ()) in
  let action f = on_solver (fun s -> function [] -> f s | _ -> bad ()) in
  let read ?allowed wrap f = action (fun s -> wrap (S.use ?allowed s f)) in
  let input ?allowed arg wrap f = on_solver (fun s -> function
    | [x] -> let a = arg x in wrap (S.use ?allowed s (fun h -> f h a))
    | _ -> bad ()) in
  let option_set f = on_solver (fun s -> function
    | [k;v] -> of_bool (f s (to_string k) (int32 v))
    | _ -> bad ()) in
  let predicate f = unary (fun v -> of_bool (f (to_string v))) in
  let done_ () = unit and io_unit () = Ir_os.result (fun () -> unit) in
  let output f = call (function [] -> f (); io_unit () | _ -> bad ()) in
  let lit v = literal v and entry v = literal ~zero:true v in
  let model wrap f = input ~allowed:S.satisfied lit wrap f in
  let configure = input ~allowed:S.configuring to_string of_bool in
  match name with
  | "new" ->
      call (function [] -> of_foreign (Solver (S.make ())) | _ -> bad ())
  | "state" -> action (fun s -> of_int (S.inspect s))
  | "status" -> action (fun s -> status (S.status s))
  | "add" -> input entry done_ S.add
  | "clause" -> on_solver (fun s -> function
      | [xs] ->
          let lits = Array.map lit (to_array xs) in
          S.use s (fun h -> Array.iter (S.add h) lits; S.add h 0);
          unit
      | _ -> bad ())
  | "assume" -> input lit done_ S.assume
  | "inconsistent" -> read of_bool S.inconsistent
  | "solve" -> action (fun s -> status (S.solve s))
  | "solveWithTerminator" -> Some (fun ctx -> function
      | [s;stop] ->
          (* A BaseIO result is the value itself. *)
          let stop () = to_bool (ctx.apply stop [unit]) in
          Some (status (S.solve_until (solver s) stop))
      | _ -> bad ())
  | "simplify" -> on_solver (fun s -> function
      | [n] -> status (S.solve ~rounds:(nonnegative n) s)
      | _ -> bad ())
  | "terminate" -> action (fun s -> S.interrupt s; unit)
  | "val" -> model word S.value
  | "flip" -> model of_bool S.flip
  | "flippable" -> model of_bool S.flippable
  | "failed" -> input ~allowed:S.unsatisfied lit of_bool S.failed
  | "constrain" -> input entry done_ S.constrain
  | "constraintFailed" -> read ~allowed:S.unsatisfied of_bool S.constraint_failed
  | "lookahead" -> read word S.lookahead
  | "resetAssumptions" -> read done_ S.reset_assumptions
  | "resetConstraint" -> read done_ S.reset_constraint
  | "vars" -> read word S.vars
  | "resize" -> input nonnegative done_ S.resize
  | "isValidOption" -> predicate S.valid_option
  | "isPreprocessingOption" -> predicate S.preprocessing_option
  | "isValidLongOption" -> predicate S.valid_long_option
  | "isValidConfiguration" -> predicate S.valid_configuration
  | "get" -> input to_string word S.get
  | "set" -> option_set S.set_option
  | "setLongOption" -> configure S.set_long_option
  | "configure" -> configure S.configure
  | "optimize" -> input int32 done_ S.optimize
  | "limit" -> option_set (fun s k n -> S.use s (fun h -> S.limit h k n))
  | "isValidLimit" -> input to_string of_bool S.valid_limit
  | "active" -> read word S.active
  | "redundant" -> read count S.redundant
  | "irredundant" -> read count S.irredundant
  | "frozen" -> input lit of_bool S.frozen
  | "freeze" -> input lit done_ S.freeze
  | "melt" -> input lit done_ (fun h n ->
      if not (S.frozen h n) then fail "CaDiCaL variable %d is not frozen" n;
      S.melt h n)
  | "fixed" -> input lit word S.fixed
  | "phase" -> input lit done_ S.phase
  | "unphase" -> input lit done_ S.unphase
  | "conclude" ->
      read ~allowed:(S.satisfied lor S.unsatisfied) done_ S.conclude
  | "usage" -> output S.usage
  | "configurations" -> output S.configurations
  | "statistics" -> read io_unit S.statistics
  | "resources" -> read io_unit S.resources
  | _ -> None

let resolve name =
  let prefix = "Lean.Cadical.Internal.Solver." in
  if String.starts_with ~prefix name then
    operation (String.sub name (String.length prefix) (String.length name - String.length prefix))
  else if name = "_private.Lean.Cadical.Internal.0.Lean.Cadical.Internal.getSignature" then
    Some (fun _ _ -> Some (of_string (S.signature ())))
  else None
