(* Lean src/kernel/environment.cpp. One checker and scratch arena per job. *)
open Env
open Term
open Type_checker

(* A recursive block checks signatures before making any members
   visible to the bodies. Keep errors as terms until the caller
   chooses a text diagnostic or a Lean.Kernel.Exception. *)
type issue = Not_type of Term.t | Not_prop | Mismatch of Term.t * Term.t
exception Invalid of issue

let check_signature ~theorem c =
  let ty = infer c true c.decl.ty in
  match (whnf c ty).node with
  | Sort u when theorem && not (Level.equal u Zero) -> raise (Invalid Not_prop)
  | Sort _ -> ()
  | _ -> raise (Invalid (Not_type ty))

let check_value c v =
  match mismatch c v c.decl.ty with
  | None -> ()
  | Some actual -> raise (Invalid (Mismatch (v,actual)))

let check_with ?(rules=true) ?(positive=true) ~required (c : checker) =
  let d = c.decl in
  Primitive.check required d;
  try
    (* Without rules, the caller checks a recursor's type and rules. *)
    (match d.kind with
     | Recursor _ when not rules -> ()
     | Theorem _ -> check_signature ~theorem:true c
     | _ -> check_signature ~theorem:false c);
    match d.kind with
    | Theorem v | Definition (_,v) | Opaque v -> check_value c v
    | Inductive _ | Recursor _ | Constructor _ -> Inductive.check ~rules ~positive c d
    | Quotient -> Quotient.check c d
    | Axiom -> ()
  with
  | Invalid (Not_type ty) -> fail "expected a sort, found %s" (show ty)
  | Invalid Not_prop -> fail "theorem must have type Prop"
  | Invalid (Mismatch (v,actual)) -> report_mismatch v actual d.ty

let check_decl ?rules ?positive ~required ~fuel env d =
  check_with ?rules ?positive ~required (checker ~fuel env d)

let check ~fuel env d =
  check_decl ~required:(Primitive.required env) ~fuel env d

(* Running out of stack is an asynchronous exception in OxCaml: it passes
   every handler up to the nearest [Sys.with_async_exns], which raises it
   as an ordinary one. What it passes has not cleaned up. *)
let[@inline] diagnostic f =
  try Sys.with_async_exns f; None with
  | Failure msg | Invalid_argument msg -> Some msg
  | Stack_overflow -> Some "kernel stack exhausted"
  | Not_found -> Some "invalid substitution"

let verdict_with ?positive ~required (c : checker) =
  diagnostic (fun () -> check_with ?positive ~required c)
  |> Option.map (fun msg -> c.decl,msg)

let verdict ?positive ~required ~fuel env d =
  verdict_with ?positive ~required (checker ~fuel env d)

module Schedule = Kernel_schedule

let evaluating = Sys.getenv_opt "LEANOX_KERNEL" <> Some "subst"

(* An evaluation step is much smaller than a substitution step. A
   failed declaration must not leave any facts in the next check. *)
let evaluate_decl worker ~fuel check i =
  let w = Lazy.force worker in
  try Sys.with_async_exns (fun () -> check w ~fuel:(40 * fuel) i)
  with e -> Nbe.reset w; raise e

(* Each index belongs to one domain, including while stealing work.
   The submitting domain keeps no reference to a finished batch. *)
let workers ~jobs store =
  if jobs < 1 then invalid_arg "invalid parallelism";
  Array.init (min jobs Parallel.capacity) (fun _ ->
    lazy (Nbe.create store))

let finish_workers counts store evaluators =
  Array.iter (fun worker -> if Lazy.is_val worker then begin
    let w = Lazy.force worker in
    Store.release_chunks store w.Nbe.arena;
    Option.iter (fun total ->
      Array.iteri (fun i _ -> total.(i) <- total.(i) + Nbe.counted w i) Nbe.count_names) counts
  end) evaluators

(* Once a run has its results, no domain works on it any more. After an
   exception one might, and the collector gets the tables later. *)
let give_back evaluators =
  Array.iter (fun worker -> if Lazy.is_val worker then Nbe.give_back (Lazy.force worker)) evaluators

(* An export checks inductive blocks and quotients on the original
   syntax. Ordinary declarations need syntax only for the comparisons
   against pinned primitive definitions. *)
let check_export ?counts ~jobs ~fuel ~syntax (store : Store.t) =
  let evaluators = workers ~jobs store in
  let required = Primitive.required (fst (syntax 0)) in
  let name i = store.decls.(i).name in
  let check slot i =
    diagnostic (fun () ->
      match store.decls.(i).kind with
       | Store.Thm _ | Defn _ | Opaque _ | Axiom ->
           if Names.mem (name i) required then begin
             let _,decl = syntax slot in
             Primitive.check required (decl i)
           end;
           evaluate_decl evaluators.(slot) ~fuel Nbe.check i
       | _ ->
           let env,decl = syntax slot in
           check_decl ~required ~fuel env (decl i)) in
  let results = Fun.protect ~finally:(fun () -> finish_workers counts store evaluators) (fun () ->
    Schedule.run ~jobs ~name (Array.length store.decls) check) in
  give_back evaluators; results

let run_export ~jobs ~fuel env =
  let decl i = Iarray.get env.decls i in
  if evaluating then begin
    let syntax = env,decl in
    let results = check_export ~jobs ~fuel ~syntax:(fun _ -> syntax) (Store_pack.of_env env) in
    Iarray.mapi (fun i -> Option.map (fun msg -> decl i,msg)) results
  end else
    let required = Primitive.required env in
    let name i = (decl i).name in
    Schedule.run ~jobs ~name (Iarray.length env.decls) (fun _ i ->
      verdict ~required ~fuel env (decl i))

(* Evaluate a closed application in the same, fully checked environment. *)
let evaluate ~fuel env name args =
  let d = match Names.find_opt name env.names with
    | None -> fail "unknown declaration %s" name | Some d -> d in
  let c = checker ~fuel env { d with line = max_int; params = [] } in
  let e = apps c.a (const c name) (List.map (fun s ->
    let n = Z.of_string s in
    if Z.sign n < 0 then fail "expected a Nat argument";
    nat c n) args)
  in
  ignore (infer c true e);
  whnf c e |> show ~depth:12

let counts () = Array.make (Array.length Nbe.count_names) 0

let report_counts total =
  Array.iteri (fun i name -> Printf.eprintf "  %-18s %d\n" name total.(i)) Nbe.count_names

(* Each worker owns one evaluator and lazily materializes the terms
   it needs for syntactic recursor, quotient and primitive checks. Only the counters, if
   requested, survive the run.

   A constant for which [trusted] holds is taken as it stands, but for
   the primitives: the kernel computes with those itself, so they must be
   the ones it knows. *)
let run_store ?counts ?(trusted=fun _ -> false) ~jobs ~fuel (store : Store.t) =
  let evaluators = workers ~jobs store in
  let bridges = Array.map (fun _ -> lazy (Store_bridge.create store)) evaluators in
  let finish () =
    finish_workers counts store evaluators;
    Array.iter (fun b -> if Lazy.is_val b then
      Store.release_chunks store (Lazy.force b).Store_bridge.proofs) bridges in
  let t0 = Unix.gettimeofday () in
  let required = Primitive.required (Lazy.force bridges.(0)).env in
  if Sys.getenv_opt "LEANOX_STATS" <> None then Printf.eprintf "  %-10s %.3fs\n" "primitives" (Unix.gettimeofday () -. t0);
  (* LEANOX_ONLY=name checks one declaration; @file, those named one per line. *)
  let only = match Sys.getenv_opt "LEANOX_ONLY" with
    | None -> None
    | Some s when String.length s > 1 && s.[0] = '@' ->
        let names = Hashtbl.create 1024 in
        In_channel.with_open_text (String.sub s 1 (String.length s - 1)) (fun ic ->
          In_channel.input_lines ic |> List.iter (fun n -> Hashtbl.replace names n ()));
        Some names
    | Some name -> let names = Hashtbl.create 1 in Hashtbl.replace names name (); Some names in
  let check slot i =
    let c = store.order.(i) in
    let bridge () = Lazy.force bridges.(slot) in
    let term_decl c = match Store_bridge.decl (bridge ()) c with
      | Some d -> d
      | None -> fail "unusable declaration %s" store.decls.(c).name in
    let nbe check c = evaluate_decl evaluators.(slot) ~fuel check c in
    let d = store.decls.(c) in
    if (match only with Some names -> not (Hashtbl.mem names d.name) | None -> false) then None else
    diagnostic (fun () ->
      if trusted c then begin
        if Names.mem d.name required then Primitive.check required (term_decl c)
      end else match d.kind with
       | Store.Axiom | Defn _ | Thm _ | Opaque _ ->
           if Names.mem d.name required then Primitive.check required (term_decl c);
           nbe Nbe.check c
       | Rec r ->
           (* All the recursors of a block are checked at its first:
              they must be the terms Lean generates, not merely convert
              to them. Values cannot tell (one proof is any other), so
              this compares terms. *)
           let first = Array.length r.all = 0 || store.decls.(r.all.(0)).name ^ ".rec" = d.name in
           if first then begin
             (* Unsafe families can mention themselves below an abstract
                type constructor. Reconstruct their hypotheses using the
                same classifier as the source declaration checker. *)
             let positive = d.safety <> Store.unsafe || Array.length r.all = 0 ||
               store.decls.(r.all.(0)).safety <> Store.unsafe in
             check_decl ~rules:false ~positive ~required ~fuel (bridge ()).env (term_decl c)
           end;
           nbe Nbe.check_recursor c
       | Induct _ | Ctor _ ->
           if Names.mem d.name required then Primitive.check required (term_decl c);
           nbe (Nbe.check_inductive ~positivity:(d.safety <> Store.unsafe)) c
       | _ -> check_decl ~positive:(d.safety <> Store.unsafe) ~required ~fuel (bridge ()).env (term_decl c)) in
  let decl i = store.decls.(store.order.(i)) in
  let name i = (decl i).name in
  let is_block i = match (decl i).kind with
    | Store.Axiom | Defn _ | Thm _ | Opaque _ -> false
    | _ -> true in
  let results = Fun.protect ~finally:finish (fun () ->
    Schedule.run ~jobs ~plan:(Schedule.for_store store) ~is_block ~name
      (Array.length store.order) check) in
  give_back evaluators; results

(* An export read from a file is checked as an .olean file is: through
   the flat store, with its schedule. The per-declaration export path
   took 1.65 s of kernel to 1.24 s here on the Lean closure (FASTER,
   2026-12-20). *)
let run_graph ?counts ~jobs ~fuel input =
  run_store ?counts ~jobs ~fuel (Export_store.store input)

(* LEANOX_STORE=1 checks an export the way an .olean file is checked:
   every kind of declaration through the flat store. *)
let run ~jobs ~fuel env =
  if Sys.getenv_opt "LEANOX_STORE" <> None && evaluating then begin
    let store = Store_pack.of_env env in
    let results = run_store ~jobs ~fuel store in
    Iarray.mapi (fun i r ->
      Option.map (fun msg -> Iarray.get env.decls store.order.(i),msg) r) results
  end else run_export ~jobs ~fuel env
