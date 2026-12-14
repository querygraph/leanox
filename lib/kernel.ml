(* Lean src/kernel/environment.cpp. One checker and scratch arena per job. *)
open Env
open Term
open Type_checker

let check_decl ?(rules=true) ?(positive=true) ~required ~fuel env d =
  Primitive.check required d;
  let c = checker ~fuel env d in
  (* Without rules, the caller checks a recursor's type and rules. *)
  let u = match d.kind with
    | Recursor _ when not rules -> Level.Zero
    | _ -> sort c (infer c true d.ty) in
  match d.kind with
  | Theorem v ->
      if not (Level.equal u Zero) then fail "theorem must have type Prop";
      expect c v d.ty
  | Definition (_,v) | Opaque v -> expect c v d.ty
  | Inductive _ | Recursor _ | Constructor _ -> Inductive.check ~rules ~positive c d
  | Quotient -> Quotient.check c d
  | Axiom -> ()

let check ~fuel env d =
  check_decl ~required:(Primitive.required env) ~fuel env d

let verdict ~required ~fuel env d =
  try check_decl ~required ~fuel env d; None with
  | Failure msg | Invalid_argument msg -> Some (d,msg)
  | Stack_overflow -> Some (d,"kernel stack exhausted")
  | Not_found -> Some (d,"invalid substitution")

(* With LEANOX_SLOWEST=N, report the N declarations that took longest.
   Each worker times its own declarations, so the report costs two clock
   reads per declaration and nothing when the variable is unset. *)
let slowest = Option.bind (Sys.getenv_opt "LEANOX_SLOWEST") int_of_string_opt

(* Definitions, theorems, opaque constants and axioms go through the
   evaluation kernel. Each domain keeps one worker, and with it what it
   learnt from the earlier declarations it checked. Inductive types,
   constructors and recursors go through it too; only quotients, whose
   signatures are compared syntactically, use the substitution checker. LEANOX_KERNEL=subst
   selects that checker for everything. *)
let evaluating = Sys.getenv_opt "LEANOX_KERNEL" <> Some "subst"
let worker : Nbe.worker option Domain.DLS.key = (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> None)

let verdict_in store ~required ~fuel env d i =
  match d.kind with
  | Theorem _ | Definition _ | Opaque _ | Axiom when evaluating ->
      (try
         Primitive.check required d;
         let w = match (Domain.DLS.get [@alert "-unsafe_multidomain"]) worker with
           | Some w when w.Nbe.store == store -> w
           | _ -> let w = Nbe.create store in (Domain.DLS.set [@alert "-unsafe_multidomain"]) worker (Some w); w in
         (* An evaluation step is much smaller than a substitution step. *)
         (try Nbe.check w ~fuel:(40 * fuel) i with e -> Nbe.reset w; raise e);
         None
       with
       | Failure msg | Invalid_argument msg -> Some (d,msg)
       | Stack_overflow -> Some (d,"kernel stack exhausted")
       | Not_found -> Some (d,"invalid substitution"))
  | _ -> verdict ~required ~fuel env d

let run ~jobs ~fuel env =
  let required = Primitive.required env in
  let verdict =
    if not evaluating then fun ~required ~fuel env d _ -> verdict ~required ~fuel env d
    else verdict_in (Store.of_env env) in
  match slowest with
  | None ->
      Parallel.init ~jobs ~grain:1 (Iarray.length env.decls) (fun i ->
        verdict ~required ~fuel env (Iarray.get env.decls i) i)
  | Some count ->
      let timed = Parallel.init ~jobs ~grain:1 (Iarray.length env.decls) (fun i ->
        let start = Unix.gettimeofday () in
        let v = verdict ~required ~fuel env (Iarray.get env.decls i) i in
        v,Unix.gettimeofday () -. start) in
      let total = Iarray.fold_left (fun acc (_,t) -> acc +. t) 0. timed in
      let ranked = List.sort (fun (a,_) (b,_) -> compare b a)
          (List.mapi (fun i (_,t) -> t,(Iarray.get env.decls i).name) (Iarray.to_list timed)) in
      Printf.eprintf "kernel time summed over declarations: %.2fs\n" total;
      let shown = ref 0. in
      List.iteri (fun i (t,name) -> if i < count then begin
        shown := !shown +. t;
        Printf.eprintf "%10.6fs  %s\n" t name
      end) ranked;
      Printf.eprintf "these %d declarations: %.2fs (%.0f%%)\n" count !shown (100. *. !shown /. total);
      Iarray.map fst timed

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

(* Check a Store without holding its declarations as terms. A domain
   converts only what its inductive blocks and the pinned primitives
   mention. Results follow store.order. *)
let bridge : Store_bridge.t option Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> None)

(* The evaluation kernel the store is checked with. Two implementations
   share this interface so they can be compared in one binary:
   The redesigned one (lib/nbe2.ml) is the default; LEANOX_EVAL=1
   selects the earlier one (lib/nbe.ml). *)
module type EVALUATOR = sig
  type worker
  val create : ?crowded:bool -> Store.t -> worker
  val store : worker -> Store.t
  val reset : worker -> unit
  val check : worker -> fuel:int -> int -> unit
  val check_recursor : worker -> fuel:int -> int -> unit
  val check_recursors : worker -> fuel:int -> int -> unit
  val check_inductive : worker -> fuel:int -> positivity:bool -> int -> unit
  val count_names : string array
  val counted : worker -> int -> int
end

module Store_check (E : EVALUATOR) = struct
let worker : E.worker option Domain.DLS.key = (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> None)
let workers : E.worker list ref = ref []
let workers_lock = Mutex.create ()

(* Operation counts summed over the workers of the last run. *)
let report_counts () =
  let total = Array.make (Array.length E.count_names) 0 in
  List.iter (fun (w : E.worker) ->
    Array.iteri (fun i _ -> total.(i) <- total.(i) + E.counted w i) total) !workers;
  Array.iteri (fun i name -> Printf.eprintf "  %-18s %d\n" name total.(i)) E.count_names

let run_store ~jobs ~fuel (store : Store.t) =
  let bridge_here () =
    match (Domain.DLS.get [@alert "-unsafe_multidomain"]) bridge with
    | Some b when b.Store_bridge.store == store -> b
    | _ ->
        let b = Store_bridge.create store in
        (Domain.DLS.set [@alert "-unsafe_multidomain"]) bridge (Some b); b in
  let t0 = Unix.gettimeofday () in
  let required = Primitive.required (bridge_here ()).env in
  if Sys.getenv_opt "LEANOX_STATS" <> None then Printf.eprintf "  %-10s %.3fs\n" "primitives" (Unix.gettimeofday () -. t0);
  let term_decl c = match Store_bridge.decl (bridge_here ()) c with
    | Some d -> d
    | None -> fail "unusable declaration %s" store.decls.(c).name in
  let only = Sys.getenv_opt "LEANOX_ONLY" in
  let worker_here () =
    match (Domain.DLS.get [@alert "-unsafe_multidomain"]) worker with
    | Some w when E.store w == store -> w
    | _ ->
        let w = E.create ~crowded:(jobs > 2) store in
        Mutex.protect workers_lock (fun () -> workers := w :: !workers);
        (Domain.DLS.set [@alert "-unsafe_multidomain"]) worker (Some w); w in
  let nbe f c = let w = worker_here () in try f w ~fuel:(40 * fuel) c with e -> E.reset w; raise e in
  let check c =
    let d = store.decls.(c) in
    if only <> None && only <> Some d.name then None else
    try
      (match d.kind with
       | Store.Axiom | Defn _ | Thm _ | Opaque _ ->
           if Names.mem d.name required then Primitive.check required (term_decl c);
           nbe E.check c
       | Rec r ->
           (* All the recursors of a block are checked at its first. *)
           let first = Array.length r.all = 0 || store.decls.(r.all.(0)).name ^ ".rec" = d.name in
           if first then nbe E.check_recursors c;
           nbe E.check_recursor c
       | Induct _ | Ctor _ ->
           if Names.mem d.name required then Primitive.check required (term_decl c);
           nbe (E.check_inductive ~positivity:(d.safety <> Store.unsafe)) c
       | _ -> check_decl ~positive:(d.safety <> Store.unsafe) ~required ~fuel (bridge_here ()).env (term_decl c));
      None
    with
    | Failure msg | Invalid_argument msg -> Some msg
    | Stack_overflow -> Some "kernel stack exhausted"
    | Not_found -> Some "invalid substitution" in
  let n = Array.length store.order in
  (* A domain takes runs of neighbours, from its own share of the order
     first. They come from the same module and share most of what they
     mention, so its session stays warm. *)
  let grain = 64 in
  (* The few largest go first and one at a time, so that none of them
     is still running alone after everything else is done. The size of
     a body is about the number of terms decoded for it. A key packs
     the size above the position, so one sort of integers ranks them,
     ties in order. *)
  let spread : 'a. (int -> 'a) -> 'a iarray = fun f ->
    let bits = ref 1 in
    while n lsr !bits > 0 do incr bits done;
    let bits = !bits in
    let keys = Array.init n (fun i ->
      let d = store.decls.(store.order.(i)) in
      let w = match d.kind with
        | Store.Defn { value; _ } | Thm value | Opaque value -> abs (value - d.ty)
        | _ -> 0 in
      (w lsl bits) lor (n - 1 - i)) in
    Array.sort (fun a b -> Int.compare b a) keys;
    let singles = min n 512 in
    let items = Array.make n 0 and first = Bytes.make n '\000' in
    for k = 0 to singles - 1 do
      let i = n - 1 - (keys.(k) land (1 lsl bits - 1)) in
      items.(k) <- i; Bytes.set first i '\001'
    done;
    let k = ref singles in
    for i = 0 to n - 1 do if Bytes.get first i = '\000' then begin items.(!k) <- i; incr k end done;
    let done_ = Parallel.init_near ~jobs ~singles ~grain n (fun k -> f items.(k)) in
    let place = Array.make n 0 in
    Array.iteri (fun k i -> place.(i) <- k) items;
    Iarray.init n (fun i -> Iarray.get done_ place.(i)) in
  match slowest with
  | None -> spread (fun i -> check store.order.(i))
  | Some count ->
      let timed = spread (fun i ->
        let start = Unix.gettimeofday () in
        let v = check store.order.(i) in
        v,Unix.gettimeofday () -. start) in
      let total = Iarray.fold_left (fun acc (_,t) -> acc +. t) 0. timed in
      let ranked = List.sort (fun (a,_) (b,_) -> compare b a)
          (List.mapi (fun i (_,t) -> t,store.decls.(store.order.(i)).name) (Iarray.to_list timed)) in
      Printf.eprintf "kernel time summed over declarations: %.2fs\n" total;
      let old_path = ref 0. in
      Iarray.iteri (fun i (_,t) -> match store.decls.(store.order.(i)).kind with
        | Store.Axiom | Defn _ | Thm _ | Opaque _ -> ()
        | _ -> old_path := !old_path +. t) timed;
      Printf.eprintf "of which inductive blocks and quotients: %.2fs\n" !old_path;
      List.iteri (fun i (t,name) -> if i < count then Printf.eprintf "%10.6fs  %s\n" t name) ranked;
      Iarray.map fst timed

end

module Check1 = Store_check (struct include Nbe let store (w : worker) = w.store end)
module Check2 = Store_check (struct include Nbe2 let store (w : worker) = w.store end)
let second = Sys.getenv_opt "LEANOX_EVAL" <> Some "1"
let run_store ~jobs ~fuel store =
  if second then Check2.run_store ~jobs ~fuel store else Check1.run_store ~jobs ~fuel store
let report_counts () = if second then Check2.report_counts () else Check1.report_counts ()

(* LEANOX_STORE=1 checks an export the way an .olean file is checked:
   every kind of declaration through the flat store. *)
let run ~jobs ~fuel env =
  if Sys.getenv_opt "LEANOX_STORE" <> None && evaluating then begin
    let store = Store.of_env env in
    let results = run_store ~jobs ~fuel store in
    Iarray.mapi (fun i r ->
      Option.map (fun msg -> Iarray.get env.decls store.order.(i),msg) r) results
  end else run ~jobs ~fuel env
