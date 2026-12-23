(* Compiled modules decoded straight into a Store. No term graph is
   built on the OCaml heap. Each module is decoded by one domain into
   its own segment with segment-local term ids. The segments are then
   laid end to end in one array, again in parallel, and the constants
   are put in an order where each follows what it depends on. *)
open Compact
open Olean_decode
module S = Store

module Segment = Olean_segment
module Order = Olean_order
open Segment

let phases () =
  if Sys.getenv_opt "LEANOX_STATS" = None then fun _ -> () else
  (* Wall time, then the process's own and the system's CPU time: a
     phase whose system time rivals its own is waiting on the OS. *)
  let cpu () = let t = Unix.times () in t.tms_utime, t.tms_stime in
  let last = ref (Unix.gettimeofday ()) and used = ref (cpu ()) in
  fun what ->
    let now = Unix.gettimeofday () and (u,s) = cpu () in
    let (u0,s0) = !used in
    Printf.eprintf "  %-10s %.3fs  cpu %.2f + %.2f system\n%!" what (now -. !last) (u -. u0) (s -. s0);
    last := now; used := (u,s)

(* Lay the segments end to end. Reference translation is local to
   each segment, so all the copies run independently. Each domain
   copies one run of neighbouring modules, the runs holding about as
   many terms each: the store is one mapping, and domains that first
   touch small neighbouring pieces of it wait on each other in the OS. *)
let assemble ~jobs segments =
  let count = Iarray.length segments in
  let bases f =
    let b = Array.make (count + 1) 0 in
    for i = 0 to count - 1 do b.(i+1) <- b.(i) + f (Iarray.get segments i) done; b in
  let node_base = bases (fun s -> s.nodes.len / S.width)
  and level_base = bases (fun s -> s.levels.len / 3)
  and list_base = bases (fun s -> Dynarray.length s.lists)
  and nat_base = bases (fun s -> Dynarray.length s.nats)
  and str_base = bases (fun s -> Dynarray.length s.strs)
  and proof_base = bases (fun s -> Array.length s.proofs) in
  if node_base.(count) > S.max_terms then fail "more than %d terms" S.max_terms;
  let nodes = Ints.reserve (S.width * S.max_terms) in
  let levels = Array.make (3 * level_base.(count)) 0 in
  let lists = Array.make list_base.(count) [||] in
  let nats = Array.make nat_base.(count) Z.zero and strs = Array.make str_base.(count) "" in
  let share = max 1 (node_base.(count) / jobs) in
  let runs = Dynarray.create () and start = ref 0 in
  for m = 1 to count do
    if m = count || node_base.(m) - node_base.(!start) >= share then begin
      Dynarray.add_last runs (!start,m); start := m
    end
  done;
  ignore (Parallel.init ~jobs ~grain:1 (Dynarray.length runs) (fun r ->
    let first,stop = Dynarray.get runs r in
    for m = first to stop - 1 do
    let s = Iarray.get segments m in
    let tb = node_base.(m) and lb = level_base.(m) and ub = list_base.(m) in
    let lvl x = if x = 0 then 0 else lb + x and lst x = if x = 0 then 0 else ub + x in
    let src = s.nodes.data in
    for i = 0 to s.nodes.len / S.width - 1 do
      let p = S.width * i and q = S.width * (tb + i) in
      let h = src.S.%(p) and a = src.S.%(p+1) and b = src.S.%(p+2) and c = src.S.%(p+3) in
      let #(a,b,c) = S.map_operands ~term:((+) tb) ~level:lvl ~levels:lst
          ~nat:((+) nat_base.(m)) ~str:((+) str_base.(m)) (h land 15) a b c in
      Ints.set nodes q h; Ints.set nodes (q+1) a; Ints.set nodes (q+2) b;
      Ints.set nodes (q+3) c; Ints.set nodes (q+4) src.S.%(p+4)
    done;
    for i = 1 to s.levels.len / 3 - 1 do
      let p = 3 * i and q = 3 * (lb + i) in
      let k = s.levels.data.S.%(p) in
      levels.(q) <- k;
      if k = S.param then levels.(q+1) <- s.levels.data.S.%(p+1)
      else begin levels.(q+1) <- lvl s.levels.data.S.%(p+1); levels.(q+2) <- lvl s.levels.data.S.%(p+2) end
    done;
    Dynarray.iteri (fun i xs -> if i > 0 then lists.(ub + i) <- Array.map lvl xs) s.lists;
    Dynarray.iteri (fun i n -> nats.(nat_base.(m) + i) <- n) s.nats;
    Dynarray.iteri (fun i x -> strs.(str_base.(m) + i) <- x) s.strs
    done));
  (* Nothing reads a segment's terms once they are in the store. Their
     pages go back here, on one domain: unmapping beside the copies
     stops every domain's first touches, and holding the segments until
     now adds about 2% to the peak on Mathlib. *)
  Iarray.iter (fun s -> S.release s.nodes) segments;
  { node_base; proof_base; nodes; levels; lists; nats; strs }

let visibility ~jobs ~ids ~lines ~node_base nodes =
  let count = Array.length node_base - 1 in
  (* By term, the last line a constant it mentions is on, so that the
     kernel's rule that a declaration mentions only earlier lines holds
     whatever its caches answer ([Nbe.closed]): inference tests the line
     of a constant only on a cache miss, and its caches outlive a
     declaration. Kept for every term id: workers write the [latest] of
     the proof terms they decode. Within a module, a term's operands
     come before it. *)
  let latest = Ints.reserve S.max_terms in
  let line c = min lines.(c) 0x3FFFFFFF in
  let line_named s = match Hashtbl.find_opt ids s with Some c -> line c | None -> 0x3FFFFFFF in
  let nat_line = line_named "Nat"
  and str_line = List.fold_left (fun l s -> max l (line_named s)) 0 Store_walk.string_constants in
  let late k a b c = S.latest_line latest ~line ~nat_line ~str_line k a b c in
  ignore (Parallel.init ~jobs ~grain:1 count (fun m ->
    for i = node_base.(m) to node_base.(m+1) - 1 do
      let p = S.width * i in
      Ints.set latest i (late (Ints.get nodes p land 15) (Ints.get nodes (p+1))
                           (Ints.get nodes (p+2)) (Ints.get nodes (p+3)))
    done));
  latest,late

(* [path] is canonical and [dirs] its search path; [opened] is told the
   closure as soon as every file is open. *)
let load ~jobs ~dirs ?(opened=ignore) ?(proofs=Olean_walk.On_demand) path =
  let phase = phases () in
  let graph = Olean.closure ~jobs ~dirs [path] in
  opened graph;
  let sources = graph.sources in
  phase "open";
  let count = Iarray.length sources in
  (* Sized for every constant, so the table never grows while it fills. *)
  let constants = Iarray.fold_left (fun n (src : source) -> n + Iarray.length src.constants) 0 sources in
  let ids = Hashtbl.create constants and declared = Dynarray.create () in
  Iarray.iter (fun (src : source) ->
    Iarray.iter (fun (key,_,_) ->
      if not (Hashtbl.mem ids key) then begin
        Hashtbl.add ids key (Dynarray.length declared); Dynarray.add_last declared key
      end) src.constants) sources;
  let names = { ids; declared = Dynarray.length declared; extra = Hashtbl.create 16;
                extra_names = Dynarray.create (); params = Hashtbl.create 64;
                param_names = Dynarray.create (); lock = Mutex.create () } in
  phase "names";
  let pool = { lock = Mutex.create (); free = [] } in
  let segments = Parallel.init ~jobs ~grain:1 count (fun i ->
    Olean_walk.decode ~layout:proofs pool names i (Iarray.get sources i)) in
  pool.free <- [];
  (* A module with no proof is read by no one again and is unmapped.
     Workers read the others again for the proofs, and seldom: only
     their pages are given back. Both here, on one domain: beside the
     decoding, an unmap stops every domain's first touches of the files
     and giving pages back interrupts every core. *)
  Iarray.iter (fun s -> if Array.length s.proofs = 0 then release s.img else drop s.img) segments;
  phase "decode";
  let layout = assemble ~jobs segments in
  let { node_base; nodes; levels; lists; nats; strs; _ } = layout in
  phase "assemble";
  let total = names.declared + Dynarray.length names.extra_names in
  let name_of i =
    if i < names.declared then Dynarray.get declared i
    else Dynarray.get names.extra_names (i - names.declared) in
  let chosen,roots = Order.choose ~name_of ~total layout segments in
  phase "choose";
  let lines,order = Order.order ~name_of ~ids chosen roots in
  phase "order";
  let latest,late = visibility ~jobs ~ids ~lines ~node_base nodes in
  phase "latest";
  let decls = Order.declarations ~name_of ~lines chosen in
  let files = Olean_proofs.create ~jobs ~params:names.params ~late layout segments decls in
  phase "decls";
  let constant s = Option.value ~default:(-1) (Hashtbl.find_opt ids s) in
  let cases = S.cases_of nodes decls in
  let terms = node_base.(count) in
  let store =
    { S.nodes; terms; latest; levels; lists; nats; strs; params = Dynarray.to_array names.param_names; decls;
      order; ids;
      files = Array.init count (fun i -> (Iarray.get sources i).path);
      home = Array.map (function Some (e : entry) -> e.owner | None -> 0) chosen;
      ops = S.operations decls; cases; matchers = S.matchers_of nodes decls cases;
      known = S.known constant; proofs = files.proofs; chunks = S.chunks terms;
      decode = files.decode; checked = files.checked } in
  let release_store () =
    files.release ();
    Ints.unreserve nodes;
    Ints.unreserve latest in
  store,release_store
