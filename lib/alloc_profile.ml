(* Sampled allocation sites, a diagnostic. With LEANOX_ALLOC_PROFILE set
   to a sampling rate per allocated word (1e-4 is a good start), the
   runner samples the allocations of the domain that calls [start] and
   prints, at exit, the call paths that allocated the most and the call
   paths whose young allocations the minor collector promoted, which is
   what the major heap pays for, and the call paths of the sampled major
   blocks still alive after a final full collection, which is what every
   marking pass walks. Each sample stands for about 1/rate words. *)

let depth = 4

let frame slot =
  match Printexc.Slot.name slot, Printexc.Slot.location slot with
  | Some name, _ -> name
  | None, Some l -> Printf.sprintf "%s:%d" l.filename l.line_number
  | None, None -> "?"

(* Samples by call path, under one lock. *)
type table = { sites : (string, int) Hashtbl.t; mutable total : int }

let table () = { sites = Hashtbl.create 1024; total = 0 }

let add t path n =
  t.total <- t.total + n;
  Hashtbl.replace t.sites path (n + Option.value ~default:0 (Hashtbl.find_opt t.sites path))

let report title rate t =
  let ranked = Hashtbl.fold (fun k n acc -> (n,k) :: acc) t.sites []
    |> List.filter (fun (n,_) -> n > 0) |> List.sort (fun (a,_) (b,_) -> compare b a) in
  Printf.eprintf "%s samples: %d (about %.3g words)\n" title t.total
    (float_of_int t.total /. rate);
  List.iteri (fun i (n,path) ->
    if i < 40 then Printf.eprintf "%6d %5.1f%% %s\n" n
      (100. *. float_of_int n /. float_of_int (max 1 t.total)) path) ranked

let start () =
  match Ir_environment.get "LEANOX_ALLOC_PROFILE" with
  | None -> ()
  | Some text ->
      let rate = match float_of_string_opt text with
        | Some r when r > 0. && r <= 1. -> r
        | _ -> failwith "LEANOX_ALLOC_PROFILE: expected a sampling rate in (0, 1]" in
      let lock = Mutex.create () and allocated = table () and promoted = table ()
      and live = table () in
      (* Reporting allocates under the lock, and Memprof may still call
         back for promotions then: callbacks stop first. *)
      let reporting = Atomic.make false in
      let path (info : Gc.Memprof.allocation) =
        match Printexc.backtrace_slots info.callstack with
        | None -> "(no debug information)"
        | Some slots ->
            Array.to_list slots |> List.filteri (fun i _ -> i < depth)
            |> List.map frame |> String.concat " < " in
      let record (info : Gc.Memprof.allocation) =
        if Atomic.get reporting then None else begin
          let p = path info in
          Mutex.protect lock (fun () -> add allocated p info.n_samples);
          Some (p, info.n_samples)
        end in
      (* A major block, promoted or allocated there, counts as live until
         the collector frees it. *)
      let promote (p, n) =
        if Atomic.get reporting then None else begin
          Mutex.protect lock (fun () -> add promoted p n; add live p n);
          Some (p, n)
        end in
      let alloc_major info = Option.map (fun (p, n) ->
        Mutex.protect lock (fun () -> add live p n); (p, n)) (record info) in
      let dealloc_major (p, n) =
        if not (Atomic.get reporting) then Mutex.protect lock (fun () -> add live p (-n)) in
      let tracker = { Gc.Memprof.null_tracker with
                      alloc_minor = record; alloc_major; promote; dealloc_major } in
      ignore (Gc.Memprof.start ~sampling_rate:rate ~callstack_size:depth tracker);
      at_exit (fun () ->
        Gc.full_major ();
        Atomic.set reporting true;
        Gc.Memprof.stop ();
        let s = Gc.quick_stat () in
        Printf.eprintf "this domain: minor %.3g words, promoted %.3g (%.1f%%), major %.3g; \
                        %d minor and %d major collections\n"
          s.minor_words s.promoted_words (100. *. s.promoted_words /. s.minor_words)
          s.major_words s.minor_collections s.major_collections;
        Mutex.protect lock (fun () ->
          report "allocation" rate allocated;
          report "promotion" rate promoted;
          report "live major" rate live))
