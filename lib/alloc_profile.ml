(* Sampled allocation sites, a diagnostic. With LEANOX_ALLOC_PROFILE set
   to a sampling rate per allocated word (1e-4 is a good start), the
   runner samples the allocations of the domain that calls [start] and
   prints, at exit, the call paths that allocated the most. Each sample
   stands for about 1/rate words. *)

let depth = 4

let frame slot =
  match Printexc.Slot.name slot, Printexc.Slot.location slot with
  | Some name, _ -> name
  | None, Some l -> Printf.sprintf "%s:%d" l.filename l.line_number
  | None, None -> "?"

let start () =
  match Ir_environment.get "LEANOX_ALLOC_PROFILE" with
  | None -> ()
  | Some text ->
      let rate = match float_of_string_opt text with
        | Some r when r > 0. && r <= 1. -> r
        | _ -> failwith "LEANOX_ALLOC_PROFILE: expected a sampling rate in (0, 1]" in
      let lock = Mutex.create () and sites = Hashtbl.create 1024 and total = ref 0 in
      let record (info : Gc.Memprof.allocation) =
        let path = match Printexc.backtrace_slots info.callstack with
          | None -> "(no debug information)"
          | Some slots ->
              Array.to_list slots |> List.filteri (fun i _ -> i < depth)
              |> List.map frame |> String.concat " < " in
        Mutex.protect lock (fun () ->
          total := !total + info.n_samples;
          Hashtbl.replace sites path
            (info.n_samples + Option.value ~default:0 (Hashtbl.find_opt sites path)));
        None in
      let tracker = { Gc.Memprof.null_tracker with alloc_minor = record; alloc_major = record } in
      ignore (Gc.Memprof.start ~sampling_rate:rate ~callstack_size:depth tracker);
      at_exit (fun () ->
        Gc.Memprof.stop ();
        Mutex.protect lock (fun () ->
          let ranked = Hashtbl.fold (fun k n acc -> (n,k) :: acc) sites []
            |> List.sort (fun (a,_) (b,_) -> compare b a) in
          Printf.eprintf "allocation samples: %d (about %.3g words)\n" !total
            (float_of_int !total /. rate);
          List.iteri (fun i (n,path) ->
            if i < 40 then Printf.eprintf "%6d %5.1f%% %s\n" n
              (100. *. float_of_int n /. float_of_int (max 1 !total)) path) ranked))
