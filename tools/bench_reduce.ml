(* Benchmark the kernel on the same batch of Nat applications as an
   ahead-of-time executable. Check once and time just the reductions. *)
open Leanox

let () =
  let jobs = int_of_string Sys.argv.(1) and fuel = 500000 in
  let env = Native.file ~jobs ~fuel "examples/Equations.lean" in
  if Iarray.exists Option.is_some (Kernel.run ~jobs ~fuel env) then failwith "kernel check failed";
  let rec read acc = match In_channel.input_line stdin with
    | None -> Iarray.of_list (List.rev acc)
    | Some line ->
        match Yojson.Safe.from_string line with
        | `List (`String name::args) ->
            read ((name,List.map Yojson.Safe.to_string args)::acc)
        | _ -> failwith "expected an entry and its arguments"
  in
  let inputs = read [] in
  let start = Unix.gettimeofday () in
  let outputs = Parallel.init ~jobs ~grain:1 (Iarray.length inputs) (fun i ->
    let name,args = Iarray.get inputs i in
    Kernel.evaluate ~fuel env name args)
  in
  Printf.eprintf "%.6f\n" (Unix.gettimeofday () -. start);
  Iarray.iter print_endline outputs
