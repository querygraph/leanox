(* A bound for the export reader: parse every record of an export on
   N domains, each over its own byte range split at newlines, with the
   reader's own Record.next, and build nothing. Prints records parsed
   and wall time. *)
open Leanox

let () =
  let jobs = int_of_string Sys.argv.(1) and path = Sys.argv.(2) in
  let size = (Unix.stat path).st_size in
  let start = Unix.gettimeofday () in
  let pieces = 8 * jobs in
  (* Each piece reads its range in blocks that end on a newline. *)
  let parse k =
    In_channel.with_open_bin path (fun ic ->
      let lo = size * k / pieces and hi = size * (k + 1) / pieces in
      let skip_to_line pos =
        if pos = 0 then 0 else begin
          In_channel.seek ic (Int64.of_int (pos - 1));
          ignore (In_channel.input_line ic);
          Int64.to_int (In_channel.pos ic)
        end in
      let first = skip_to_line lo and last = skip_to_line hi in
      In_channel.seek ic (Int64.of_int first);
      let buf = Bytes.create (1 lsl 22 + 65536) and scratch = Buffer.create 256 in
      let count = ref 0 and fallbacks = ref 0 and pos = ref first in
      while !pos < last do
        let want = min (1 lsl 22) (last - !pos) in
        let n = In_channel.really_input ic buf 0 want |> Option.fold ~none:0 ~some:(fun () -> want) in
        let n = if !pos + n < last && Bytes.get buf (n-1) <> '\n' then begin
            let rest = Option.value ~default:"" (In_channel.input_line ic) in
            Bytes.blit_string rest 0 buf n (String.length rest);
            Bytes.set buf (n + String.length rest) '\n';
            n + String.length rest + 1 end else n in
        let block = Record.{data = buf; length = n} in
        let rec loop i =
          if i < n then begin
            let #(r,next) = Record.next block ~scratch i in
            (match r with Record.Json _ | Invalid _ -> incr fallbacks | _ -> ());
            incr count; loop next
          end in
        loop 0;
        Buffer.reset scratch;
        pos := !pos + n
      done;
      (!count, !fallbacks)) in
  let results = Parallel.init ~jobs ~grain:1 pieces parse in
  let count = Iarray.fold_left (fun a (c,_) -> a + c) 0 results
  and fallbacks = Iarray.fold_left (fun a (_,f) -> a + f) 0 results in
  Printf.printf "%d records (%d through JSON) parsed on %d domains in %.3fs\n"
    count fallbacks jobs (Unix.gettimeofday () -. start)
