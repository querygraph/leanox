(* Blocks end on a record boundary. The coordinator fills them,
   workers only read them and the next fill waits for every worker. *)
type t = Buffer.t -> unit

let block_size = 16 * 1024

let channel ic buf =
  try
    Buffer.add_channel buf ic block_size;
    if Buffer.nth buf (block_size-1) <> '\n' then
      Buffer.add_string buf (input_line ic)
  with End_of_file -> () (* Buffer keeps the partial read. *)

let string s =
  let pos = ref 0 and len = String.length s in
  fun buf ->
    let start = !pos in
    let stop =
      if len - start <= block_size then len else
      match String.index_from_opt s (start+block_size-1) '\n' with
      | Some i -> i+1
      | None -> len in
    Buffer.add_substring buf s start (stop-start);
    pos := stop

(* A worker owns its result until the batch joins. No string kept by
   the decoder refers to the input buffer. Only the coordinator reads
   the completed arrays, in order. *)
let decode buf =
  let len = Buffer.length buf in
  let rec newline i =
    if i = len || Buffer.nth buf i = '\n' then i else newline (i+1) in
  let records = Dynarray.create () in
  Dynarray.ensure_capacity records 256;
  let rec loop start =
    if start < len then begin
      let stop = newline start in
      Dynarray.add_last records (Record.decode (Buffer.sub buf start (stop-start)));
      loop (stop+1)
    end in
  loop 0;
  records

(* Keep the previous batch in file order for the coordinator to
   resolve while the workers decode the next batch. *)
let iter ~jobs fill emit =
  let blocks = Array.init 64 (fun _ -> lazy (Buffer.create (2 * block_size))) in
  let rec read i =
    if i = Array.length blocks then i else
    let buf = Lazy.force blocks.(i) in
    Buffer.reset buf;
    fill buf;
    if Buffer.length buf = 0 then i else read (i+1)
  in
  let block k = decode (Lazy.force blocks.(k)) in
  Parallel.with_workers (fun dispatch ->
    let pending = ref [: :] and line = ref 0 in
    let flush () =
      Iarray.iter (Dynarray.iter (fun r -> incr line; emit !line r)) !pending;
      pending := [: :]
    in
    let pool n work = dispatch n ~main:(fun () -> flush (); work ()) work in
    let rec loop () =
      let n = read 0 in
      if n = 0 then flush () else begin
        let records = Parallel.init ~pool ~jobs ~grain:1 n block in
        (* A single worker runs inline, without submitting to the pool. *)
        flush ();
        pending := records;
        loop ()
      end
    in
    loop ())
