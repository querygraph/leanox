(* Blocks end on a record boundary. The coordinator fills them,
   workers only read them and the next fill waits for every worker. *)
type t = bytes -> Record.block

let block_size = 16 * 1024

(* Keep oversized records only until this batch joins. *)
let append buf n s pos len =
  let length = n + len in
  let data = if length <= Bytes.length buf then buf else begin
    let data = Bytes.create length in
    Bytes.blit buf 0 data 0 n;
    data
  end in
  Bytes.blit_string s pos data n len;
  Record.{data; length}

let channel ic buf =
  let n = input ic buf 0 block_size in
  if n = 0 || Bytes.get buf (n-1) = '\n' then Record.{data=buf; length=n}
  else
    let rest = try input_line ic with End_of_file -> "" in
    append buf n rest 0 (String.length rest)

let string s =
  let pos = ref 0 and len = String.length s in
  fun buf ->
    let start = !pos in
    let stop =
      if len - start <= block_size then len else
      match String.index_from_opt s (start+block_size-1) '\n' with
      | Some i -> i+1
      | None -> len in
    pos := stop;
    append buf 0 s start (stop-start)

(* Each block has one writer. Only the decoded records survive the
   join, so the bytes and JSON scratch can be reused immediately. *)
let decode (buf : Record.block) (scratch,records) =
  let rec loop start =
    if start < buf.length then begin
      let #(record,next) = Record.next buf ~scratch start in
      Dynarray.add_last records record;
      loop next
    end in
  loop 0;
  Buffer.reset scratch;
  records

(* Alternate two sets of output buffers. While workers fill one, the
   coordinator consumes the other in file order and releases its
   records. Swap only after both have finished. *)
let iter ~jobs fill emit =
  let buffers = Array.init 64 (fun _ -> lazy (Bytes.create (2 * block_size))) in
  let batch () = Array.init (Array.length buffers) (fun _ ->
    lazy (Buffer.create 256, Dynarray.create ())) in
  let blocks = Array.make (Array.length buffers) Record.{data=Bytes.empty; length=0} in
  let rec read i =
    if i = Array.length blocks then i else
    let b = fill (Lazy.force buffers.(i)) in
    blocks.(i) <- b;
    if b.length = 0 then i else read (i+1)
  in
  Parallel.with_workers (fun dispatch ->
    let pending = ref [: :] and line = ref 0 in
    let flush () =
      Iarray.iter (fun records ->
        Dynarray.iter (fun r -> incr line; emit !line r) records;
        Dynarray.clear records) !pending;
      pending := [: :]
    in
    let pool n work = dispatch n ~main:(fun () -> flush (); work ()) work in
    let rec loop active spare =
      let n = read 0 in
      if n = 0 then flush () else begin
        let block k = decode blocks.(k) (Lazy.force active.(k)) in
        let records = Parallel.init ~pool ~jobs ~grain:1 n block in
        (* A single worker runs inline, without submitting to the pool. *)
        flush ();
        pending := records;
        loop spare active
      end
    in
    loop (batch ()) (batch ()))
