(* Blocks end on a record boundary. A stream's are filled one after the
   other by the coordinator. Of a file every worker can fetch the block
   with a given number, into the bytes given if they are enough. *)
type t =
  | Stream of (bytes -> Record.block)
  | File of { count : int; block : int -> bytes -> Record.block }

let block_size = 64 * 1024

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

let channel ic = Stream (fun buf ->
  let n = input ic buf 0 block_size in
  if n = 0 || Bytes.get buf (n-1) = '\n' then Record.{data=buf; length=n}
  else
    let rest = try input_line ic with End_of_file -> "" in
    append buf n rest 0 (String.length rest))

let string s =
  let pos = ref 0 and len = String.length s in
  Stream (fun buf ->
    let start = !pos in
    let stop =
      if len - start <= block_size then len else
      match String.index_from_opt s (start+block_size-1) '\n' with
      | Some i -> i+1
      | None -> len in
    pos := stop;
    append buf 0 s start (stop-start))

(* Block [k] has the lines that start in the [k]th part of the file: none,
   if one long line covers it. Only the block a line starts in looks
   further than its own part for the line's end. *)
let file ~size read =
  let ending data from until =
    let rec go i = if i = until then -1 else if Bytes.get data i = '\n' then i + 1 else go (i + 1) in
    go from in
  let step = 256 in
  (* The first line that starts in [at, until), or [until]. *)
  let rec first probe at until =
    if at >= until then until else begin
      let n = min step (until - at) in
      read probe 0 n (at - 1);
      let i = ending probe 0 n in
      if i >= 0 then at - 1 + i else first probe (at + n) until
    end in
  (* Read on until the line begun in [data] ends. *)
  let rec complete data n at step =
    let more = min step (size - at) in
    if more = 0 then Record.{data; length=n} else begin
      let data = if n + more <= Bytes.length data then data
        else Bytes.extend data 0 (max (Bytes.length data) more) in
      read data n more at;
      let i = ending data n (n + more) in
      if i >= 0 then Record.{data; length=i} else complete data (n + more) (at + more) (2 * step)
    end in
  let block k buf =
    let at = k * block_size in
    let stop = min size (at + block_size) in
    let start = if k = 0 then 0 else first (Bytes.create step) at stop in
    if start = stop then Record.{data=buf; length=0} else begin
      let n = stop - start in
      read buf 0 n start;
      if Bytes.get buf (n-1) = '\n' then Record.{data=buf; length=n}
      else complete buf n stop step
    end in
  File { count = (size + block_size - 1) / block_size; block }

(* Each block has one writer. Only the decoded records survive the
   join, so the bytes and JSON scratch can be reused immediately. *)
let decode (buf : Record.block) (scratch,records) =
  let rec loop start =
    if start < buf.length then begin
      let #(item,next) = Record.next buf ~scratch start in
      Dynarray.add_last records (Record.boxed buf item);
      loop next
    end in
  loop 0;
  Buffer.reset scratch;
  records

(* Two sets of input buffers and two of per-block states alternate.
   While workers decode one batch, the coordinator consumes the batch
   before it, in file order, and fills the other buffers with the next
   batch if it comes from a stream; then it helps decode. A file's next
   batch is fetched by all of them, after the decoding. [decode] runs on a worker and owns its
   block's state; [consume] runs on the coordinator. [joined] sees each
   batch on the coordinator as soon as it is decoded, before the next
   starts. [aside] runs once beside the decoding of each batch, on
   whichever domain takes the batch's first block, so beside the
   consuming of the batch before as well. *)
let pipeline ?prepare ?(joined=ignore) ?(aside=ignore) ~jobs source ~state ~decode ~consume =
  let size = 64 in
  let buffers () = Array.init size (fun _ -> lazy (Bytes.create (2 * block_size))) in
  let input = [| buffers (); buffers () |]
  and blocks = Array.init 2 (fun _ -> Array.make size Record.{data=Bytes.empty; length=0}) in
  (* Fill one set from a stream; the number of blocks, zero at the end. *)
  let read fill set =
    let rec go i =
      if i = size then i else
      let b = fill (Lazy.force input.(set).(i)) in
      blocks.(set).(i) <- b;
      if b.Record.length = 0 then i else go (i+1) in
    go 0 in
  let fetched = ref 0 in
  (* The number of blocks of a file that come next, and how to fetch one
     of them into a set. *)
  let next = function
    | Stream _ -> 0,(fun _ _ -> ())
    | File {count; block} ->
        let first = !fetched in
        let n = min size (count - first) in
        fetched := first + n;
        n,(fun set i -> blocks.(set).(i) <- block (first + i) (Lazy.force input.(set).(i))) in
  let states () = Array.init size (fun _ -> lazy (state ())) in
  Parallel.with_workers (fun dispatch ->
    let pending = ref [: :] in
    let flush () = Iarray.iter consume !pending; pending := [: :] in
    let rec loop set n active spare =
      if n = 0 then flush () else begin
        Option.iter (fun prepare ->
          prepare n (fun i -> blocks.(set).(i), Lazy.force active.(i))) prepare;
        let coming,fetch = next source in
        let ahead = ref (-1) in
        let prepare () =
          flush ();
          ahead := (match source with Stream fill -> read fill (1 - set) | File _ -> coming) in
        let pool k work = dispatch k ~main:(fun () -> prepare (); work ()) work in
        let block k =
          if k = 0 then aside ();
          decode blocks.(set).(k) (Lazy.force active.(k)) in
        let decoded = Parallel.init ~pool ~jobs ~grain:1 (n + coming) (fun k ->
          if k < n then Some (block k) else (fetch (1 - set) (k - n); None)) in
        let results = Iarray.init n (fun k -> Option.get (Iarray.get decoded k)) in
        (* A single worker runs inline, without submitting to the pool. *)
        if !ahead < 0 then prepare ();
        joined results;
        pending := results;
        loop (1 - set) !ahead spare active
      end in
    let first = match source with
      | Stream fill -> read fill 0
      | File _ -> let n,fetch = next source in for i = 0 to n - 1 do fetch 0 i done; n in
    loop 0 first (states ()) (states ()))

(* Every record, numbered by line, in file order. *)
let iter ~jobs source emit =
  let line = ref 0 in
  pipeline ~jobs source ~state:(fun () -> Buffer.create 256, Dynarray.create ())
    ~decode ~consume:(fun records ->
      Dynarray.iter (fun r -> incr line; emit !line r) records;
      Dynarray.clear records)
