(* Blocks end on a record boundary. The coordinator fills them,
   workers only read them and the next fill waits for every worker. *)
type t = bytes -> Record.block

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
   batch; then it helps decode. [decode] runs on a worker and owns its
   block's state; [consume] runs on the coordinator. [joined] sees each
   batch on the coordinator as soon as it is decoded, before the next
   starts. [aside] runs once beside the decoding of each batch, on
   whichever domain takes the batch's first block, so beside the
   consuming of the batch before as well. *)
let pipeline ?prepare ?(joined=ignore) ?(aside=ignore) ~jobs fill ~state ~decode ~consume =
  let size = 64 in
  let buffers () = Array.init size (fun _ -> lazy (Bytes.create (2 * block_size))) in
  let input = [| buffers (); buffers () |]
  and blocks = Array.init 2 (fun _ -> Array.make size Record.{data=Bytes.empty; length=0}) in
  (* Fill one set; the number of blocks read, zero at the end. *)
  let read set =
    let rec go i =
      if i = size then i else
      let b = fill (Lazy.force input.(set).(i)) in
      blocks.(set).(i) <- b;
      if b.length = 0 then i else go (i+1) in
    go 0 in
  let states () = Array.init size (fun _ -> lazy (state ())) in
  Parallel.with_workers (fun dispatch ->
    let pending = ref [: :] in
    let flush () = Iarray.iter consume !pending; pending := [: :] in
    let rec loop set n active spare =
      if n = 0 then flush () else begin
        Option.iter (fun prepare ->
          prepare n (fun i -> blocks.(set).(i), Lazy.force active.(i))) prepare;
        let ahead = ref (-1) in
        let prepare () = flush (); ahead := read (1 - set) in
        let pool k work = dispatch k ~main:(fun () -> prepare (); work ()) work in
        let block k =
          if k = 0 then aside ();
          decode blocks.(set).(k) (Lazy.force active.(k)) in
        let results = Parallel.init ~pool ~jobs ~grain:1 n block in
        (* A single worker runs inline, without submitting to the pool. *)
        if !ahead < 0 then prepare ();
        joined results;
        pending := results;
        loop (1 - set) !ahead spare active
      end in
    loop 0 (read 0) (states ()) (states ()))

(* Every record, numbered by line, in file order. *)
let iter ~jobs fill emit =
  let line = ref 0 in
  pipeline ~jobs fill ~state:(fun () -> Buffer.create 256, Dynarray.create ())
    ~decode ~consume:(fun records ->
      Dynarray.iter (fun r -> incr line; emit !line r) records;
      Dynarray.clear records)
