(* The canonical application record accounts for most lines in large
   leanexport files. Decode it without allocating a JSON tree. Every other
   layout (including different object key order) uses the ordinary parser. *)
type t = Application of int * int * int | Json of Yojson.Basic.t | Invalid of string

exception Fallback

let number s start =
  let rec loop i acc =
    if i >= String.length s || i - start > 16 then raise Fallback;
    match s.[i] with
    | '0'..'9' as c -> loop (i+1) (acc * 10 + Char.code c - 48)
    | _ ->
        if i = start || (i > start+1 && s.[start] = '0') then raise Fallback;
        #(acc,i)
  in loop start 0

let after s pos pattern =
  let n = String.length pattern in
  if pos + n > String.length s then raise Fallback;
  for i = 0 to n-1 do
    if s.[pos+i] <> pattern.[i] then raise Fallback
  done;
  pos + n

let decode s =
  let json () =
    try Json (Yojson.Basic.from_string s) with Yojson.Json_error s -> Invalid s
  in
  let prefix = {|{"app":{"arg":|} in
  if not (String.starts_with ~prefix s) then json () else
  try
    let #(arg,i) = number s (String.length prefix) in
    let #(fn,j) = number s (after s i {|,"fn":|}) in
    let #(id,k) = number s (after s j {|},"ie":|}) in
    if after s k "}" <> String.length s then raise Fallback;
    Application (id,fn,arg)
  with Fallback -> json ()

(* Decode blocks in parallel. Only the caller resolves references, in
   file order. It consumes the previous batch while the workers decode
   the next, then joins them. No line buffer escapes a batch. *)
let iter ~jobs next emit =
  let grain = 256 in
  let lines = Array.make 16384 "" in
  let rec read i =
    if i = Array.length lines then i else
    match next () with
    | None -> i
    | Some s -> lines.(i) <- s; read (i+1)
  in
  let block n k =
    let #(first,stop) = Parallel.range ~grain n k in
    Iarray.init (stop-first) (fun i -> decode lines.(first+i))
  in
  Parallel.with_workers (fun dispatch ->
    let pending = ref [: :] and line = ref 0 in
    let flush () =
      Iarray.iter (Iarray.iter (fun r -> incr line; emit !line r)) !pending;
      pending := [: :]
    in
    let pool n work = dispatch n ~main:(fun () -> flush (); work ()) work in
    let rec loop () =
      let n = read 0 in
      if n = 0 then flush () else begin
        let records = Parallel.init ~pool ~jobs ~grain:1 (Parallel.chunks ~grain n) (block n) in
        (* A single worker runs inline, without submitting to the pool. *)
        flush ();
        pending := records;
        loop ()
      end
    in
    loop ())
