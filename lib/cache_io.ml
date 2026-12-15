(* Byte offsets throughout. Parallel workers use positional I/O on the
   same descriptor. Only the coordinator uses the seek-based helpers. *)
external pread : Unix.file_descr -> Ints.t -> int -> int -> int -> unit = "leanox_pread"
external pwrite : Unix.file_descr -> Ints.t -> int -> int -> int -> unit = "leanox_pwrite"
external hash_file : Unix.file_descr -> int -> int -> int = "leanox_hash_file"
external map_into : Ints.t -> Unix.file_descr -> int -> int -> bool = "leanox_map_into"

(* The hash of a range of the file, in parallel pieces. *)
let hash ~jobs fd at len =
  let piece = 1 lsl 24 in
  let n = (len + piece - 1) / piece in
  let hs = Parallel.init ~jobs ~grain:1 n (fun i -> hash_file fd (at + i * piece) (min piece (len - i * piece))) in
  Iarray.fold_left (fun h x -> (h * 1000003 + x) land max_int) len hs

let read_all fd at len =
  let b = Bytes.create len in
  ignore (Unix.lseek fd at Unix.SEEK_SET);
  let rec go i = if i < len then begin
      let r = Unix.read fd b i (len - i) in
      if r = 0 then raise End_of_file; go (i + r) end in
  go 0; b

let write_all fd (b : Bytes.t) at =
  let n = Bytes.length b in
  ignore (Unix.lseek fd at Unix.SEEK_SET);
  if Unix.write fd b 0 n <> n then failwith "short write"
