(* Each version owns an immutable prefix. Exactly one child can take the
   next byte in the same buffer. Other children copy the published prefix,
   never the suffix that a different domain might still be writing. *)
type t =
  | Flat of string
  | Prefix of {
      data : bytes;
      length : int;
      mutable claimed : bool [@atomic];
      mutable snapshot : string or_null [@atomic];
    }

let of_string s = Flat s
let length = function Flat s -> String.length s | Prefix p -> p.length

let get v i = match v with
  | Flat s -> s.[i]
  | Prefix p ->
      if i >= p.length then invalid_arg "ByteArray.get";
      Bytes.get p.data i

(* I/O, hashing and region export need an exact immutable string. Readers
   racing to materialize it all compute the same bytes. *)
let to_string = function
  | Flat s -> s
  | Prefix p ->
      match p.snapshot with
      | This s -> s
      | Null ->
          let s = Bytes.sub_string p.data 0 p.length in
          p.snapshot <- This s;
          s

let push v byte =
  let n = length v in
  let data = match v with
    | Prefix p when n < Bytes.length p.data &&
        Atomic.Loc.compare_and_set [%atomic.loc p.claimed] false true -> p.data
    | _ ->
        if n = Sys.max_string_length then invalid_arg "ByteArray.push";
        let extra = min (Sys.max_string_length - n) (max 16 n) in
        let buf = Bytes.create (n + extra) in
        (match v with
         | Flat s -> Bytes.blit_string s 0 buf 0 n
         | Prefix p -> Bytes.blit p.data 0 buf 0 n);
        buf in
  Bytes.set data n byte;
  Prefix {data; length = n + 1; claimed = false; snapshot = Null}
