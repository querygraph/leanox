(* Data-only reader for Lean 4.36 compacted regions, following
   src/library/module.cpp and slean-olean/{header,image,module}.rs.
   Absolute addresses are keys into immutable strings, never host pointers.
   Skip executable closure tables and extension payloads entirely. *)
let fail fmt = Printf.ksprintf failwith fmt
let version = "4.36.0"
let commit = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"

type part = {
  data : string;
  base : int;
  first : int;
  limit : int;
  root : int;
  gmp : bool;
}
type image = part list

let word data offset =
  let x = String.get_int64_le data offset in
  if x < 0L || x > Int64.of_int max_int then fail "word out of range at byte %d" offset;
  Int64.to_int x

let part path =
  (* One read of the known size: input_all grows its buffer by copying. *)
  let data = In_channel.with_open_bin path (fun ic ->
    match In_channel.really_input_string ic (Int64.to_int (In_channel.length ic)) with
    | Some s -> s
    | None -> fail "truncated %s" path) in
  let size = String.length data in
  if size < 96 || String.sub data 0 5 <> "olean" then fail "invalid olean header in %s" path;
  let flags = String.get_uint8 data 6 in
  if flags > 1 then fail "unsupported olean flags in %s" path;
  if String.sub data 7 33 <> version ^ String.make (33-String.length version) '\000'
     || String.sub data 40 40 <> commit then fail "expected Lean %s (%s) in %s" version commit path;
  let base = word data 80 in
  if base land 7 <> 0 || base > max_int - size then fail "invalid base address in %s" path;
  let start,limit = match String.get_uint8 data 5 with
    | 2 -> 88,size
    | 3 ->
        let len = word data 88 in
        if len > size-100 then fail "truncated v3 region in %s" path;
        let count = Int32.to_int (String.get_int32_le data (96+len)) in
        if count < 0 || count > (size-100-len)/8 then fail "invalid closure table in %s" path;
        96,96+len
    | n -> fail "unsupported olean version %d in %s" n path in
  let first = start+8 in
  if limit < first || limit land 7 <> 0 then fail "misaligned olean data in %s" path;
  let root = word data start in
  {data;base;first;limit;root;gmp=flags=1}

type obj = { region : part; pos : int; tag : int; fields : int; size : int }

let rec locate img ptr = match img with
  | [] -> fail "address outside compacted regions: 0x%x" ptr
  | p::rest ->
      let i = ptr - p.base in
      if i < p.first || i > p.limit-8 then locate rest ptr
      else if i land 7 <> 0 then fail "unaligned object address 0x%x" ptr
      else
        let tag = String.get_uint8 p.data (i+7) and fields = String.get_uint8 p.data (i+6) in
        let size = String.get_uint16_le p.data (i+4) in
        if tag <= 243 && (size < 8+8*fields || size > p.limit-i) then
          fail "invalid constructor size at 0x%x" ptr;
        {region=p;pos=i;tag;fields;size}

let address o = o.region.base + o.pos
let check o tag fields =
  if o.tag <> tag || o.fields <> fields then
    fail "at 0x%x expected constructor %d/%d, got %d/%d"
      (address o) tag fields o.tag o.fields

let ctor img ptr fields =
  let o = locate img ptr in
  check o 0 fields;
  o

let pointer o offset =
  let p = word o.region.data (o.pos+offset) in
  if p land 1 = 0 && (p land 7 <> 0 || p >= address o) then
    fail "invalid child 0x%x of 0x%x" p (address o);
  p

let field o i =
  if i < 0 || i >= o.fields || o.tag > 243 then fail "invalid field at 0x%x" (address o);
  pointer o (8+8*i)

let scalar_at o off n =
  let i = 8 + 8*o.fields + off in
  if o.tag > 243 || off < 0 || i > o.size-n then fail "invalid scalar at 0x%x" (address o);
  o.pos+i

let byte o off = String.get_uint8 o.region.data (scalar_at o off 1)
let bool o off = match byte o off with
  | 0 -> false | 1 -> true | _ -> fail "invalid boolean at 0x%x" (address o)
let u32 o off =
  Int32.to_int (String.get_int32_le o.region.data (scalar_at o off 4)) land 0xffffffff

let sized o tag header width =
  let left = o.region.limit - o.pos in
  if o.tag <> tag || left < header then fail "expected tag %d at 0x%x" tag (address o);
  let len = word o.region.data (o.pos+8) and cap = word o.region.data (o.pos+16) in
  if len > cap || cap > (left-header)/width then fail "invalid length at 0x%x" (address o);
  len

let array img ptr =
  let o = locate img ptr in
  let n = sized o 246 24 8 in
  Iarray.init n (fun i -> pointer o (24+8*i))

let string img ptr =
  let o = locate img ptr in
  let n = sized o 249 32 1 in
  if n = 0 || o.region.data.[o.pos+31+n] <> '\000' then fail "invalid string at 0x%x" ptr;
  let s = String.sub o.region.data (o.pos+32) (n-1) in
  if not (String.is_valid_utf_8 s) then fail "invalid UTF-8 at 0x%x" ptr;
  s

let list img f ptr =
  let rec loop acc p =
    if p = 1 then List.rev acc else
    let o = locate img p in
    check o 1 2;
    let x = f (field o 0) in
    loop (x::acc) (field o 1) in
  loop [] ptr

let small o i =
  let p = field o i in
  if p land 1 = 0 || p lsr 1 > 0xffffffff then fail "expected small Nat at 0x%x" (address o);
  p lsr 1

(* Scalar Nat can occupy all 63 payload bits, including those above
   max_int. Read that field before converting pointer words to int. *)
let rec literal_nat img lit =
  let bits = String.get_int64_le lit.region.data (lit.pos+8) in
  if Int64.logand bits 1L = 1L then Z.of_int64 (Int64.shift_right_logical bits 1) else
  let ptr = field lit 0 in
  let n = bignum img ptr in
  if Z.sign n < 0 then fail "negative Nat literal at 0x%x" ptr;
  n

(* A big number object, in GMP's layout or Lean's own: a sign and a
   magnitude in limbs. *)
and bignum img ptr =
  let o = locate img ptr in
  let p = o.region in
  if o.tag <> 250 || o.size < 24 || o.size > p.limit-o.pos then fail "invalid bignum at 0x%x" ptr;
  let off,len,negative = if p.gmp then begin
      let n = Int32.to_int (String.get_int32_le p.data (o.pos+12)) in
      if n = 0 || abs n > (o.size-24)/8 || word p.data (o.pos+16) <> ptr+24 then
        fail "invalid GMP bignum at 0x%x" ptr;
      24,8*abs n,n < 0
    end else begin
      let sign = p.data.[o.pos+8] in
      if o.size < 32 || (sign <> '\000' && sign <> '\001') then fail "invalid bignum at 0x%x" ptr;
      let n = word p.data (o.pos+16) in
      if n > (o.size-32)/4 then fail "bignum overflow at 0x%x" ptr;
      32,4*n,sign = '\001'
    end in
  let m = Z.of_bits (String.sub p.data (o.pos+off) len) in
  if negative then Z.neg m else m

let open_module path =
  let main = part path in
  let root = ctor [main] main.root 5 in
  if not (bool root 0) then [main],root else
  let server = part (path ^ ".server") in
  let private_ = part (path ^ ".private") in
  if server.base < main.base + String.length main.data ||
     private_.base < server.base + String.length server.data then fail "overlapping olean parts";
  let image = [private_;server;main] in
  ignore (ctor [server;main] server.root 5);
  image,ctor image private_.root 5
