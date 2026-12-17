(* Lean 4.37 compacted regions (OLEAN_VERSION 4). Based on slean-olean/writer.rs and
   Lean's object_compactor. A worker writes a child-first segment using
   local byte offsets. Only the recorded pointer slots need relocation. *)
let fail = Compact.fail
let word = Int64.of_int
let box n =
  if n < 0 then fail "negative compacted scalar";
  Int64.logor (Int64.shift_left (word n) 1) 1L

type t = {
  data : Buffer.t;
  origin : int64;
  pointers : int Dynarray.t;
  shared : (int * int64 list * string,int64) Hashtbl.t;
  strings : (string,int64) Hashtbl.t;
}

let create ?(origin=0L) () =
  {data=Buffer.create 4096;origin;pointers=Dynarray.create ();
   shared=Hashtbl.create 256;strings=Hashtbl.create 64}

let position h = Int64.add h.origin (word (Buffer.length h.data))
let raw h w = Buffer.add_int64_le h.data w
let field h w =
  if h.origin = 0L && Int64.logand w 1L = 0L then
    Dynarray.add_last h.pointers (Buffer.length h.data);
  raw h w

let header h size fields tag =
  if fields > 255 || size > 65535 then fail "oversized compacted object";
  let addr = position h in
  Buffer.add_int32_le h.data 0l;
  Buffer.add_uint16_le h.data size;
  Buffer.add_uint8 h.data fields;
  Buffer.add_uint8 h.data tag;
  addr

let round n = (n+7) land (-8)
let pad h n = Buffer.add_string h.data (String.make (round n - n) '\000')
let scalar x = let b = Bytes.create 8 in Bytes.set_int64_le b 0 x; Bytes.to_string b
let flags xs = String.init (List.length xs) (fun i -> Char.chr (List.nth xs i))

let ctor h ?(extra="") tag args =
  if tag > 243 then fail "invalid constructor tag";
  let key = tag,args,extra in
  match Hashtbl.find_opt h.shared key with
  | Some addr -> addr
  | None ->
      let n = List.length args and k = String.length extra in
      let addr = header h (8+8*n+round k) n tag in
      List.iter (field h) args;
      Buffer.add_string h.data extra;
      pad h k;
      Hashtbl.add h.shared key addr;
      addr

let list h xs = List.fold_left (fun acc p -> ctor h 1 [p;acc]) 1L (List.rev xs)
let array h xs =
  let n = word (List.length xs) in
  let addr = header h 1 0 246 in
  raw h n; raw h n;
  List.iter (field h) xs;
  addr

let string h s =
  match Hashtbl.find_opt h.strings s with
  | Some addr -> addr
  | None ->
      let rec count i acc =
        if i = String.length s then acc else
        let u = String.get_utf_8_uchar s i in
        if not (Uchar.utf_decode_is_valid u) then fail "invalid UTF-8 in module";
        count (i + Uchar.utf_decode_length u) (acc+1) in
      let n = String.length s + 1 in
      let addr = header h 1 0 249 in
      raw h (word n); raw h (word n); raw h (word (count 0 0));
      Buffer.add_string h.data s; Buffer.add_char h.data '\000'; pad h n;
      Hashtbl.add h.strings s addr;
      addr

(* GMP stores the sign in the count of used limbs. A large Int can
   have a magnitude small enough to be a scalar when used as a Nat. *)
let bignum h z =
  let limbs = Z.to_bits (Z.abs z) in
  let count = round (String.length limbs) / 8 in
  if count > Int32.to_int Int32.max_int then fail "GMP limb count out of range";
  let addr = header h (Compact.gmp_header_size count) 0 250 in
  let n = Int32.of_int count in
  Buffer.add_int32_le h.data n;
  Buffer.add_int32_le h.data (if Z.sign z < 0 then Int32.neg n else n);
  field h (Int64.add addr 24L);
  Buffer.add_string h.data limbs; pad h (String.length limbs);
  addr

let nat h z =
  if Z.sign z < 0 then fail "negative natural number";
  if Z.numbits z <= 63 then Int64.logor (Int64.shift_left (Z.to_int64 z) 1) 1L
  else bignum h z

type segment = { bytes : bytes; fixups : int iarray }
let finish h =
  {bytes=Buffer.to_bytes h.data;
   fixups=Iarray.init (Dynarray.length h.pointers) (Dynarray.get h.pointers)}

let relocate s origin =
  Iarray.iter (fun i ->
    Bytes.set_int64_le s.bytes i (Int64.add origin (Bytes.get_int64_le s.bytes i))) s.fixups

(* Lean 4.37 module.cpp (OLEAN_VERSION 4): the 88-byte header, then
   data_size, the compacted data (the root pointer, then the objects)
   and a trailer of closure offsets and libraries, both empty here. A
   region's objects start at [origin base]. *)
let origin base = Int64.add base 104L

(* Write a region whose objects, written by [objects], end at address
   [stop]. Return the base address of a following part: Lean maps each
   part at the next 64 KiB boundary after the bytes it reserved. *)
let output oc ~base ~root ~stop objects =
  let b = Bytes.make 104 '\000' in
  Bytes.blit_string "olean\004\001" 0 b 0 7;
  Bytes.blit_string Compact.version 0 b 7 (String.length Compact.version);
  Bytes.blit_string Compact.commit 0 b 40 40;
  Bytes.set_int64_le b 80 base;
  Bytes.set_int64_le b 88 (Int64.sub stop (Int64.add base 96L));
  Bytes.set_int64_le b 96 root;
  output_bytes oc b;
  objects ();
  (* No closure offsets, no libraries: two 32-bit counts. *)
  output_bytes oc (Bytes.make 8 '\000');
  Int64.logand (Int64.add (Int64.add stop 8L) 65535L) (-65536L)
