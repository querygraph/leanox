(* Data-only reader for Lean's compacted regions, following
   src/library/module.cpp and slean-olean/{header,image,module}.rs.
   Absolute addresses are keys into read-only mapped files, never host pointers.
   Skip executable closure tables and extension payloads entirely. *)
let fail fmt = Printf.ksprintf failwith fmt

(* The Lean releases whose files are read. A file names its release and
   commit, and is refused when it is of another: the layout of what it
   holds changes without notice. [layout] is Lean's OLEAN_VERSION. *)
type release = { version : string; commit : string; layout : int; edition : Edition.t }

(* The release that LeanOx's own front end implements and writes. The
   kernel also checks the files of the others. *)
let target = { version = "4.37.0"; commit = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d";
               layout = 4; edition = Lean_4_37 }
let version = target.version and commit = target.commit
let releases = [target;
  { version = "4.38.0-rc1"; commit = "4b0b4e960f459d46bcc702df65fcda065cba602f";
    layout = 5; edition = Lean_4_38 }]

(* A part's bytes: the file mapped read-only, as Lean maps it. Every
   read goes through the readers below, which check bounds exactly as
   String's did (Invalid_argument past the end), so the kernel's loader
   and the IR runtime read the same way. Mapped pages are the page
   cache's: they leave the heap alone and go when the part is dropped. *)
type data = (char,Bigarray.int8_unsigned_elt,Bigarray.c_layout) Bigarray.Array1.t

external get16 : data -> int -> int = "%caml_bigstring_get16"
external get32 : data -> int -> int32 = "%caml_bigstring_get32"
external get64 : data -> int -> int64 = "%caml_bigstring_get64"
external swap16 : int -> int = "%bswap16"
external swap32 : int32 -> int32 = "%bswap_int32"
external swap64 : int64 -> int64 = "%bswap_int64"

let size (d : data) = Bigarray.Array1.dim d
let[@inline] u8 (d : data) i = Char.code (Bigarray.Array1.get d i)
let[@inline] u16 d i = if Sys.big_endian then swap16 (get16 d i) else get16 d i
let[@inline] i32 d i = if Sys.big_endian then swap32 (get32 d i) else get32 d i
let[@inline] i64 d i = if Sys.big_endian then swap64 (get64 d i) else get64 d i

(* A copy of LEN bytes at OFF, for what needs a string of its own. *)
let sub (d : data) off len =
  if off < 0 || len < 0 || off > size d - len then invalid_arg "Compact.sub";
  let b = Bytes.create len in
  for i = 0 to len-1 do Bytes.unsafe_set b i (Bigarray.Array1.unsafe_get d (off+i)) done;
  Bytes.unsafe_to_string b
let contents d = sub d 0 (size d)

let map path =
  match Unix.openfile path [O_RDONLY; O_CLOEXEC] 0 with
  | exception Unix.Unix_error (e,_,_) -> raise (Sys_error (path ^ ": " ^ Unix.error_message e))
  | fd ->
      Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
        Bigarray.array1_of_genarray (Unix.map_file fd Bigarray.char Bigarray.c_layout false [|-1|]))

(* Unmap now, not when the GC finds the mapping unreachable: it does
   not count mapped bytes, so it may keep them for the whole run. The
   data is left empty and every later read fails cleanly. Only the
   owner of an image may release it, once nothing else reads it. *)
external unmap : data -> unit = "leanox_unmap" [@@noalloc]

type part = {
  path : string;
  data : data;
  base : int;
  first : int;
  limit : int;
  root : int;
  release : release;
  gmp : bool;   (* bignums as GMP lays them out, up to layout 4 *)
}
type image = part list
let release (img : image) = List.iter (fun p -> unmap p.data) img

(* Keep an image mapped but give back its resident pages, for an owner
   that reads it again later and seldom: mapped pages that were read
   count in the resident size until the system needs them. Pages that
   cannot be given back stay. *)
external drop_pages : data -> bool = "leanox_drop" [@@noalloc]
let drop (img : image) = List.iter (fun p -> ignore (drop_pages p.data)) img

let word data offset =
  let x = i64 data offset in
  if x < 0L || x > Int64.of_int max_int then fail "word out of range at byte %d" offset;
  Int64.to_int x

let part path =
  let data = map path in
  let size = size data in
  if size < 96 || sub data 0 5 <> "olean" then fail "invalid olean header in %s" path;
  let flags = u8 data 6 in
  if flags > 1 then fail "unsupported olean flags in %s" path;
  let release =
    let named r = sub data 7 33 = r.version ^ String.make (33-String.length r.version) '\000'
                  && sub data 40 40 = r.commit in
    match List.find_opt named releases with
    | Some r -> r
    | None -> fail "expected Lean %s in %s" (String.concat " or " (List.map (fun r -> r.version) releases)) path in
  let base = word data 80 in
  if base land 7 <> 0 || base > max_int - size then fail "invalid base address in %s" path;
  (* Since OLEAN_VERSION 4: data_size, the data (root first), then the
     closure table, whose count must fit in the remaining bytes. *)
  if u8 data 5 <> release.layout then fail "unsupported olean version %d in %s" (u8 data 5) path;
  let len = word data 88 in
  if len > size-100 then fail "truncated region in %s" path;
  let count = Int32.to_int (i32 data (96+len)) in
  if count < 0 || count > (size-100-len)/8 then fail "invalid closure table in %s" path;
  let start,limit = 96,96+len in
  let first = start+8 in
  if limit < first || limit land 7 <> 0 then fail "misaligned olean data in %s" path;
  let root = word data start in
  {path;data;base;first;limit;root;release;gmp=flags=1}

(* A file that only LeanOx's own Lean can read. *)
let target_part path =
  let p = part path in
  if p.release != target then fail "expected Lean %s in %s" version path;
  p

(* The release an image's files are of. *)
let origin (img : image) = match img with
  | p::_ -> p.release
  | [] -> invalid_arg "Compact.origin"

type obj = { region : part; pos : int; tag : int; fields : int; size : int }

let rec locate img ptr = match img with
  | [] -> fail "address outside compacted regions: 0x%x" ptr
  | p::rest ->
      let i = ptr - p.base in
      if i < p.first || i > p.limit-8 then locate rest ptr
      else if i land 7 <> 0 then fail "unaligned object address 0x%x" ptr
      else
        let tag = u8 p.data (i+7) and fields = u8 p.data (i+6) in
        let size = u16 p.data (i+4) in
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

let[@inline] field_offset o i =
  if i < 0 || i >= o.fields || o.tag > 243 then fail "invalid field at 0x%x" (address o);
  8+8*i

let field o i = pointer o (field_offset o i)

let scalar_at o off n =
  let i = 8 + 8*o.fields + off in
  if o.tag > 243 || off < 0 || i > o.size-n then fail "invalid scalar at 0x%x" (address o);
  o.pos+i

let byte o off = u8 o.region.data (scalar_at o off 1)
let bool o off = match byte o off with
  | 0 -> false | 1 -> true | _ -> fail "invalid boolean at 0x%x" (address o)
let u32 o off = Int32.to_int (i32 o.region.data (scalar_at o off 4)) land 0xffffffff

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
  if n = 0 || u8 o.region.data (o.pos+31+n) <> 0 then fail "invalid string at 0x%x" ptr;
  let s = sub o.region.data (o.pos+32) (n-1) in
  if not (String.is_valid_utf_8 s) then fail "invalid UTF-8 at 0x%x" ptr;
  s

let bytes img ptr =
  let o = locate img ptr in
  if o.fields <> 1 then fail "expected bytes at 0x%x" ptr;
  let n = sized o 248 24 1 in
  sub o.region.data (o.pos+24) n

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

(* The compact GMP object has a 24-byte header and 64-bit limbs.
   Lean writes only the low 16 bits of the total size to m_cs_sz.
   Always bound the full limb count against the region first. *)
let gmp_header_size limbs = (24 + 8 * limbs) land 0xffff

(* A big number object, in GMP's layout or Lean's own: a sign and a
   magnitude in limbs. *)
let bignum img ptr =
  let o = locate img ptr in
  let p = o.region in
  let available = p.limit - o.pos in
  if p.release.layout >= 5 then begin
    (* A byte array of little-endian 64-bit digits, the last not zero. *)
    let digits = bytes img ptr in
    let n = String.length digits in
    if n = 0 || n land 7 <> 0 || String.for_all ((=) '\000') (String.sub digits (n-8) 8) then
      fail "invalid bignum at 0x%x" ptr;
    Z.of_bits digits
  end else begin
  if o.tag <> 250 || available < 24 then fail "invalid bignum at 0x%x" ptr;
  let off,len,negative = if p.gmp then begin
      let capacity = Int32.to_int (i32 p.data (o.pos+8)) in
      let n = Int32.to_int (i32 p.data (o.pos+12)) in
      if n = 0 || abs n > capacity || capacity > (available-24)/8
         || o.size <> gmp_header_size capacity || word p.data (o.pos+16) <> ptr+24 then
        fail "invalid GMP bignum at 0x%x" ptr;
      24,8*abs n,n < 0
    end else begin
      if o.size < 32 || o.size > available then fail "invalid bignum at 0x%x" ptr;
      let sign = u8 p.data (o.pos+8) in
      if sign <> 0 && sign <> 1 then fail "invalid bignum at 0x%x" ptr;
      let n = word p.data (o.pos+16) in
      if n > (o.size-32)/4 then fail "bignum overflow at 0x%x" ptr;
      32,4*n,sign = 1
    end in
  let m = Z.of_bits (sub p.data (o.pos+off) len) in
  if negative then Z.neg m else m
  end

(* A Nat scalar can use all 63 payload bits. Inspect the raw word
   before converting a pointer to int. Only Int fields may hold a
   negative heap number. *)
let nat_field img o i =
  let offset = field_offset o i in
  let bits = i64 o.region.data (o.pos+offset) in
  if Int64.logand bits 1L = 1L then Z.of_int64 (Int64.shift_right_logical bits 1) else
  let ptr = pointer o offset in
  let n = bignum img ptr in
  if Z.sign n < 0 then fail "negative Nat literal at 0x%x" ptr;
  n

let literal_nat img lit = nat_field img lit 0

(* What an InductiveVal says of its type after isRec and isUnsafe. *)
let features img o = match (origin img).edition with
  | Edition.Lean_4_37 -> Edition.Reflexive (bool o 2)
  | Lean_4_38 ->
      Declared { impredicative = bool o 2; k = bool o 3; projections = bool o 4;
                 eta = bool o 5; large_elim = bool o 6 }

(* A module's root, Lean's ModuleData: the scalar isModule and seven
   object fields (imports, constNames, constants, extraConstNames,
   entries, constTrie?, extraConstTrie?). Readers use the first five;
   the prefix trees are Lean's import index and need no decoding. *)
let module_root img (p:part) = ctor img p.root 7

(* A part may point into earlier parts. Expose only the requested
   prefix and validate each root in the image available to that part. *)
let open_module ?(view : [ `Public | `Server | `Private | `Full ] = `Full) path =
  let main = part path in
  let root = module_root [main] main in
  if view = `Public then [main],root else
  if not (bool root 0) then begin
    if view <> `Full then fail "%s has no server or private part" path;
    [main],root
  end else
  let sibling suffix =
    let p = part (path ^ suffix) in
    if p.release != main.release then fail "parts of different Lean releases in %s" path;
    p in
  let server = sibling ".server" in
  if server.base < main.base + size main.data then fail "overlapping olean parts";
  let server_image = [server;main] in
  let root = module_root server_image server in
  if view = `Server then server_image,root else
  let private_ = sibling ".private" in
  if private_.base < server.base + size server.data then fail "overlapping olean parts";
  let image = private_ :: server_image in
  image,module_root image private_

let open_ir path =
  let impl = target_part path and signature = target_part (path ^ ".sig") in
  if signature.base + size signature.data > impl.base then fail "overlapping IR companions";
  let image = [impl;signature] in
  image,module_root image impl
