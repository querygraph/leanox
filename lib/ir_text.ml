(* Strings and byte arrays share byte offsets and lexicographic order.
   Only strings decode UTF-8 characters. *)
open Ir_value
open Ir_primitive

let char_at s i =
  if i < 0 || i >= String.length s then None else
  let d = String.get_utf_8_uchar s i in
  if Uchar.utf_decode_is_valid d
  then Some (Uchar.to_int (Uchar.utf_decode_uchar d),Uchar.utf_decode_length d) else None
let default_char = Z.of_int 65
let push_char b c =
  Buffer.add_utf_8_uchar b
    (if Uchar.is_valid c then Uchar.of_int c else Uchar.rep)
let chars s =
  let rec loop i n = if i >= String.length s then n else
    loop (i + Uchar.utf_decode_length (String.get_utf_8_uchar s i)) (n+1) in
  loop 0 0

let replace_char s i c =
  match char_at s i with
  | None -> s
  | Some (_,n) ->
      let b = Buffer.create (String.length s + 4) in
      Buffer.add_string b (String.sub s 0 i);
      push_char b c;
      Buffer.add_string b (String.sub s (i+n) (String.length s - i - n));
      Buffer.contents b

let compare_bytes read =
  binary (fun a b ->
    let c = String.compare (read a) (read b) in
    of_int (if c < 0 then 0 else if c = 0 then 1 else 2))

let slice what v =
  if not (is_ctor v && nfields v = 3) then fail "%s: expected a slice, found a %s" what (kind v);
  let s = field_of v 0 in
  let s = if is_string s then to_string s else to_bytes s in
  let n = String.length s in
  let b = min n (to_int (field_of v 1)) and e = min n (to_int (field_of v 2)) in
  String.sub s b (max 0 (e - b))

let boundary s i = i = String.length s || (i < String.length s && Char.code s.[i] land 0xc0 <> 0x80)

let primitive name =
  let at f = binary (fun s i -> f (to_string s) (to_z i)) in
  match name with
  | "String.append" | "String.Internal.append" -> binary (fun a b -> append_string a (to_string b))
  | "String.decEq" -> binary (fun a b -> of_bool (String.equal (to_string a) (to_string b)))
  | "String.decidableLT" -> binary (fun a b -> of_bool (String.compare (to_string a) (to_string b) < 0))
  | "String.compare" -> compare_bytes to_string
  | "String.utf8ByteSize" -> unary (fun s -> of_int (String.length (to_string s)))
  | "String.length" | "String.Internal.length" -> unary (fun s -> of_int (chars (to_string s)))
  | "String.Internal.isEmpty" -> unary (fun s -> of_bool (to_string s = ""))
  | "String.push" -> binary (fun s c ->
      let b = Buffer.create 4 in
      push_char b (to_int c); append_string s (Buffer.contents b))
  | "String.mk" | "String.ofList" -> unary (fun cs ->
      let b = Buffer.create 16 in
      List.iter (fun c -> push_char b (small name c)) (list_of name cs);
      of_string (Buffer.contents b))
  | "String.Pos.Raw.get" | "String.Internal.get" | "String.decodeChar" | "String.get" | "String.get'"
  | "String.get!" | "String.Pos.Raw.get'" | "String.Pos.Raw.get!" -> at (fun s i ->
      of_z (match char_at s (Z.to_int i) with Some (c,_) -> Z.of_int c | None -> default_char))
  | "String.Pos.Raw.next" | "String.Internal.next" | "String.next" | "String.next'" | "String.Pos.next"
  | "String.Pos.Raw.next'" -> at (fun s i ->
      of_z (Z.add i (Z.of_int (match char_at s (Z.to_int i) with Some (_,n) -> n | None -> 1))))
  | "String.Pos.Raw.atEnd" | "String.Internal.atEnd" | "String.atEnd" -> at (fun s i ->
      of_bool (Z.geq i (Z.of_int (String.length s))))
  | "String.Pos.Raw.extract" | "String.Internal.extract" | "String.extract" -> ternary (fun s b e ->
      let s = to_string s and b = to_z b and e = to_z e in
      let n = Z.of_int (String.length s) in
      if Z.geq b e || Z.geq b n then of_string "" else
      let b = Z.to_int b and e = Z.to_int (Z.min e n) in
      of_string (String.sub s b (e-b)))
  | "String.getUTF8Byte" | "String.getUtf8Byte" | "String.Internal.getUTF8Byte"
  | "String.Internal.ugetUTF8Byte" -> at (fun s i -> of_int (Char.code s.[Z.to_int i]))
  | "String.Pos.set" | "String.Pos.Raw.set" | "String.set" -> ternary (fun s i c ->
      of_string (replace_char (to_string s) (to_int i) (to_int c)))
  | "String.Pos.Raw.prev" | "String.prev" -> at (fun s i ->
      (* Step back over continuation bytes to the previous character. *)
      let i = Z.to_int (Z.min i (Z.of_int (String.length s))) in
      let rec back j =
        if j <= 0 then 0
        else if Char.code s.[j] land 0xc0 = 0x80 then back (j-1) else j in
      of_int (if i <= 0 then 0 else back (i-1)))
  | "String.toByteArray" -> unary (fun s -> of_bytes (to_string s))
  | "String.ofByteArray" -> unary (fun s -> of_string (to_bytes s))
  | "String.hash" -> unary (fun s -> of_uint64 (Hash64.string (to_string s)))
  | "String.Pos.Raw.isValid" -> at (fun s i -> of_bool (Z.fits_int i && boundary s (Z.to_int i)))
  | "String.get?" | "String.Pos.Raw.get?" -> at (fun s i ->
      match if Z.fits_int i then char_at s (Z.to_int i) else None with
      | Some (c,_) when boundary s (Z.to_int i) -> obj 1 [|of_int c|]
      | _ -> unit)
  | "String.Slice.hash" -> unary (fun v -> of_uint64 (Hash64.string (slice name v)))
  | "String.Slice.instDecidableLt" -> binary (fun a b -> of_bool (String.compare (slice name a) (slice name b) < 0))
  | "ByteSlice.beq" -> binary (fun a b -> of_bool (String.equal (slice name a) (slice name b)))
  | "ByteArray.mk" -> unary (fun v ->
      let a = to_array v in
      of_bytes (String.init (Array.length a) (fun i -> Char.chr (small name a.(i)))))
  | "ByteArray.data" -> unary (fun v ->
      let s = to_bytes v in
      of_array (Array.init (String.length s) (fun i -> of_int (Char.code s.[i]))))
  | "ByteArray.emptyWithCapacity" -> unary (fun _ -> of_bytes "")
  | "ByteArray.size" | "ByteArray.usize" -> unary (fun s -> of_int (Byte_vector.length (to_byte_vector s)))
  | "ByteArray.push" -> binary (fun s b ->
      of_byte_vector (Byte_vector.push (to_byte_vector s) (Char.chr (to_int b))))
  | "ByteArray.get" | "ByteArray.uget" -> binary (fun s i ->
      of_int (Char.code (Byte_vector.get (to_byte_vector s) (to_int i))))
  | "ByteArray.get!" -> binary (fun v i ->
      let s = to_byte_vector v in
      if Z.lt (to_z i) (Z.of_int (Byte_vector.length s))
      then of_int (Char.code (Byte_vector.get s (to_int i))) else unit)
  | "ByteArray.set" | "ByteArray.uset" | "ByteArray.set!" -> ternary (fun v i b ->
      let s = to_bytes v and i = to_z i in
      if Z.geq i (Z.of_int (String.length s)) then v else
      let t = Bytes.of_string s in
      Bytes.set t (Z.to_int i) (Char.chr (to_int b));
      of_bytes (Bytes.unsafe_to_string t))
  | "ByteArray.decEq" | "ByteArray.beq" -> binary (fun a b -> of_bool (String.equal (to_bytes a) (to_bytes b)))
  | "ByteArray.decidableLT" -> binary (fun a b -> of_bool (String.compare (to_bytes a) (to_bytes b) < 0))
  | "ByteArray.compare" -> compare_bytes to_bytes
  | "ByteArray.validateUTF8" -> unary (fun s -> of_bool (String.is_valid_utf_8 (to_bytes s)))
  | "ByteArray.hash" -> unary (fun s -> of_uint64 (Hash64.string (to_bytes s)))
  | _ -> None

(* These two operations take more than three arguments. *)
let resolve name = match name with
  (* memcmpStr, memcmpStrLt and memcmpStrCompare (Lean 4.37): the bytes
     of two ranges, compared as unsigned bytes. *)
  | "String.Slice.Pattern.Internal.memcmpStr"
  | "String.Slice.Pattern.Internal.memcmpStrLt"
  | "String.Slice.Pattern.Internal.memcmpStrCompare" -> Some (fun _ -> function
      | [a;b;i;j;n] ->
          let a = to_string a and b = to_string b in
          let i = to_int i and j = to_int j and n = to_int n in
          if i < 0 || j < 0 || n < 0 || n > String.length a - i || n > String.length b - j then
            fail "%s: range outside the string" name;
          (* Byte by byte where they lie, as unsigned bytes. *)
          let rec cmp k =
            if k = n then 0 else
            let x = Char.code (String.unsafe_get a (i+k)) and y = Char.code (String.unsafe_get b (j+k)) in
            if x <> y then compare x y else cmp (k+1) in
          let c = cmp 0 in
          Some (match name with
            | "String.Slice.Pattern.Internal.memcmpStr" -> of_bool (c = 0)
            | "String.Slice.Pattern.Internal.memcmpStrLt" -> of_bool (c < 0)
            | _ -> of_int (if c < 0 then 0 else if c = 0 then 1 else 2))
      | _ -> None)
  (* As Lean defines it: dest up to destOff, then len bytes of src from
     srcOff, then the rest of dest after what they replace; every bound
     clamped to the sizes. *)
  | "ByteArray.copySlice" -> Some (fun _ -> function
    | [src;so;dest;d;len;_] ->
      let src = to_bytes src and dest = to_bytes dest in
      let clamp n limit = if Z.lt (to_z n) (Z.of_int limit) then to_int n else limit in
      let ns = String.length src and nd = String.length dest in
      let so = clamp so ns and d = clamp d nd in
      let taken = clamp len (ns - so) in
      let rest = min nd (d + taken) in
      Some (of_bytes (String.sub dest 0 d ^ String.sub src so taken ^ String.sub dest rest (nd - rest)))
    | _ -> None)
  | _ -> None
