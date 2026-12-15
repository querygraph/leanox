(* Definitions for the functions Lean IR declares extern. Arguments
   arrive without erased and void positions, in declaration order. Each
   entry follows the semantics of the corresponding Lean definition.
   Machine words wrap at their width and live in the same integer
   representation as other scalars. A signed word (Int8 to Int64, ISize)
   is held as its unsigned bit pattern, as Lean lays it out; only the
   operations that read its sign differ. *)
open Ir_value


let mask bits = Z.pred (Z.shift_left Z.one bits)
let wrap bits n = Z.logand n (mask bits)
(* The width of a word family, and whether it is signed. *)
let width = function
  | "UInt8" -> Some (8,false) | "UInt16" -> Some (16,false) | "UInt32" -> Some (32,false)
  | "UInt64" | "USize" -> Some (64,false)
  | "Int8" -> Some (8,true) | "Int16" -> Some (16,true) | "Int32" -> Some (32,true)
  | "Int64" | "ISize" -> Some (64,true)
  | _ -> None

(* The two's complement value of a bit pattern. *)
let signed_value bits n =
  if Z.testbit n (bits - 1) then Z.sub n (Z.shift_left Z.one bits) else n

(* A double rounded once to single precision. *)
let to_single f = Int32.float_of_bits (Int32.bits_of_float f)

(* An integer rounded once to a float. Past 2^53 a double holds it only
   approximately, so its leading 30 bits, with a sticky bit for the rest,
   are scaled instead: one rounding, to either precision. *)
let float_of_z ~single n =
  let round = if single then to_single else Fun.id in
  let m = Z.abs n in
  let f = if Z.numbits m <= 53 then Z.to_float m else begin
      let k = Z.numbits m - 30 in
      let top = Z.shift_right m k in
      let sticky = if Z.sign (Z.extract m 0 k) <> 0 then Z.one else Z.zero in
      Float.ldexp (Z.to_float (Z.logor (Z.shift_left top 1) sticky)) (k - 1)
    end in
  round (if Z.sign n < 0 then Float.neg f else f)

(* The operation of a word family, chosen once when the function is
   resolved; None when the family has no such operation. *)
let word ~signed bits op : (value list -> value option) option =
  let w n = Some (of_z (wrap bits n)) and flag x = Some (of_bool x) in
  (* What the pattern stands for: its signed value for a signed word. *)
  let v n = if signed then signed_value bits n else n in
  (* Shift amounts are taken modulo the width, as a non-negative number. *)
  let shift n = Z.to_int (Z.erem (v n) (Z.of_int bits)) in
  let unary f = Some (function [a] -> f (to_z a) | _ -> None) in
  let binary f = Some (function [a;b] -> f (to_z a) (to_z b) | _ -> None) in
  let into n = unary (fun a -> Some (of_z (wrap n (v a)))) in
  match op with
  | "add" -> binary (fun a b -> w (Z.add a b))
  | "sub" -> binary (fun a b -> w (Z.sub a b))
  | "mul" -> binary (fun a b -> w (Z.mul a b))
  (* Division truncates toward zero and the remainder takes the sign of
     the dividend (BitVec.sdiv, srem); by zero, the quotient is zero and
     the remainder the dividend. For unsigned words these are Nat's. *)
  | "div" -> binary (fun a b -> w (if Z.sign b = 0 then Z.zero else Z.div (v a) (v b)))
  | "mod" -> binary (fun a b -> w (if Z.sign b = 0 then a else Z.rem (v a) (v b)))
  | "abs" -> unary (fun a -> w (Z.abs (v a)))
  | "land" -> binary (fun a b -> w (Z.logand a b))
  | "lor" -> binary (fun a b -> w (Z.logor a b))
  | "xor" -> binary (fun a b -> w (Z.logxor a b))
  | "shiftLeft" -> binary (fun a n -> w (Z.shift_left a (shift n)))
  | "shiftRight" -> binary (fun a n -> w (Z.shift_right (v a) (shift n)))
  | "complement" -> unary (fun a -> w (Z.lognot a))
  | "neg" -> unary (fun a -> w (Z.neg a))
  | "decEq" -> binary (fun a b -> flag (Z.equal a b))
  | "decLt" -> binary (fun a b -> flag (Z.lt (v a) (v b)))
  | "decLe" -> binary (fun a b -> flag (Z.leq (v a) (v b)))
  | "repr" -> unary (fun a -> Some (of_string (Z.to_string (v a))))
  | "ofNat" | "ofNatLT" | "ofNat32" | "ofInt" -> unary w
  | "toNat" | "toBitVec" | "ofBitVec" -> unary (fun a -> Some (of_z a))
  | "toInt" -> unary (fun a -> Some (of_z (v a)))
  (* Conversions to unsigned words truncate the pattern; to signed words
     they sign-extend or truncate the value. *)
  | "toUInt8" -> unary (fun a -> Some (of_z (wrap 8 a)))
  | "toUInt16" -> unary (fun a -> Some (of_z (wrap 16 a)))
  | "toUInt32" -> unary (fun a -> Some (of_z (wrap 32 a)))
  | "toUInt64" | "toUSize" -> unary (fun a -> Some (of_z (wrap 64 a)))
  | "toInt8" -> into 8 | "toInt16" -> into 16 | "toInt32" -> into 32
  | "toInt64" | "toISize" -> into 64
  | "log2" -> unary (fun a -> Some (of_int (if Z.sign a = 0 then 0 else Z.numbits a - 1)))
  | "toFloat" -> unary (fun a -> Some (of_float (float_of_z ~single:false (v a))))
  | "toFloat32" -> unary (fun a -> Some (of_float (float_of_z ~single:true (v a))))
  | _ -> None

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

(* Round toward negative infinity for a positive divisor, as Int.ediv. *)
let ediv a b = if Z.sign b = 0 then Z.zero else Z.ediv a b
let emod a b = if Z.sign b = 0 then a else Z.erem a b

let name_eq = Ir_expr.name_eq

let float1 = function
  | "neg" -> Some Float.neg | "sqrt" -> Some sqrt | "exp" -> Some exp | "log" -> Some log
  | "sin" -> Some sin | "cos" -> Some cos | "tan" -> Some tan | "asin" -> Some asin
  | "acos" -> Some acos | "atan" -> Some atan | "sinh" -> Some sinh | "cosh" -> Some cosh
  | "tanh" -> Some tanh | "floor" -> Some floor | "ceil" -> Some ceil | "round" -> Some Float.round
  | "abs" -> Some Float.abs | "exp2" -> Some Float.exp2 | "log2" -> Some Float.log2
  | "log10" -> Some log10 | "cbrt" -> Some Float.cbrt | "asinh" -> Some Float.asinh
  | "acosh" -> Some Float.acosh | "atanh" -> Some Float.atanh | _ -> None
let float2 = function
  | "add" -> Some ( +. ) | "sub" -> Some ( -. ) | "mul" -> Some ( *. ) | "div" -> Some ( /. )
  | "pow" -> Some Float.pow | "atan2" -> Some Float.atan2 | _ -> None

(* Conversions to machine words saturate, and NaN becomes zero, as
   lean.h's lean_float_to_uint8 and lean_float_to_int8 do. *)
let float_to_word bits f =
  if Float.is_nan f then Z.zero else
  let top = mask bits in
  if f <= 0. then Z.zero else if f >= Z.to_float top then top else Z.of_float f
let float_to_signed bits f =
  if Float.is_nan f then Z.zero else
  let top = Z.shift_left Z.one (bits - 1) in
  let v = if f >= Z.to_float top then Z.pred top
    else if f <= Z.to_float (Z.neg top) then Z.neg top else Z.of_float f in
  wrap bits v

(* IEEE 754-2019 minimum and maximum: a NaN operand is the result, and -0
   is below +0. The Number forms let a number win over NaN. *)
let ieee_min a b =
  if Float.is_nan a then a else if Float.is_nan b then b
  else if a = b then (if Float.sign_bit a then a else b) else Float.min a b
let ieee_max a b =
  if Float.is_nan a then a else if Float.is_nan b then b
  else if a = b then (if Float.sign_bit a then b else a) else Float.max a b
let number f a b = if Float.is_nan a then b else if Float.is_nan b then a else f a b

(* The operation of Float, or of Float32 when single: the same operations,
   each result rounded once to single precision. Basic arithmetic and the
   square root are exact in a double before rounding; library functions
   (sin and the others) are the double ones rounded, which may differ from
   C's float versions in the last place. *)
let float_op ~single op : (value list -> value option) option =
  let r f = if single then to_single f else f in
  let num f = Some (of_float (r f)) and flag b = Some (of_bool b) in
  let unary f = Some (function [a] -> f (to_float a) | _ -> None) in
  let binary f = Some (function [a;b] -> f (to_float a) (to_float b) | _ -> None) in
  let to_word bits = unary (fun f -> Some (of_z (float_to_word bits f))) in
  let to_signed bits = unary (fun f -> Some (of_z (float_to_signed bits f))) in
  match op with
  (* The IEEE model of a float is its bit pattern (ofModel and toModel
     are lean_float32_of_bits and lean_float32_to_bits). *)
  | "ofBits" | "ofModel" -> Some (function
      | [n] -> let n = to_z n in
          Some (of_float (if single then Int32.float_of_bits (Z.to_int32_unsigned n)
                          else Int64.float_of_bits (Z.to_int64_unsigned n)))
      | _ -> None)
  | "toBits" | "toModel" -> unary (fun f -> Some (of_z (if single then Z.of_int32_unsigned (Int32.bits_of_float f)
                                            else Z.of_int64_unsigned (Int64.bits_of_float f))))
  | "ofNat" | "ofInt" -> Some (function [n] -> Some (of_float (float_of_z ~single (to_z n))) | _ -> None)
  | "ofScientific" -> Some (function
      | [m;sign;e] ->
          num (float_of_string
            (Z.to_string (to_z m) ^ "e" ^ (if to_bool sign then "-" else "") ^ Z.to_string (to_z e)))
      | _ -> None)
  | "toString" -> unary (fun f ->
      Some (of_string (if Float.is_nan f then "NaN" else if f = infinity then "inf"
                 else if f = neg_infinity then "-inf" else Printf.sprintf "%f" f)))
  | "decLt" | "lt" -> binary (fun a b -> flag (a < b))
  | "decLe" | "le" -> binary (fun a b -> flag (a <= b))
  | "beq" -> binary (fun a b -> flag (a = b))
  | "isNaN" -> unary (fun a -> flag (Float.is_nan a))
  | "isInf" -> unary (fun a -> flag (Float.abs a = infinity))
  | "isFinite" -> unary (fun a -> flag (Float.is_finite a))
  | "toUInt8" -> to_word 8 | "toUInt16" -> to_word 16 | "toUInt32" -> to_word 32
  | "toUInt64" | "toUSize" -> to_word 64
  | "toInt8" -> to_signed 8 | "toInt16" -> to_signed 16 | "toInt32" -> to_signed 32
  | "toInt64" | "toISize" -> to_signed 64
  | "toFloat" -> unary (fun a -> Some (of_float a))
  | "toFloat32" -> unary (fun a -> Some (of_float (to_single a)))
  | "frExp" -> unary (fun a ->
      let m,e = Float.frexp a in
      Some (obj 0 [|of_float m; of_int (if Float.is_finite a then e else 0)|]))
  | "scaleB" -> Some (function
      | [a;i] ->
          (* Exponents beyond any float's range scale to zero or infinity. *)
          let i = to_z i in
          let i = if Z.fits_int i then Z.to_int i else if Z.sign i < 0 then min_int else max_int in
          num (Float.ldexp (to_float a) (max (-100_000) (min 100_000 i)))
      | _ -> None)
  | "fma" -> Some (function
      | [a;b;c] -> num (Float.fma (to_float a) (to_float b) (to_float c))
      | _ -> None)
  | "minimum" -> binary (fun a b -> num (ieee_min a b))
  | "maximum" -> binary (fun a b -> num (ieee_max a b))
  | "minimumNumber" -> binary (fun a b -> num (number ieee_min a b))
  | "maximumNumber" -> binary (fun a b -> num (number ieee_max a b))
  | _ ->
      match float1 op with
      | Some f -> unary (fun a -> num (f a))
      | None -> Option.map (fun f -> function [a;b] -> num (f (to_float a) (to_float b)) | _ -> None) (float2 op)

(* ByteArray holds its bytes in a string. *)
let byte_ops = ["mk";"data";"emptyWithCapacity";"size";"usize";"push";"get";"uget";"get!";
                "set";"uset";"set!";"decEq";"beq";"decidableLT";"compare";"validateUTF8";
                "hash";"copySlice";"markLinear";"propagateMark"]

let byte_op op : (value list -> value option) option =
  let flag b = Some (of_bool b) and bytes s = Some (of_bytes s) in
  if not (List.mem op byte_ops) then None else Some (fun args ->
  match op,args with
  | "mk",[a] ->
      let a = to_array a in
      bytes (String.init (Array.length a) (fun i -> Char.chr (small "ByteArray.mk" a.(i))))
  | "data",[s] ->
      let s = to_bytes s in
      Some (of_array (Array.init (String.length s) (fun i -> of_int (Char.code s.[i]))))
  | "emptyWithCapacity",[_] -> bytes ""
  | ("size"|"usize"),[s] -> Some (of_int (String.length (to_bytes s)))
  | "push",[s;b] -> bytes (to_bytes s ^ String.make 1 (Char.chr (to_int b)))
  | ("get"|"uget"),[s;i] -> Some (of_int (Char.code (to_bytes s).[to_int i]))
  | "get!",[s;i] ->
      let s = to_bytes s and i = to_z i in
      Some (of_int (if Z.lt i (Z.of_int (String.length s)) then Char.code s.[Z.to_int i] else 0))
  | ("set"|"uset"|"set!"),[v;i;b] ->
      let s = to_bytes v and i = to_z i in
      if Z.geq i (Z.of_int (String.length s)) then Some v else
      (let t = Bytes.of_string s in
       Bytes.set t (Z.to_int i) (Char.chr (to_int b)); bytes (Bytes.to_string t))
  | ("decEq"|"beq"),[a;b] -> flag (String.equal (to_bytes a) (to_bytes b))
  | "decidableLT",[a;b] -> flag (String.compare (to_bytes a) (to_bytes b) < 0)
  | "compare",[a;b] ->
      let c = String.compare (to_bytes a) (to_bytes b) in
      Some (of_int (if c < 0 then 0 else if c = 0 then 1 else 2))
  | "validateUTF8",[s] -> flag (String.is_valid_utf_8 (to_bytes s))
  | "hash",[s] -> Some (of_z (wrap 64 (Z.of_int64 (Hash64.string (to_bytes s)))))
  (* As Lean defines it: dest up to destOff, then len bytes of src from
     srcOff, then the rest of dest after what they replace; every bound
     clamped to the sizes. *)
  | "copySlice",[src;so;dest;d;len;_] ->
      let src = to_bytes src and dest = to_bytes dest in
      let clamp n limit = if Z.lt (to_z n) (Z.of_int limit) then to_int n else limit in
      let ns = String.length src and nd = String.length dest in
      let so = clamp so ns and d = clamp d nd in
      let taken = clamp len (ns - so) in
      let rest = min nd (d + taken) in
      bytes (String.sub dest 0 d ^ String.sub src so taken ^ String.sub dest rest (nd - rest))
  | ("markLinear"),[v] | "propagateMark",[_;v] -> Some v
  | _ -> None)

(* FloatArray is an array of floats, so it shares the persistent array. *)
let float_array_op op : (value list -> value option) option =
  let in_bounds a i = Z.sign i >= 0 && Z.lt i (Z.of_int a.Varray.length) in
  match op with
  | "mk" | "data" | "markLinear" -> Some (function [v] -> Some v | _ -> None)
  | "propagateMark" -> Some (function [_;v] -> Some v | _ -> None)
  | "emptyWithCapacity" -> Some (fun _ -> Some (of_varray (Varray.empty ())))
  | "size" | "usize" -> Some (function [a] -> Some (of_int (to_varray a).Varray.length) | _ -> None)
  | "push" -> Some (function [a;v] -> Some (of_varray (Varray.push (to_varray a) v)) | _ -> None)
  | "get" | "uget" | "get!" -> Some (function
      | [a;i] ->
          let a = to_varray a and i = to_z i in
          Some (if in_bounds a i then Varray.get a (Z.to_int i) else of_float 0.)
      | _ -> None)
  | "set" | "uset" | "set!" -> Some (function
      | [a;i;v] ->
          let a = to_varray a and i = to_z i in
          Some (of_varray (if in_bounds a i then Varray.set a (Z.to_int i) v else a))
      | _ -> None)
  | _ -> None

let replace_char s i c =
  match char_at s i with
  | None -> s
  | Some (_,n) ->
      let b = Buffer.create (String.length s + 4) in
      Buffer.add_string b (String.sub s 0 i);
      push_char b c;
      Buffer.add_string b (String.sub s (i+n) (String.length s - i - n));
      Buffer.contents b

let resolve_named name : (context -> value list -> value option) option =
  let nat n = Some (of_z n) and bool b = Some (of_bool b) and str s = Some (of_string s) in
  let[@inline] unary f = Some (fun _ -> function [a] -> f a | _ -> None) in
  let[@inline] binary f = Some (fun _ -> function [a;b] -> f a b | _ -> None) in
  let[@inline] ternary f = Some (fun _ -> function [a;b;c] -> f a b c | _ -> None) in
  (* Numbers to a number, numbers to a decision, and a string at a position. *)
  let[@inline] nat1 f = unary (fun a -> nat (f (to_z a))) in
  let[@inline] nat2 f = binary (fun a b -> nat (f (to_z a) (to_z b))) in
  let[@inline] test2 f = binary (fun a b -> bool (f (to_z a) (to_z b))) in
  let[@inline] at f = binary (fun s i -> f (to_string s) (to_z i)) in
  match name with
  | "Nat.add" -> nat2 Z.add
  | "Nat.sub" -> nat2 Natural.sub
  | "Nat.mul" -> nat2 Z.mul
  | "Nat.div" | "Nat.divExact" -> nat2 Natural.div
  | "Nat.mod" -> nat2 Natural.rem
  | "Nat.pow" -> nat2 Natural.power
  | "Nat.gcd" -> nat2 Z.gcd
  | "Nat.land" -> nat2 Z.logand
  | "Nat.lor" -> nat2 Z.logor
  | "Nat.xor" -> nat2 Z.logxor
  | "Nat.shiftLeft" -> nat2 Natural.shift_left
  | "Nat.shiftRight" -> nat2 Natural.shift_right
  | "Nat.log2" -> nat1 (fun a -> Z.of_int (if Z.sign a = 0 then 0 else Z.numbits a - 1))
  | "Nat.pred" -> nat1 (fun a -> Natural.sub a Z.one)
  | "Nat.decEq" | "Nat.beq" | "Int.decEq" -> test2 Z.equal
  | "Nat.decLt" | "Int.decLt" -> test2 Z.lt
  | "Nat.decLe" | "Nat.ble" | "Int.decLe" -> test2 Z.leq
  | "Int.ofNat" | "Char.ofNatAux" -> nat1 Fun.id
  | "Int.negSucc" -> nat1 (fun a -> Z.neg (Z.succ a))
  | "Int.neg" -> nat1 Z.neg
  | "Int.add" -> nat2 Z.add
  | "Int.sub" -> nat2 Z.sub
  | "Int.mul" -> nat2 Z.mul
  | "Int.natAbs" -> nat1 Z.abs
  | "Int.ediv" -> nat2 ediv
  | "Int.emod" -> nat2 emod
  | "Int.tdiv" | "Int.divExact" -> nat2 (fun a b -> if Z.sign b = 0 then Z.zero else Z.div a b)
  | "Int.tmod" -> nat2 (fun a b -> if Z.sign b = 0 then a else Z.rem a b)
  | "Int.decNonneg" -> unary (fun a -> bool (Z.sign (to_z a) >= 0))
  | "strictOr" -> test2 (fun a b -> Z.sign a <> 0 || Z.sign b <> 0)
  | "strictAnd" -> test2 (fun a b -> Z.sign a <> 0 && Z.sign b <> 0)
  | "mixHash" -> nat2 (fun a b ->
      wrap 64 (Z.of_int64 (Hash64.mix (Z.to_int64_unsigned a) (Z.to_int64_unsigned b))))
  | "String.hash" -> unary (fun s -> nat (wrap 64 (Z.of_int64 (Hash64.string (to_string s)))))
  | "String.append" | "String.Internal.append" -> binary (fun a b -> str (to_string a ^ to_string b))
  | "String.decEq" -> binary (fun a b -> bool (String.equal (to_string a) (to_string b)))
  | "String.decidableLT" -> binary (fun a b -> bool (String.compare (to_string a) (to_string b) < 0))
  | "String.compare" -> binary (fun a b ->
      let c = String.compare (to_string a) (to_string b) in
      nat (Z.of_int (if c < 0 then 0 else if c = 0 then 1 else 2)))
  | "String.utf8ByteSize" -> unary (fun s -> nat (Z.of_int (String.length (to_string s))))
  | "String.length" | "String.Internal.length" -> unary (fun s -> nat (Z.of_int (chars (to_string s))))
  | "String.Internal.isEmpty" -> unary (fun s -> bool (to_string s = ""))
  | "String.push" -> binary (fun s c ->
      let s = to_string s in
      let b = Buffer.create (String.length s + 4) in
      Buffer.add_string b s; push_char b (to_int c); str (Buffer.contents b))
  | "String.mk" | "String.ofList" -> unary (fun cs ->
      let b = Buffer.create 16 in
      List.iter (fun c -> push_char b (small name c)) (list_of name cs);
      str (Buffer.contents b))
  | "String.Pos.Raw.get" | "String.Internal.get" | "String.decodeChar" | "String.get" | "String.get'"
  | "String.get!" | "String.Pos.Raw.get'" | "String.Pos.Raw.get!" -> at (fun s i ->
      nat (match char_at s (Z.to_int i) with Some (c,_) -> Z.of_int c | None -> default_char))
  | "String.Pos.Raw.next" | "String.Internal.next" | "String.next" | "String.next'" | "String.Pos.next"
  | "String.Pos.Raw.next'" -> at (fun s i ->
      nat (Z.add i (Z.of_int (match char_at s (Z.to_int i) with Some (_,n) -> n | None -> 1))))
  | "String.Pos.Raw.atEnd" | "String.Internal.atEnd" | "String.atEnd" -> at (fun s i ->
      bool (Z.geq i (Z.of_int (String.length s))))
  | "String.Pos.Raw.extract" | "String.Internal.extract" | "String.extract" -> ternary (fun s b e ->
      let s = to_string s and b = to_z b and e = to_z e in
      let n = Z.of_int (String.length s) in
      if Z.geq b e || Z.geq b n then str "" else
      let b = Z.to_int b and e = Z.to_int (Z.min e n) in
      str (String.sub s b (e-b)))
  | "String.getUTF8Byte" | "String.getUtf8Byte" | "String.Internal.getUTF8Byte"
  | "String.Internal.ugetUTF8Byte" -> at (fun s i -> nat (Z.of_int (Char.code s.[Z.to_int i])))
  | "String.Slice.Pattern.Internal.memcmpStr" -> Some (fun _ -> function
      | [a;b;i;j;n] ->
          let a = to_string a and b = to_string b in
          let i = to_int i and j = to_int j and n = to_int n in
          bool (i + n <= String.length a && j + n <= String.length b
                && String.equal (String.sub a i n) (String.sub b j n))
      | _ -> None)
  | "String.Pos.set" | "String.Pos.Raw.set" | "String.set" -> ternary (fun s i c ->
      str (replace_char (to_string s) (to_int i) (to_int c)))
  | "String.Pos.Raw.prev" | "String.prev" -> at (fun s i ->
      (* Step back over continuation bytes to the previous character. *)
      let i = Z.to_int (Z.min i (Z.of_int (String.length s))) in
      let rec back j =
        if j <= 0 then 0
        else if Char.code s.[j] land 0xc0 = 0x80 then back (j-1) else j in
      nat (Z.of_int (if i <= 0 then 0 else back (i-1))))
  | "String.toByteArray" -> unary (fun s -> Some (of_bytes (to_string s)))
  | "String.ofByteArray" -> unary (fun s -> str (to_bytes s))
  | "Array.mk" -> unary (fun xs -> Some (of_array (Array.of_list (list_of name xs))))
  | "Array.toList" -> unary (fun a -> Some (to_list (Array.to_list (to_array a))))
  | "Array.mkEmpty" | "Array.emptyWithCapacity" -> unary (fun _ -> Some (of_varray (Varray.empty ())))
  | "Array.size" | "Array.usize" -> unary (fun a -> nat (Z.of_int (to_varray a).Varray.length))
  | "Array.push" -> binary (fun a v -> Some (of_varray (Varray.push (to_varray a) v)))
  | "Array.pop" -> unary (fun a -> Some (of_varray (Varray.pop (to_varray a))))
  | "Array.replicate" -> binary (fun n v -> Some (of_array (Array.make (to_int n) v)))
  | "Array.getInternal" | "Array.getInternalBorrowed" | "Array.uget" | "Array.ugetBorrowed" ->
      binary (fun a i ->
        let a = to_varray a and i = to_z i in
        if Z.sign i < 0 || Z.geq i (Z.of_int a.Varray.length) then fail "%s: index out of bounds" name;
        Some (Varray.get a (Z.to_int i)))
  | "Array.get!Internal" | "Array.get!InternalBorrowed" -> ternary (fun default a i ->
      let a = to_varray a and i = to_z i in
      Some (if Z.sign i >= 0 && Z.lt i (Z.of_int a.Varray.length) then Varray.get a (Z.to_int i)
            else default))
  | "Array.set" | "Array.uset" | "Array.set!" -> ternary (fun v i x ->
      let a = to_varray v and i = to_z i in
      if Z.sign i < 0 || Z.geq i (Z.of_int a.Varray.length) then
        (if name = "Array.set!" then Some v else fail "%s: index out of bounds" name)
      else Some (of_varray (Varray.set a (Z.to_int i) x)))
  | "Array.swap" | "Array.swapIfInBounds" -> ternary (fun v i j ->
      let a = to_varray v and i = to_z i and j = to_z j in
      let n = Z.of_int a.Varray.length in
      if Z.geq i n || Z.geq j n then Some v else
      (let i = Z.to_int i and j = Z.to_int j in
       let x = Varray.get a i and y = Varray.get a j in
       Some (of_varray (Varray.set (Varray.set a i y) j x))))
  | "Array.markLinear" | "Runtime.markPersistent" | "Runtime.markMultiThreaded" | "String.markLinear" ->
      unary Option.some
  | "Array.propagateMark" | "String.propagateMark" -> binary (fun _ v -> Some v)
  | "ST.Prim.mkRef" -> unary (fun v -> Some (of_ref v))
  | "ST.Prim.Ref.get" | "ST.Prim.Ref.take" -> unary (fun r -> Some (ref_get r))
  | "ST.Prim.Ref.put" -> binary (fun r v -> ref_set r v; Some unit)
  | "ST.Prim.Ref.swap" -> binary (fun r v -> let old = ref_get r in ref_set r v; Some old)
  | "ST.Prim.Ref.ptrEq" -> binary (fun a b -> bool (same a b))
  | "Thunk.pure" -> unary (fun v -> Some (of_thunk (Lazy.from_val v)))
  | "Thunk.mk" -> Some (fun ctx -> function
      | [f] -> Some (of_thunk (lazy (ctx.apply f [unit])))
      | _ -> None)
  | "Thunk.get" -> unary (fun t -> Some (force t))
  | "getObjTagNat" -> unary (fun v ->
      nat (if is_num v then to_z v else if is_ctor v then Z.of_int (tag v) else Z.zero))
  | "System.Platform.getNumBits" -> unary (fun _ -> nat (Z.of_int 64))
  | "Lean.Name.beq" -> binary (fun a b -> bool (name_eq a b))
  | "panicCore" -> binary (fun default msg -> prerr_endline (to_string msg); Some default)
  | _ -> None

(* Lean's object model as far as LeanOx has one, and string and number
   operations outside the families. Values are immutable once built and
   the collector owns them, so no object is exclusive, and sharing common
   subterms (ShareCommon) may leave values as they are. *)
(* The module whose initialization function a symbol names
   (Lean.mkModuleInitializationFunctionName): an optional phase prefix,
   "initialize_", then the mangled module name, after the mangled
   package if any. Lean's own demangler reads it; a package shows as
   leading components, dropped until a module of the program matches. *)
let module_of_symbol (ctx:context) sym =
  let strip prefix s =
    if String.starts_with ~prefix s
    then Some (String.sub s (String.length prefix) (String.length s - String.length prefix))
    else None in
  let sym = match strip "meta_" sym with
    | Some s -> s | None -> Option.value (strip "runtime_" sym) ~default:sym in
  match strip "initialize_" sym with
  | None -> []
  | Some stem ->
      match to_option (ctx.call "Lean.Name.demangle?" [of_string stem]) with
      | None -> []
      | Some name ->
          let rec parts acc n = if is_ctor n then
              let c = field_of n 1 in
              let c = if is_string c then to_string c else if is_num c then Z.to_string (to_z c) else "?" in
              parts (c :: acc) (field_of n 0) else acc in
          let rec suffixes = function
            | [] -> [] | _ :: rest as l -> String.concat "." l :: suffixes rest in
          suffixes (parts [] name)

let resolve_object name : (context -> value list -> value option) option =
  let ok = Option.some in
  let slice what v =
    if not (is_ctor v && nfields v = 3) then fail "%s: expected a slice, found a %s" what (kind v);
    let s = field v 0 in
    let s = if is_string s then to_string s else to_bytes s in
    let n = String.length s in
    let b = min n (to_int (field v 1)) and e = min n (to_int (field v 2)) in
    String.sub s b (max 0 (e - b)) in
  let boundary s i = i = String.length s || (i < String.length s && Char.code s.[i] land 0xc0 <> 0x80) in
  match name with
  | "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore" -> Some (fun ctx -> function
      | [sym] ->
          Some (Ir_os.result (fun () ->
            of_bool (List.exists ctx.initialize (module_of_symbol ctx (to_string sym)))))
      | _ -> None)
  | "Nat.powMod" -> Some (fun _ -> function
      | [b;e;m] ->
          let b = to_z b and e = to_z e and m = to_z m in
          ok (of_z (if Z.sign m = 0 then Z.pow b (Z.to_int e) else Z.powm b e m))
      | _ -> None)
  | "String.Pos.Raw.isValid" -> Some (fun _ -> function
      | [s;i] -> let i = to_z i in ok (of_bool (Z.fits_int i && boundary (to_string s) (Z.to_int i)))
      | _ -> None)
  | "String.get?" | "String.Pos.Raw.get?" -> Some (fun _ -> function
      | [s;i] ->
          let s = to_string s and i = to_z i in
          ok (match if Z.fits_int i then char_at s (Z.to_int i) else None with
              | Some (c,_) when boundary s (Z.to_int i) -> obj 1 [|of_int c|]
              | _ -> unit)
      | _ -> None)
  | "String.Slice.hash" -> Some (fun _ -> function
      | [v] -> ok (of_z (wrap 64 (Z.of_int64 (Hash64.string (slice name v))))) | _ -> None)
  | "String.Slice.instDecidableLt" -> Some (fun _ -> function
      | [a;b] -> ok (of_bool (String.compare (slice name a) (slice name b) < 0)) | _ -> None)
  | "ByteSlice.beq" -> Some (fun _ -> function
      | [a;b] -> ok (of_bool (String.equal (slice name a) (slice name b))) | _ -> None)
  | "ptrAddrUnsafe" -> Some (fun _ -> function [a] -> ok (of_int (address a)) | _ -> None)
  (* For sharing common subterms. *)
  | "ShareCommon.Object.eq" -> Some (fun _ -> function
      | [a;b] -> ok (of_bool (shallow_equal a b)) | _ -> None)
  | "ShareCommon.Object.hash" -> Some (fun _ -> function
      | [a] -> ok (of_int (shallow_hash a)) | _ -> None)
  | "isExclusiveUnsafe" -> Some (fun _ _ -> ok (of_bool false))
  | "isScalarObj" -> Some (fun _ -> function
      | [v] -> ok (of_bool (is_num v && Z.numbits (to_z v) < 63)) | _ -> None)
  | "ShareCommon.shareCommon'" -> Some (fun _ -> function [a] -> ok a | _ -> None)
  | "ShareCommon.State.shareCommon" -> Some (fun _ -> function
      | [_;s;a] -> ok (obj 0 [|a;s|]) | _ -> None)
  | "Void.mk" -> Some (fun _ _ -> ok unit)
  | "sorryAx" -> Some (fun _ _ -> fail "executed 'sorry'")
  | "Lean.BinderInfo.toUInt64" -> Some (fun _ -> function [b] when is_num b -> ok b | _ -> None)
  | "Lean.closureMaxArgsFn" -> Some (fun _ _ -> ok (of_int 16))
  | "Lean.getMaxCtorTag" -> Some (fun _ _ -> ok (of_int 243))
  | "Lean.getMaxCtorNumObjs" -> Some (fun _ _ -> ok (of_int 255))
  | "Lean.getMaxCtorScalarsSize" -> Some (fun _ _ -> ok (of_int 1023))
  | "Lean.getUSizeSize" -> Some (fun _ _ -> ok (of_int 8))
  | _ -> None

(* Choose the definition once for each function, or none. Word, float and byte
   array families share one implementation across their widths. *)
let resolve name =
  let named name =
    List.find_map (fun resolve -> resolve name)
      [resolve_named; resolve_object; Ir_expr.resolve; Ir_mvars.resolve;
       Ir_os.resolve; Ir_task.resolve; Ir_async.resolve; Ir_region.resolve;
       Ir_kernel.resolve; Ir_env.resolve; Ir_inductive.resolve; Ir_cadical.resolve] in
  match String.index_opt name '.' with
  | None -> named name
  | Some i ->
      let family = String.sub name 0 i
      and op = String.sub name (i+1) (String.length name - i - 1) in
      match width family with
      | Some (bits,signed) -> Option.map (fun f _ args -> f args) (word ~signed bits op)
      | None ->
          match family with
          | "Float" | "Float32" ->
              Option.map (fun f _ args -> f args) (float_op ~single:(family = "Float32") op)
          | "ByteArray" -> Option.map (fun f _ args -> f args) (byte_op op)
          | "FloatArray" -> Option.map (fun f _ args -> f args) (float_array_op op)
          | "Bool" when String.starts_with ~prefix:"to" op ->
              Some (fun _ args -> match args with [b] when is_num b -> Some b | _ -> None)
          | _ -> named name
