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
  let w n = Some (Int (wrap bits n)) and flag x = Some (of_bool x) in
  (* What the pattern stands for: its signed value for a signed word. *)
  let v n = if signed then signed_value bits n else n in
  (* Shift amounts are taken modulo the width, as a non-negative number. *)
  let shift n = Z.to_int (Z.erem (v n) (Z.of_int bits)) in
  let unary f = Some (function [Int a] -> f a | _ -> None) in
  let binary f = Some (function [Int a;Int b] -> f a b | _ -> None) in
  let into n = unary (fun a -> Some (Int (wrap n (v a)))) in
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
  | "repr" -> unary (fun a -> Some (Str (Z.to_string (v a))))
  | "ofNat" | "ofNatLT" | "ofNat32" | "ofInt" -> unary w
  | "toNat" | "toBitVec" | "ofBitVec" -> unary (fun a -> Some (Int a))
  | "toInt" -> unary (fun a -> Some (Int (v a)))
  (* Conversions to unsigned words truncate the pattern; to signed words
     they sign-extend or truncate the value. *)
  | "toUInt8" -> unary (fun a -> Some (Int (wrap 8 a)))
  | "toUInt16" -> unary (fun a -> Some (Int (wrap 16 a)))
  | "toUInt32" -> unary (fun a -> Some (Int (wrap 32 a)))
  | "toUInt64" | "toUSize" -> unary (fun a -> Some (Int (wrap 64 a)))
  | "toInt8" -> into 8 | "toInt16" -> into 16 | "toInt32" -> into 32
  | "toInt64" | "toISize" -> into 64
  | "log2" -> unary (fun a -> Some (of_int (if Z.sign a = 0 then 0 else Z.numbits a - 1)))
  | "toFloat" -> unary (fun a -> Some (Float (float_of_z ~single:false (v a))))
  | "toFloat32" -> unary (fun a -> Some (Float (float_of_z ~single:true (v a))))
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
  let num f = Some (Float (r f)) and flag b = Some (of_bool b) in
  let unary f = Some (function [Float a] -> f a | _ -> None) in
  let binary f = Some (function [Float a;Float b] -> f a b | _ -> None) in
  let to_word bits = unary (fun f -> Some (Int (float_to_word bits f))) in
  let to_signed bits = unary (fun f -> Some (Int (float_to_signed bits f))) in
  match op with
  (* The IEEE model of a float is its bit pattern (ofModel and toModel
     are lean_float32_of_bits and lean_float32_to_bits). *)
  | "ofBits" | "ofModel" -> Some (function
      | [Int n] -> Some (Float (if single then Int32.float_of_bits (Z.to_int32_unsigned n)
                                else Int64.float_of_bits (Z.to_int64_unsigned n)))
      | _ -> None)
  | "toBits" | "toModel" -> unary (fun f -> Some (Int (if single then Z.of_int32_unsigned (Int32.bits_of_float f)
                                            else Z.of_int64_unsigned (Int64.bits_of_float f))))
  | "ofNat" | "ofInt" -> Some (function [Int n] -> Some (Float (float_of_z ~single n)) | _ -> None)
  | "ofScientific" -> Some (function
      | [Int m;Int sign;Int e] ->
          num (float_of_string
            (Z.to_string m ^ "e" ^ (if Z.sign sign <> 0 then "-" else "") ^ Z.to_string e))
      | _ -> None)
  | "toString" -> unary (fun f ->
      Some (Str (if Float.is_nan f then "NaN" else if f = infinity then "inf"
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
  | "toFloat" -> unary (fun a -> Some (Float a))
  | "toFloat32" -> unary (fun a -> Some (Float (to_single a)))
  | "frExp" -> unary (fun a ->
      let m,e = Float.frexp a in
      Some (obj 0 [|Float m; of_int (if Float.is_finite a then e else 0)|]))
  | "scaleB" -> Some (function
      | [Float a;Int i] ->
          (* Exponents beyond any float's range scale to zero or infinity. *)
          let i = if Z.fits_int i then Z.to_int i else if Z.sign i < 0 then min_int else max_int in
          num (Float.ldexp a (max (-100_000) (min 100_000 i)))
      | _ -> None)
  | "fma" -> Some (function
      | [Float a;Float b;Float c] -> num (Float.fma a b c)
      | _ -> None)
  | "minimum" -> binary (fun a b -> num (ieee_min a b))
  | "maximum" -> binary (fun a b -> num (ieee_max a b))
  | "minimumNumber" -> binary (fun a b -> num (number ieee_min a b))
  | "maximumNumber" -> binary (fun a b -> num (number ieee_max a b))
  | _ ->
      match float1 op with
      | Some f -> unary (fun a -> num (f a))
      | None -> Option.map (fun f -> function [Float a;Float b] -> num (f a b) | _ -> None) (float2 op)

(* ByteArray holds its bytes in a string. *)
let byte_ops = ["mk";"data";"emptyWithCapacity";"size";"usize";"push";"get";"uget";"get!";
                "set";"uset";"set!";"decEq";"beq";"decidableLT";"compare";"validateUTF8";
                "hash";"copySlice";"markLinear";"propagateMark"]

let byte_op op : (value list -> value option) option =
  let flag b = Some (of_bool b) in
  if not (List.mem op byte_ops) then None else Some (fun args ->
  match op,args with
  | "mk",[Array a] ->
      let a = Varray.to_array a in
      Some (Bytes (String.init (Array.length a) (fun i -> Char.chr (small "ByteArray.mk" a.(i)))))
  | "data",[Bytes s] ->
      Some (Array (Varray.of_array (Array.init (String.length s) (fun i -> of_int (Char.code s.[i])))))
  | "emptyWithCapacity",[_] -> Some (Bytes "")
  | ("size"|"usize"),[Bytes s] -> Some (of_int (String.length s))
  | "push",[Bytes s;Int b] -> Some (Bytes (s ^ String.make 1 (Char.chr (Z.to_int b))))
  | ("get"|"uget"),[Bytes s;Int i] -> Some (of_int (Char.code s.[Z.to_int i]))
  | "get!",[Bytes s;Int i] ->
      Some (of_int (if Z.lt i (Z.of_int (String.length s)) then Char.code s.[Z.to_int i] else 0))
  | ("set"|"uset"|"set!"),[Bytes s;Int i;Int b] ->
      if Z.geq i (Z.of_int (String.length s)) then Some (Bytes s) else
      (let t = Bytes.of_string s in
       Bytes.set t (Z.to_int i) (Char.chr (Z.to_int b)); Some (Bytes (Bytes.to_string t)))
  | ("decEq"|"beq"),[Bytes a;Bytes b] -> flag (String.equal a b)
  | "decidableLT",[Bytes a;Bytes b] -> flag (String.compare a b < 0)
  | "compare",[Bytes a;Bytes b] ->
      let c = String.compare a b in Some (of_int (if c < 0 then 0 else if c = 0 then 1 else 2))
  | "validateUTF8",[Bytes s] -> flag (String.is_valid_utf_8 s)
  | "hash",[Bytes s] -> Some (Int (wrap 64 (Z.of_int64 (Hash64.string s))))
  (* As Lean defines it: dest up to destOff, then len bytes of src from
     srcOff, then the rest of dest after what they replace; every bound
     clamped to the sizes. *)
  | "copySlice",[Bytes src;Int so;Bytes dest;Int d;Int len;_] ->
      let clamp n limit = if Z.lt n (Z.of_int limit) then Z.to_int n else limit in
      let ns = String.length src and nd = String.length dest in
      let so = clamp so ns and d = clamp d nd in
      let taken = clamp len (ns - so) in
      let rest = min nd (d + taken) in
      Some (Bytes (String.sub dest 0 d ^ String.sub src so taken ^ String.sub dest rest (nd - rest)))
  | ("markLinear"),[v] | "propagateMark",[_;v] -> Some v
  | _ -> None)

(* FloatArray is an array of floats, so it shares the persistent array. *)
let float_array_op op : (value list -> value option) option =
  let in_bounds a i = Z.sign i >= 0 && Z.lt i (Z.of_int a.Varray.length) in
  match op with
  | "mk" | "data" | "markLinear" -> Some (function [v] -> Some v | _ -> None)
  | "propagateMark" -> Some (function [_;v] -> Some v | _ -> None)
  | "emptyWithCapacity" -> Some (fun _ -> Some (Array (Varray.empty ())))
  | "size" | "usize" -> Some (function [Array a] -> Some (of_int a.Varray.length) | _ -> None)
  | "push" -> Some (function [Array a;v] -> Some (Array (Varray.push a v)) | _ -> None)
  | "get" | "uget" | "get!" -> Some (function
      | [Array a;Int i] ->
          Some (if in_bounds a i then Varray.get a (Z.to_int i) else Float 0.)
      | _ -> None)
  | "set" | "uset" | "set!" -> Some (function
      | [Array a;Int i;v] ->
          Some (Array (if in_bounds a i then Varray.set a (Z.to_int i) v else a))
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
  let nat n = Some (Int n) and bool b = Some (of_bool b) in
  match name with
  | "Nat.add" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.add a b)
      | _ -> ignore ctx; None)
  | "Nat.sub" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Natural.sub a b)
      | _ -> ignore ctx; None)
  | "Nat.mul" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.mul a b)
      | _ -> ignore ctx; None)
  | ("Nat.div"|"Nat.divExact") -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Natural.div a b)
      | _ -> ignore ctx; None)
  | "Nat.mod" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Natural.rem a b)
      | _ -> ignore ctx; None)
  | "Nat.pow" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Natural.power a b)
      | _ -> ignore ctx; None)
  | "Nat.gcd" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.gcd a b)
      | _ -> ignore ctx; None)
  | "Nat.land" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.logand a b)
      | _ -> ignore ctx; None)
  | "Nat.lor" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.logor a b)
      | _ -> ignore ctx; None)
  | "Nat.xor" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.logxor a b)
      | _ -> ignore ctx; None)
  | "Nat.shiftLeft" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Natural.shift_left a b)
      | _ -> ignore ctx; None)
  | "Nat.shiftRight" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Natural.shift_right a b)
      | _ -> ignore ctx; None)
  | "Nat.log2" -> Some (fun ctx -> function
      | [Int a] -> nat (Z.of_int (if Z.sign a = 0 then 0 else Z.numbits a - 1))
      | _ -> ignore ctx; None)
  | "Nat.pred" -> Some (fun ctx -> function
      | [Int a] -> nat (Natural.sub a Z.one)
      | _ -> ignore ctx; None)
  | ("Nat.decEq"|"Nat.beq"|"Int.decEq") -> Some (fun ctx -> function
      | [Int a;Int b] -> bool (Z.equal a b)
      | _ -> ignore ctx; None)
  | ("Nat.decLt"|"Int.decLt") -> Some (fun ctx -> function
      | [Int a;Int b] -> bool (Z.lt a b)
      | _ -> ignore ctx; None)
  | ("Nat.decLe"|"Nat.ble"|"Int.decLe") -> Some (fun ctx -> function
      | [Int a;Int b] -> bool (Z.leq a b)
      | _ -> ignore ctx; None)
  | "Int.ofNat" -> Some (fun ctx -> function
      | [Int a] -> nat a
      | _ -> ignore ctx; None)
  | "Int.negSucc" -> Some (fun ctx -> function
      | [Int a] -> nat (Z.neg (Z.succ a))
      | _ -> ignore ctx; None)
  | "Int.neg" -> Some (fun ctx -> function
      | [Int a] -> nat (Z.neg a)
      | _ -> ignore ctx; None)
  | "Int.add" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.add a b)
      | _ -> ignore ctx; None)
  | "Int.sub" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.sub a b)
      | _ -> ignore ctx; None)
  | "Int.mul" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (Z.mul a b)
      | _ -> ignore ctx; None)
  | "Int.natAbs" -> Some (fun ctx -> function
      | [Int a] -> nat (Z.abs a)
      | _ -> ignore ctx; None)
  | "Int.ediv" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (ediv a b)
      | _ -> ignore ctx; None)
  | "Int.emod" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (emod a b)
      | _ -> ignore ctx; None)
  | ("Int.tdiv"|"Int.divExact") -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (if Z.sign b = 0 then Z.zero else Z.div a b)
      | _ -> ignore ctx; None)
  | "Int.tmod" -> Some (fun ctx -> function
      | [Int a;Int b] -> nat (if Z.sign b = 0 then a else Z.rem a b)
      | _ -> ignore ctx; None)
  | "Int.decNonneg" -> Some (fun ctx -> function
      | [Int a] -> bool (Z.sign a >= 0)
      | _ -> ignore ctx; None)
  | "strictOr" -> Some (fun ctx -> function
      | [Int a;Int b] -> bool (Z.sign a <> 0 || Z.sign b <> 0)
      | _ -> ignore ctx; None)
  | "strictAnd" -> Some (fun ctx -> function
      | [Int a;Int b] -> bool (Z.sign a <> 0 && Z.sign b <> 0)
      | _ -> ignore ctx; None)
  | "Char.ofNatAux" -> Some (fun ctx -> function
      | [Int a] -> nat a
      | _ -> ignore ctx; None)
  | "mixHash" -> Some (fun ctx -> function
      | [Int a;Int b] ->
      nat (wrap 64 (Z.of_int64 (Hash64.mix (Z.to_int64_unsigned a) (Z.to_int64_unsigned b))))
      | _ -> ignore ctx; None)
  | "String.hash" -> Some (fun ctx -> function
      | [Str s] -> nat (wrap 64 (Z.of_int64 (Hash64.string s)))
      | _ -> ignore ctx; None)
  | ("String.append"|"String.Internal.append") -> Some (fun ctx -> function
      | [Str a;Str b] -> Some (Str (a ^ b))
      | _ -> ignore ctx; None)
  | "String.decEq" -> Some (fun ctx -> function
      | [Str a;Str b] -> bool (String.equal a b)
      | _ -> ignore ctx; None)
  | "String.decidableLT" -> Some (fun ctx -> function
      | [Str a;Str b] -> bool (String.compare a b < 0)
      | _ -> ignore ctx; None)
  | "String.utf8ByteSize" -> Some (fun ctx -> function
      | [Str s] -> nat (Z.of_int (String.length s))
      | _ -> ignore ctx; None)
  | ("String.length"|"String.Internal.length") -> Some (fun ctx -> function
      | [Str s] -> nat (Z.of_int (chars s))
      | _ -> ignore ctx; None)
  | "String.push" -> Some (fun ctx -> function
      | [Str s;Int c] ->
      let b = Buffer.create (String.length s + 4) in
      Buffer.add_string b s; push_char b (Z.to_int c); Some (Str (Buffer.contents b))
      | _ -> ignore ctx; None)
  | ("String.mk"|"String.ofList") -> Some (fun ctx -> function
      | [cs] ->
      let b = Buffer.create 16 in
      List.iter (fun c -> push_char b (small name c)) (list_of name cs);
      Some (Str (Buffer.contents b))
      | _ -> ignore ctx; None)
  | ("String.Pos.Raw.get"|"String.Internal.get") -> Some (fun ctx -> function
      | [Str s;Int i] ->
      nat (match char_at s (Z.to_int i) with Some (c,_) -> Z.of_int c | None -> default_char)
      | _ -> ignore ctx; None)
  | ("String.Pos.Raw.next"|"String.Internal.next") -> Some (fun ctx -> function
      | [Str s;Int i] ->
      nat (Z.add i (Z.of_int (match char_at s (Z.to_int i) with Some (_,n) -> n | None -> 1)))
      | _ -> ignore ctx; None)
  | ("String.Pos.Raw.atEnd"|"String.Internal.atEnd") -> Some (fun ctx -> function
      | [Str s;Int i] ->
      bool (Z.geq i (Z.of_int (String.length s)))
      | _ -> ignore ctx; None)
  | ("String.Pos.Raw.extract"|"String.Internal.extract") -> Some (fun ctx -> function
      | [Str s;Int b;Int e] ->
      let n = Z.of_int (String.length s) in
      if Z.geq b e || Z.geq b n then Some (Str "") else
      let b = Z.to_int b and e = Z.to_int (Z.min e n) in
      Some (Str (String.sub s b (e-b)))
      | _ -> ignore ctx; None)
  | "String.Internal.isEmpty" -> Some (fun ctx -> function
      | [Str s] -> bool (s = "")
      | _ -> ignore ctx; None)
  | "Array.mk" -> Some (fun ctx -> function
      | [xs] -> Some (Array (Varray.of_array (Array.of_list (list_of name xs))))
      | _ -> ignore ctx; None)
  | "Array.toList" -> Some (fun ctx -> function
      | [Array a] -> Some (to_list (Array.to_list (Varray.to_array a)))
      | _ -> ignore ctx; None)
  | ("Array.mkEmpty"|"Array.emptyWithCapacity") -> Some (fun ctx -> function
      | [_] -> Some (Array (Varray.empty ()))
      | _ -> ignore ctx; None)
  | ("Array.size"|"Array.usize") -> Some (fun ctx -> function
      | [Array a] -> nat (Z.of_int a.Varray.length)
      | _ -> ignore ctx; None)
  | "Array.push" -> Some (fun ctx -> function
      | [Array a;v] -> Some (Array (Varray.push a v))
      | _ -> ignore ctx; None)
  | "Array.pop" -> Some (fun ctx -> function
      | [Array a] -> Some (Array (Varray.pop a))
      | _ -> ignore ctx; None)
  | "Array.replicate" -> Some (fun ctx -> function
      | [Int n;v] -> Some (Array (Varray.of_array (Array.make (Z.to_int n) v)))
      | _ -> ignore ctx; None)
  | ("Array.getInternal"|"Array.getInternalBorrowed"|"Array.uget"|"Array.ugetBorrowed") -> Some (fun ctx -> function
      | [Array a;Int i] ->
      if Z.sign i < 0 || Z.geq i (Z.of_int a.Varray.length) then fail "%s: index out of bounds" name;
      Some (Varray.get a (Z.to_int i))
      | _ -> ignore ctx; None)
  | ("Array.get!Internal"|"Array.get!InternalBorrowed") -> Some (fun ctx -> function
      | [default;Array a;Int i] ->
      Some (if Z.sign i >= 0 && Z.lt i (Z.of_int a.Varray.length) then Varray.get a (Z.to_int i)
            else default)
      | _ -> ignore ctx; None)
  | ("Array.set"|"Array.uset"|"Array.set!") -> Some (fun ctx -> function
      | [Array a;Int i;v] ->
      if Z.sign i < 0 || Z.geq i (Z.of_int a.Varray.length) then
        (if name = "Array.set!" then Some (Array a) else fail "%s: index out of bounds" name)
      else Some (Array (Varray.set a (Z.to_int i) v))
      | _ -> ignore ctx; None)
  | ("Array.swap"|"Array.swapIfInBounds") -> Some (fun ctx -> function
      | [Array a;Int i;Int j] ->
      let n = Z.of_int a.Varray.length in
      if Z.geq i n || Z.geq j n then Some (Array a) else
      (let i = Z.to_int i and j = Z.to_int j in
       let x = Varray.get a i and y = Varray.get a j in
       Some (Array (Varray.set (Varray.set a i y) j x)))
      | _ -> ignore ctx; None)
  | ("Array.markLinear"|"Runtime.markPersistent"|"Runtime.markMultiThreaded") -> Some (fun ctx -> function
      | [v] -> Some v
      | _ -> ignore ctx; None)
  | "ST.Prim.mkRef" -> Some (fun ctx -> function
      | [v] -> Some (Cell {contents=v;id=0})
      | _ -> ignore ctx; None)
  | ("ST.Prim.Ref.get"|"ST.Prim.Ref.take") -> Some (fun ctx -> function
      | [Cell r] -> Some r.contents
      | _ -> ignore ctx; None)
  | "ST.Prim.Ref.put" -> Some (fun ctx -> function
      | [Cell r;v] -> r.contents <- v; Some unit
      | _ -> ignore ctx; None)
  | "ST.Prim.Ref.swap" -> Some (fun ctx -> function
      | [Cell r;v] -> let old = r.contents in r.contents <- v; Some old
      | _ -> ignore ctx; None)
  | "ST.Prim.Ref.ptrEq" -> Some (fun ctx -> function
      | [Cell a;Cell b] -> bool (a == b)
      | _ -> ignore ctx; None)
  | ("Thunk.pure") -> Some (fun ctx -> function
      | [v] -> Some (Thunk (Lazy.from_val v))
      | _ -> ignore ctx; None)
  | "Thunk.mk" -> Some (fun ctx -> function
      | [f] -> Some (Thunk (lazy (ctx.apply f [unit])))
      | _ -> ignore ctx; None)
  | "Thunk.get" -> Some (fun ctx -> function
      | [Thunk t] -> Some (Lazy.force t)
      | _ -> ignore ctx; None)
  | "getObjTagNat" -> Some (fun ctx -> function
      | [v] ->
      nat (match v with Obj o -> Z.of_int o.tag | Int n -> n | _ -> Z.zero)
      | _ -> ignore ctx; None)
  | "System.Platform.getNumBits" -> Some (fun ctx -> function
      | [_] -> nat (Z.of_int 64)
      | _ -> ignore ctx; None)
  | ("Array.propagateMark"|"String.propagateMark") -> Some (fun ctx -> function
      | [_;v] -> Some v
      | _ -> ignore ctx; None)
  | "String.markLinear" -> Some (fun ctx -> function
      | [v] -> Some v
      | _ -> ignore ctx; None)
  | "String.compare" -> Some (fun ctx -> function
      | [Str a;Str b] ->
      let c = String.compare a b in nat (Z.of_int (if c < 0 then 0 else if c = 0 then 1 else 2))
      | _ -> ignore ctx; None)
  | ("String.extract") -> Some (fun ctx -> function
      | [Str s;Int b;Int e] ->
      let n = Z.of_int (String.length s) in
      if Z.geq b e || Z.geq b n then Some (Str "") else
      let b = Z.to_int b and e = Z.to_int (Z.min e n) in
      Some (Str (String.sub s b (e-b)))
      | _ -> ignore ctx; None)
  | ("String.decodeChar"|"String.get"|"String.get'"|"String.get!"|"String.Pos.Raw.get'"
    |"String.Pos.Raw.get!") -> Some (fun ctx -> function
      | [Str s;Int i] ->
      nat (match char_at s (Z.to_int i) with Some (c,_) -> Z.of_int c | None -> default_char)
      | _ -> ignore ctx; None)
  | ("String.next"|"String.next'"|"String.Pos.next"|"String.Pos.Raw.next'") -> Some (fun ctx -> function
      | [Str s;Int i] ->
      nat (Z.add i (Z.of_int (match char_at s (Z.to_int i) with Some (_,n) -> n | None -> 1)))
      | _ -> ignore ctx; None)
  | "String.atEnd" -> Some (fun ctx -> function
      | [Str s;Int i] -> bool (Z.geq i (Z.of_int (String.length s)))
      | _ -> ignore ctx; None)
  | ("String.getUTF8Byte"|"String.getUtf8Byte"|"String.Internal.getUTF8Byte"
    |"String.Internal.ugetUTF8Byte") -> Some (fun ctx -> function
      | [Str s;Int i] -> nat (Z.of_int (Char.code s.[Z.to_int i]))
      | _ -> ignore ctx; None)
  | "Lean.Name.beq" -> Some (fun ctx -> function
      | [a;b] -> bool (name_eq a b)
      | _ -> ignore ctx; None)
  | "String.Slice.Pattern.Internal.memcmpStr" -> Some (fun ctx -> function
      | [Str a;Str b;Int i;Int j;Int n] ->
      let i = Z.to_int i and j = Z.to_int j and n = Z.to_int n in
      bool (i + n <= String.length a && j + n <= String.length b
            && String.equal (String.sub a i n) (String.sub b j n))
      | _ -> ignore ctx; None)
  | ("String.Pos.set"|"String.Pos.Raw.set"|"String.set") -> Some (fun ctx -> function
      | [Str s;Int i;Int c] ->
      Some (Str (replace_char s (Z.to_int i) (Z.to_int c)))
      | _ -> ignore ctx; None)
  | ("String.Pos.Raw.prev"|"String.prev") -> Some (fun ctx -> function
      | [Str s;Int i] ->
      (* Step back over continuation bytes to the previous character. *)
      let i = Z.to_int (Z.min i (Z.of_int (String.length s))) in
      let rec back j =
        if j <= 0 then 0
        else if Char.code s.[j] land 0xc0 = 0x80 then back (j-1) else j in
      nat (Z.of_int (if i <= 0 then 0 else back (i-1)))
      | _ -> ignore ctx; None)
  | "String.toByteArray" -> Some (fun ctx -> function
      | [Str s] -> Some (Bytes s)
      | _ -> ignore ctx; None)
  | "String.ofByteArray" -> Some (fun ctx -> function
      | [Bytes s] -> Some (Str s)
      | _ -> ignore ctx; None)
  | "panicCore" -> Some (fun ctx -> function
      | [default;Str msg] -> prerr_endline msg; Some default
      | _ -> ignore ctx; None)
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
      match ctx.call "Lean.Name.demangle?" [Str stem] with
      | Int _ -> []
      | some ->
          let rec parts acc n = if Ir_value.is_ctor n then
              let c = match field_of n 1 with Str s -> s | Int z -> Z.to_string z | _ -> "?" in
              parts (c :: acc) (field_of n 0) else acc in
          let rec suffixes = function
            | [] -> [] | _ :: rest as l -> String.concat "." l :: suffixes rest in
          suffixes (parts [] (field_of some 0))

let resolve_object name : (context -> value list -> value option) option =
  let ok = Option.some in
  let slice what = function
    | Obj {fields=[|(Str s | Bytes s);Int b;Int e|];_} ->
        let n = String.length s in
        let b = min n (Z.to_int b) and e = min n (Z.to_int e) in
        String.sub s b (max 0 (e - b))
    | v -> fail "%s: expected a slice, found a %s" what (kind v) in
  let boundary s i = i = String.length s || (i < String.length s && Char.code s.[i] land 0xc0 <> 0x80) in
  match name with
  | "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore" -> Some (fun ctx -> function
      | [Str sym] ->
          Some (Ir_os.result (fun () ->
            of_bool (List.exists ctx.initialize (module_of_symbol ctx sym))))
      | _ -> None)
  | "Nat.powMod" -> Some (fun _ -> function
      | [Int b;Int e;Int m] -> ok (Int (if Z.sign m = 0 then Z.pow b (Z.to_int e) else Z.powm b e m))
      | _ -> None)
  | "String.Pos.Raw.isValid" -> Some (fun _ -> function
      | [Str s;Int i] -> ok (of_bool (Z.fits_int i && boundary s (Z.to_int i))) | _ -> None)
  | "String.get?" | "String.Pos.Raw.get?" -> Some (fun _ -> function
      | [Str s;Int i] ->
          ok (match if Z.fits_int i then char_at s (Z.to_int i) else None with
              | Some (c,_) when boundary s (Z.to_int i) -> obj 1 [|of_int c|]
              | _ -> unit)
      | _ -> None)
  | "String.Slice.hash" -> Some (fun _ -> function
      | [v] -> ok (Int (wrap 64 (Z.of_int64 (Hash64.string (slice name v))))) | _ -> None)
  | "String.Slice.instDecidableLt" -> Some (fun _ -> function
      | [a;b] -> ok (of_bool (String.compare (slice name a) (slice name b) < 0)) | _ -> None)
  | "ByteSlice.beq" -> Some (fun _ -> function
      | [a;b] -> ok (of_bool (String.equal (slice name a) (slice name b))) | _ -> None)
  | "ptrAddrUnsafe" -> Some (fun _ -> function [a] -> ok (Int (Z.of_int (address a))) | _ -> None)
  (* For sharing common subterms: one level of structure, whose fields
     must be the same objects. *)
  | "ShareCommon.Object.eq" -> Some (fun _ -> function
      | [Obj a;Obj b] ->
          ok (of_bool (a == b || (a.tag = b.tag && Bytes.equal a.scalars b.scalars
            && Array.length a.fields = Array.length b.fields
            && Array.for_all2 (fun x y -> address x = address y) a.fields b.fields)))
      | [a;b] -> ok (of_bool (address a = address b))
      | _ -> None)
  | "ShareCommon.Object.hash" -> Some (fun _ -> function
      | [Obj o] ->
          ok (Int (Z.of_int (Hashtbl.hash (o.tag, Bytes.to_string o.scalars,
                                           Array.map address o.fields))))
      | [a] -> ok (Int (Z.of_int (Hashtbl.hash (address a))))
      | _ -> None)
  | "isExclusiveUnsafe" -> Some (fun _ _ -> ok (of_bool false))
  | "isScalarObj" -> Some (fun _ -> function
      | [Int n] -> ok (of_bool (Z.numbits n < 63)) | [_] -> ok (of_bool false) | _ -> None)
  | "ShareCommon.shareCommon'" -> Some (fun _ -> function [a] -> ok a | _ -> None)
  | "ShareCommon.State.shareCommon" -> Some (fun _ -> function
      | [_;s;a] -> ok (obj 0 [|a;s|]) | _ -> None)
  | "Void.mk" -> Some (fun _ _ -> ok unit)
  | "sorryAx" -> Some (fun _ _ -> fail "executed 'sorry'")
  | "Lean.BinderInfo.toUInt64" -> Some (fun _ -> function [Int b] -> ok (Int b) | _ -> None)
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
    List.find_map (fun resolve -> resolve name) [resolve_named;resolve_object;Ir_expr.resolve;Ir_mvars.resolve;Ir_os.resolve;Ir_task.resolve;Ir_async.resolve;Ir_region.resolve;Ir_kernel.resolve;Ir_env.resolve;Ir_inductive.resolve] in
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
              Some (fun _ args -> match args with [Int _ as b] -> Some b | _ -> None)
          | _ -> named name
