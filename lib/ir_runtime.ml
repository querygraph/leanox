(* Definitions for the functions Lean IR declares extern. Arguments
   arrive without erased and void positions, in declaration order. Each
   entry follows the semantics of the corresponding Lean definition.
   Machine words wrap at their width and live in the same integer
   representation as other scalars. A signed word (Int8 to Int64, ISize)
   is held as its unsigned bit pattern, as Lean lays it out; only the
   operations that read its sign differ. *)
open Ir_value

type context = { apply : value -> value list -> value }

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

let word ~signed bits op args =
  let w n = Some (Int (wrap bits n)) and flag x = Some (of_bool x) in
  (* What the pattern stands for: its signed value for a signed word. *)
  let v n = if signed then signed_value bits n else n in
  (* Shift amounts are taken modulo the width, as a non-negative number. *)
  let shift n = Z.to_int (Z.erem (v n) (Z.of_int bits)) in
  match op,args with
  | "add",[Int a;Int b] -> w (Z.add a b)
  | "sub",[Int a;Int b] -> w (Z.sub a b)
  | "mul",[Int a;Int b] -> w (Z.mul a b)
  (* Division truncates toward zero and the remainder takes the sign of
     the dividend (BitVec.sdiv, srem); by zero, the quotient is zero and
     the remainder the dividend. For unsigned words these are Nat's. *)
  | "div",[Int a;Int b] -> w (if Z.sign b = 0 then Z.zero else Z.div (v a) (v b))
  | "mod",[Int a;Int b] -> w (if Z.sign b = 0 then a else Z.rem (v a) (v b))
  | "abs",[Int a] -> w (Z.abs (v a))
  | "land",[Int a;Int b] -> w (Z.logand a b)
  | "lor",[Int a;Int b] -> w (Z.logor a b)
  | "xor",[Int a;Int b] -> w (Z.logxor a b)
  | "shiftLeft",[Int a;Int n] -> w (Z.shift_left a (shift n))
  | "shiftRight",[Int a;Int n] -> w (Z.shift_right (v a) (shift n))
  | "complement",[Int a] -> w (Z.lognot a)
  | "neg",[Int a] -> w (Z.neg a)
  | "decEq",[Int a;Int b] -> flag (Z.equal a b)
  | "decLt",[Int a;Int b] -> flag (Z.lt (v a) (v b))
  | "decLe",[Int a;Int b] -> flag (Z.leq (v a) (v b))
  | "repr",[Int a] -> Some (Str (Z.to_string (v a)))
  | ("ofNat"|"ofNatLT"|"ofNat32"|"ofInt"),[Int a] -> w a
  | ("toNat"|"toBitVec"|"ofBitVec"),[Int a] -> Some (Int a)
  | "toInt",[Int a] -> Some (Int (v a))
  (* Conversions between signed words sign-extend or truncate. *)
  | "toInt8",[Int a] -> Some (Int (wrap 8 (v a)))
  | "toInt16",[Int a] -> Some (Int (wrap 16 (v a)))
  | "toInt32",[Int a] -> Some (Int (wrap 32 (v a)))
  | ("toInt64"|"toISize"),[Int a] -> Some (Int (wrap 64 (v a)))
  | "toUInt8",[Int a] -> Some (Int (wrap 8 a))
  | "toUInt16",[Int a] -> Some (Int (wrap 16 a))
  | "toUInt32",[Int a] -> Some (Int (wrap 32 a))
  | ("toUInt64"|"toUSize"),[Int a] -> Some (Int (wrap 64 a))
  | "log2",[Int a] -> Some (of_int (if Z.sign a = 0 then 0 else Z.numbits a - 1))
  | ("toFloat"|"toFloat32"),[Int a] -> Some (Float (Z.to_float (v a)))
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

let rec name_eq a b = match a,b with
  | Int a,Int b -> Z.equal a b
  | Obj a,Obj b ->
      a == b || (a.tag = b.tag && Bytes.equal a.scalars b.scalars
      && (match a.fields.(1),b.fields.(1) with
          | Str x,Str y -> String.equal x y
          | Int x,Int y -> Z.equal x y
          | _ -> false)
      && name_eq a.fields.(0) b.fields.(0))
  | _ -> false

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

(* Conversions to machine words saturate, and NaN becomes zero. *)
let float_to_word bits f =
  if Float.is_nan f then Z.zero else
  let top = mask bits in
  if f <= 0. then Z.zero else if f >= Z.to_float top then top else Z.of_float f

let float_op op args =
  let flag b = Some (of_bool b) in
  match op,args with
  | "ofBits",[Int n] -> Some (Float (Int64.float_of_bits (Z.to_int64_unsigned n)))
  | "toBits",[Float f] -> Some (Int (Z.of_int64_unsigned (Int64.bits_of_float f)))
  | "ofNat",[Int n] -> Some (Float (Z.to_float n))
  | "ofInt",[Int n] -> Some (Float (Z.to_float n))
  | "ofScientific",[Int m;Int sign;Int e] ->
      Some (Float (float_of_string
        (Z.to_string m ^ "e" ^ (if Z.sign sign <> 0 then "-" else "") ^ Z.to_string e)))
  | "toString",[Float f] ->
      Some (Str (if Float.is_nan f then "NaN" else if f = infinity then "inf"
                 else if f = neg_infinity then "-inf" else Printf.sprintf "%f" f))
  | ("decLt"|"lt"),[Float a;Float b] -> flag (a < b)
  | ("decLe"|"le"),[Float a;Float b] -> flag (a <= b)
  | "beq",[Float a;Float b] -> flag (a = b)
  | "isNaN",[Float a] -> flag (Float.is_nan a)
  | "isInf",[Float a] -> flag (Float.is_integer a = false && not (Float.is_nan a) && Float.abs a = infinity)
  | "isFinite",[Float a] -> flag (Float.is_finite a)
  | "toUInt8",[Float f] -> Some (Int (float_to_word 8 f))
  | "toUInt16",[Float f] -> Some (Int (float_to_word 16 f))
  | "toUInt32",[Float f] -> Some (Int (float_to_word 32 f))
  | ("toUInt64"|"toUSize"),[Float f] -> Some (Int (float_to_word 64 f))
  | _,[Float a] -> Option.map (fun f -> Float (f a)) (float1 op)
  | _,[Float a;Float b] -> Option.map (fun f -> Float (f a b)) (float2 op)
  | _ -> None

let byte_op op args =
  let flag b = Some (of_bool b) in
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
  | "validateUTF8",[Bytes s] -> flag (String.is_valid_utf_8 s)
  | "hash",[Bytes s] -> Some (Int (wrap 64 (Z.of_int64 (Hash64.string s))))
  | ("markLinear"),[v] | "propagateMark",[_;v] -> Some v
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
      | [Array a] -> nat (Z.of_int a.length)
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
      if Z.sign i < 0 || Z.geq i (Z.of_int a.length) then fail "%s: index out of bounds" name;
      Some (Varray.get a (Z.to_int i))
      | _ -> ignore ctx; None)
  | ("Array.get!Internal"|"Array.get!InternalBorrowed") -> Some (fun ctx -> function
      | [default;Array a;Int i] ->
      Some (if Z.sign i >= 0 && Z.lt i (Z.of_int a.length) then Varray.get a (Z.to_int i)
            else default)
      | _ -> ignore ctx; None)
  | ("Array.set"|"Array.uset"|"Array.set!") -> Some (fun ctx -> function
      | [Array a;Int i;v] ->
      if Z.sign i < 0 || Z.geq i (Z.of_int a.length) then
        (if name = "Array.set!" then Some (Array a) else fail "%s: index out of bounds" name)
      else Some (Array (Varray.set a (Z.to_int i) v))
      | _ -> ignore ctx; None)
  | ("Array.swap"|"Array.swapIfInBounds") -> Some (fun ctx -> function
      | [Array a;Int i;Int j] ->
      let n = Z.of_int a.length in
      if Z.geq i n || Z.geq j n then Some (Array a) else
      (let i = Z.to_int i and j = Z.to_int j in
       let x = Varray.get a i and y = Varray.get a j in
       Some (Array (Varray.set (Varray.set a i y) j x)))
      | _ -> ignore ctx; None)
  | ("Array.markLinear"|"Runtime.markPersistent"|"Runtime.markMultiThreaded") -> Some (fun ctx -> function
      | [v] -> Some v
      | _ -> ignore ctx; None)
  | "ST.Prim.mkRef" -> Some (fun ctx -> function
      | [v] -> Some (Cell (ref v))
      | _ -> ignore ctx; None)
  | ("ST.Prim.Ref.get"|"ST.Prim.Ref.take") -> Some (fun ctx -> function
      | [Cell r] -> Some !r
      | _ -> ignore ctx; None)
  | "ST.Prim.Ref.put" -> Some (fun ctx -> function
      | [Cell r;v] -> r := v; Some unit
      | _ -> ignore ctx; None)
  | "ST.Prim.Ref.swap" -> Some (fun ctx -> function
      | [Cell r;v] -> let old = !r in r := v; Some old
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

(* Choose the definition once for each function, or none. Word, float and byte
   array families share one implementation across their widths. *)
let resolve name =
  match String.index_opt name '.' with
  | None -> resolve_named name
  | Some i ->
      let family = String.sub name 0 i
      and op = String.sub name (i+1) (String.length name - i - 1) in
      match width family with
      | Some (bits,signed) -> Some (fun _ args -> word ~signed bits op args)
      | None ->
          match family with
          | "Float" -> Some (fun _ args -> float_op op args)
          | "ByteArray" -> Some (fun _ args -> byte_op op args)
          | "Bool" when String.starts_with ~prefix:"to" op ->
              Some (fun _ args -> match args with [Int _ as b] -> Some b | _ -> None)
          | _ -> resolve_named name
