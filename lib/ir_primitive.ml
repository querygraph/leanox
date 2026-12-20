(* Runtime operations that take their inputs directly and do not need
   the machine context. A resolved call can take operands from the frame.
   Constructor arguments may still be mapped. Use Ir_value.tag, field
   and scalar accessors, or pass the value through unchanged.
   Higher-order calls use the same implementation through [apply]. *)
open Ir_value

type t =
  | Unary of (value -> value)
  | Binary of (value -> value -> value)
  | Ternary of (value -> value -> value -> value)

let unary f = Some (Unary f)
let binary f = Some (Binary f)
let ternary f = Some (Ternary f)

let apply op (_ : context) args = match op,args with
  | Unary f,[a] -> Some (f a)
  | Binary f,[a;b] -> Some (f a b)
  | Ternary f,[a;b;c] -> Some (f a b c)
  | _ -> None

(* Round toward negative infinity for a positive divisor, as Int.ediv. *)
let ediv a b = if Z.sign b = 0 then Z.zero else Z.ediv a b
let emod a b = if Z.sign b = 0 then a else Z.erem a b

let in_bounds a i = Z.sign i >= 0 && Z.lt i (Z.of_int a.Varray.length)

(* Lean explicitly requests process lifetime for the entire graph.
   Keep the root itself, including library handles nested in records. *)
let roots : value list Atomic.t = Atomic.make []
let rec retain v =
  let old = Atomic.get roots in
  if not (Atomic.compare_and_set roots old (v :: old)) then retain v

(* A process that runs several of Lean's main programs in turn (ir_main
   --compile-many) ends each one's "process lifetime" when it returns:
   the roots it added are dropped, those from before it are kept. Lean's
   front end marks every imported environment and its snapshot tree
   persistent, so without this a runner would keep every module's. *)
let with_lifetime f =
  let before = Atomic.get roots in
  Fun.protect f ~finally:(fun () -> Atomic.set roots before)

let named name =
  let[@inline] nat1 f = unary (fun a -> of_z (f (to_z a))) in
  let[@inline] nat2 f = binary (fun a b -> of_z (f (to_z a) (to_z b))) in
  let[@inline] int2 f = binary (fun a b -> Integer.of_z (f (Integer.to_z a) (Integer.to_z b))) in
  let[@inline] test2 read f = binary (fun a b -> of_bool (f (read a) (read b))) in
  match name with
  | "Nat.add" -> nat2 Z.add
  | "Nat.sub" -> nat2 Natural.sub
  | "Nat.mul" -> nat2 Z.mul
  | "Nat.div" | "Nat.divExact" -> nat2 Natural.div
  | "Nat.mod" -> nat2 Natural.rem
  | "Nat.pow" -> nat2 Natural.power
  | "Nat.gcd" -> nat2 Z.gcd
  (* Lean 4.37: the trailing zero bits of the magnitude, zero for zero. *)
  | "Nat.trailingZeros" -> unary (fun n ->
      let n = to_z n in of_z (Z.of_int (if Z.sign n = 0 then 0 else Z.trailing_zeros n)))
  | "Int.trailingZeros" -> unary (fun i ->
      let i = Integer.to_z i in of_z (Z.of_int (if Z.sign i = 0 then 0 else Z.trailing_zeros i)))
  | "Nat.extendedGcd" -> binary (fun a b ->
      let g,s,t = Natural.extended_gcd (to_z a) (to_z b) in
      obj 0 [|of_z g;Integer.of_z s;Integer.of_z t|])
  (* lean_uint64_mul_mod: the wrapped product when the modulus is zero. *)
  | "UInt64.mulMod" -> ternary (fun a b m ->
      let a = to_uint64 a and b = to_uint64 b and m = to_uint64 m in
      if m = 0L then of_uint64 (Int64.mul a b) else
      let u = Z.of_int64_unsigned in
      of_uint64 (Z.to_int64_unsigned (Z.rem (Z.mul (u a) (u b)) (u m))))
  | "Nat.land" -> nat2 Z.logand
  | "Nat.lor" -> nat2 Z.logor
  | "Nat.xor" -> nat2 Z.logxor
  | "Nat.shiftLeft" -> nat2 Natural.shift_left
  | "Nat.shiftRight" -> nat2 Natural.shift_right
  | "Nat.log2" -> nat1 (fun a -> Z.of_int (if Z.sign a = 0 then 0 else Z.numbits a - 1))
  | "Nat.pred" -> nat1 (fun a -> Natural.sub a Z.one)
  | "Nat.decEq" | "Nat.beq" -> test2 to_z Z.equal
  | "Nat.decLt" -> test2 to_z Z.lt
  | "Nat.decLe" | "Nat.ble" -> test2 to_z Z.leq
  | "Char.ofNatAux" -> nat1 Fun.id
  | "Int.decEq" -> test2 Integer.to_z Z.equal
  | "Int.decLt" -> test2 Integer.to_z Z.lt
  | "Int.decLe" -> test2 Integer.to_z Z.leq
  | "Int.ofNat" -> unary (fun a -> Integer.of_z (to_z a))
  | "Int.negSucc" -> unary (fun a -> Integer.of_z (Z.neg (Z.succ (to_z a))))
  | "Int.neg" -> unary (fun a -> Integer.of_z (Z.neg (Integer.to_z a)))
  | "Int.natAbs" -> unary (fun a -> of_z (Z.abs (Integer.to_z a)))
  | "Int.add" -> int2 Z.add
  | "Int.sub" -> int2 Z.sub
  | "Int.mul" -> int2 Z.mul
  | "Int.ediv" -> int2 ediv
  | "Int.emod" -> int2 emod
  | "Int.tdiv" | "Int.divExact" -> int2 (fun a b -> if Z.sign b = 0 then Z.zero else Z.div a b)
  | "Int.tmod" -> int2 (fun a b -> if Z.sign b = 0 then a else Z.rem a b)
  | "Int.decNonneg" -> unary (fun a -> of_bool (Z.sign (Integer.to_z a) >= 0))
  | "strictOr" -> test2 to_z (fun a b -> Z.sign a <> 0 || Z.sign b <> 0)
  | "strictAnd" -> test2 to_z (fun a b -> Z.sign a <> 0 && Z.sign b <> 0)
  | "mixHash" -> binary (fun a b ->
      of_uint64 (box64 (Ir_word_extern.mix_hash (unbox64 (to_uint64 a)) (unbox64 (to_uint64 b)))))
  | "mixHash32" -> binary (fun a b -> of_int (Hash64.mix32 (to_int a) (to_int b)))
  | "Lean.Literal.natHash" -> unary (fun n -> of_uint64 (Hash64.nat_hash (to_z n)))
  | "Lean.Expr.data" -> unary (fun e -> of_uint64 (box64 (Ir_word_extern.expr_data e)))
  | "Lean.Expr.mkAppData" -> binary (fun f a ->
      of_uint64 (box64 (Ir_word_extern.mk_app_data (unbox64 (to_uint64 f)) (unbox64 (to_uint64 a)))))
  | "Lean.Level.beq" -> binary (fun a b -> of_bool (Ir_expr.level_eq a b))
  | "Thunk.get" -> unary force
  | "getObjTagNat" -> unary (fun v ->
      if is_scalar v then of_z (Z.extract (to_z v) 0 32)
      else if Integer.accepts v then of_int 250
      else if is_ctor v then of_int (tag v) else unit)
  | "System.Platform.getNumBits" -> unary (fun _ -> of_int 64)
  | "panicCore" -> binary (fun default msg -> prerr_endline (to_string msg); default)
  | "Lean.Name.beq" -> binary (fun a b -> of_bool (Ir_expr.name_eq a b))
  | "ptrAddrUnsafe" -> unary pointer
  | "Array.mk" -> unary (fun xs -> of_array (Array.of_list (list_of name xs)))
  | "Array.toList" -> unary (fun a -> to_list (Array.to_list (to_array a)))
  | "Array.mkEmpty" | "Array.emptyWithCapacity" -> unary (fun _ -> of_varray (Varray.empty ()))
  | "Array.size" | "Array.usize" -> unary (fun a -> of_int (to_varray a).Varray.length)
  | "Array.push" -> binary (fun a v -> of_varray (Varray.push (to_varray a) v))
  | "Array.pop" -> unary (fun a -> of_varray (Varray.pop (to_varray a)))
  | "Array.replicate" -> binary (fun n v -> of_array (Array.make (to_int n) v))
  | "Array.getInternal" | "Array.getInternalBorrowed" | "Array.uget" | "Array.ugetBorrowed" ->
      binary (fun a i ->
        let a = to_varray a and i = to_z i in
        if not (in_bounds a i) then fail "%s: index out of bounds" name;
        Varray.get a (Z.to_int i))
  | "Array.get!Internal" | "Array.get!InternalBorrowed" -> ternary (fun default a i ->
      let a = to_varray a and i = to_z i in
      if in_bounds a i then Varray.get a (Z.to_int i) else default)
  | "Array.set" | "Array.uset" | "Array.set!" -> ternary (fun v i x ->
      let a = to_varray v and i = to_z i in
      if in_bounds a i then of_varray (Varray.set a (Z.to_int i) x)
      else if name = "Array.set!" then v else fail "%s: index out of bounds" name)
  | "Array.swap" | "Array.swapIfInBounds" -> ternary (fun v i j ->
      let a = to_varray v and i = to_z i and j = to_z j in
      if not (in_bounds a i && in_bounds a j) then v else
      of_varray (Varray.swap a (Z.to_int i) (Z.to_int j)))
  | "Runtime.markPersistent" -> unary (fun v -> retain v; v)
  | "Runtime.forget" -> unary (fun v -> retain v; unit)
  | "Array.markLinear" | "Runtime.markMultiThreaded" | "String.markLinear" | "ByteArray.markLinear" ->
      unary Fun.id
  | "Array.propagateMark" | "String.propagateMark" | "ByteArray.propagateMark" -> binary (fun _ v -> v)
  | "ST.Prim.mkRef" -> unary of_ref
  | "ST.Prim.Ref.get" | "ST.Prim.Ref.take" -> unary ref_get
  | "ST.Prim.Ref.put" -> binary (fun r v -> ref_set r v; unit)
  | "ST.Prim.Ref.swap" -> binary (fun r v -> let old = ref_get r in ref_set r v; old)
  | "ST.Prim.Ref.ptrEq" -> binary (fun a b -> of_bool (same a b))
  | "Thunk.pure" -> unary (fun v -> of_thunk (Lazy.from_val v))
  | _ when name = "Lean.BinderInfo.toUInt64" || String.starts_with ~prefix:"Bool.to" name ->
      unary (fun b -> if is_num b then b else fail "runtime function %s rejected its arguments" name)
  | _ -> None
