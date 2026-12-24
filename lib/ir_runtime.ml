(* Definitions for the functions Lean IR declares extern. Arguments
   arrive without erased and void positions, in declaration order. Each
   entry follows the semantics of the corresponding Lean definition.
   Ir_word handles fixed-width arithmetic and conversions. *)
open Ir_value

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
  let r f = if single then Ir_word.to_single f else f in
  let num f = Some (of_float (r f)) and flag b = Some (of_bool b) in
  let unary f = Some (function [a] -> f (to_float a) | _ -> None) in
  let binary f = Some (function [a;b] -> f (to_float a) (to_float b) | _ -> None) in
  match op with
  (* The IEEE model of a float is its bit pattern (ofModel and toModel
     are lean_float32_of_bits and lean_float32_to_bits). Lean has one
     NaN: which one a processor makes, and its payload, never show. *)
  | "ofBits" | "ofModel" -> Some (function
      | [n] ->
          let f = if single then Int32.float_of_bits (Z.to_int32_unsigned (to_z n))
            else Int64.float_of_bits (to_uint64 n) in
          Some (of_float (if Float.is_nan f then Float.quiet_nan else f))
      | _ -> None)
  | "toBits" | "toModel" -> unary (fun f ->
      let nan = Float.is_nan f in
      Some (if single then of_z (Z.of_int32_unsigned (if nan then 0x7fc00000l else Int32.bits_of_float f))
            else of_uint64 (if nan then 0x7ff8000000000000L else Int64.bits_of_float f)))
  | "ofNat" | "ofInt" ->
      let read = if op = "ofNat" then to_z else Integer.to_z in
      Some (function [n] -> Some (of_float (Ir_word.float_of_z ~single (read n))) | _ -> None)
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
  | "toFloat" -> unary (fun a -> Some (of_float a))
  | "toFloat32" -> unary (fun a -> Some (of_float (Ir_word.to_single a)))
  | "frExp" -> unary (fun a ->
      let m,e = Float.frexp a in
      let mantissa = box (if single then Ir.Float32 else Ir.Float) (of_float m) in
      Some (obj 0 [|mantissa; Integer.of_z (Z.of_int (if Float.is_finite a then e else 0))|]))
  | "scaleB" -> Some (function
      | [a;i] ->
          (* Exponents beyond any float's range scale to zero or infinity. *)
          let i = Integer.to_z i in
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
  | _ when String.starts_with ~prefix:"to" op ->
      Option.bind (Ir_word.target op) (fun width ->
        let convert = Ir_word.from_float width in
        unary (fun a -> Some (convert a)))
  | _ ->
      match float1 op with
      | Some f -> unary (fun a -> num (f a))
      | None -> Option.map (fun f -> function [a;b] -> num (f (to_float a) (to_float b)) | _ -> None) (float2 op)

(* FloatArray is an array of floats, so it shares the persistent array. *)
let float_array_op op : (value list -> value option) option =
  let in_bounds = Ir_primitive.in_bounds in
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

(* Match the entire initialization stem. A suffix such as Init can be
   a different linked module, in which case Lean would skip the imported
   module's interpreted initializers. *)
let module_of_symbol (ctx:context) sym =
  let strip prefix s =
    if String.starts_with ~prefix s
    then Some (String.sub s (String.length prefix) (String.length s - String.length prefix))
    else None in
  let sym = match strip "meta_" sym with
    | Some s -> s | None -> Option.value (strip "runtime_" sym) ~default:sym in
  match strip "initialize_" sym with
  | None -> None
  | Some stem ->
      match to_option (ctx.call "Lean.Name.demangle?" [of_string stem]) with
      | None -> None
      | Some name ->
          let rec parts acc n = if is_ctor n then
              let c = field_of n 1 in
              let c = if is_string c then to_string c else if is_num c then Z.to_string (to_z c) else "?" in
              parts (c :: acc) (field_of n 0) else acc in
          Some (`Symbol (parts [] name))

let resolve_object name : (context -> value list -> value option) option =
  let ok = Option.some in
  match name with
  | "Thunk.mk" -> Some (fun ctx -> function
      | [f] -> Some (of_thunk (lazy (ctx.apply f [unit])))
      | _ -> None)
  | "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore" -> Some (fun ctx -> function
      | [sym] ->
          Some (Ir_os.result (fun () ->
            of_bool (Option.fold ~none:false ~some:ctx.initialize (module_of_symbol ctx (to_string sym)))))
      | _ -> None)
  | "Nat.powMod" -> Some (fun _ -> function
      | [b;e;m] ->
          let b = to_z b and e = to_z e and m = to_z m in
          ok (of_z (if Z.sign m = 0 then Z.pow b (Z.to_int e) else Z.powm b e m))
      | _ -> None)
  (* For sharing common subterms. *)
  | "ShareCommon.Object.eq" -> Some (fun _ -> function
      | [a;b] -> ok (of_bool (shallow_equal a b)) | _ -> None)
  | "ShareCommon.Object.hash" -> Some (fun _ -> function
      | [a] -> ok (of_int (shallow_hash a)) | _ -> None)
  | "isExclusiveUnsafe" -> Some (fun _ _ -> ok (of_bool false))
  | "isScalarObj" -> Some (fun _ -> function
      | [v] -> ok (of_bool (is_scalar v)) | _ -> None)
  | "ShareCommon.shareCommon'" -> Some (fun _ -> function [a] -> ok (share_common a) | _ -> None)
  | "ShareCommon.State.shareCommon" -> Some (fun _ -> function
      | [_;s;a] -> ok (obj 0 [|a;s|]) | _ -> None)
  | "Void.mk" -> Some (fun _ _ -> ok unit)
  | "sorryAx" -> Some (fun _ _ -> fail "executed 'sorry'")
  | "Lean.closureMaxArgsFn" -> Some (fun _ _ -> ok (of_int 16))
  | "Lean.getMaxCtorTag" -> Some (fun _ _ -> ok (of_int 243))
  | "Lean.getMaxCtorNumObjs" -> Some (fun _ _ -> ok (of_int 255))
  | "Lean.getMaxCtorScalarsSize" -> Some (fun _ _ -> ok (of_int 1023))
  | "Lean.getUSizeSize" -> Some (fun _ _ -> ok (of_int 8))
  | _ -> None

(* Use the same implementation when lowering a direct call and when
   a function is called through a closure or by name. *)
let primitive name =
  match Ir_primitive.named name with
  | Some _ as p -> p
  | None when String.starts_with ~prefix:"String." name
           || String.starts_with ~prefix:"ByteArray." name
           || name = "ByteSlice.beq" -> Ir_text.primitive name
  | None ->
      Option.bind (String.index_opt name '.') (fun i ->
        Option.bind (Ir_word.family (String.sub name 0 i)) (fun width ->
          Ir_word.resolve width (String.sub name (i+1) (String.length name - i - 1))))

let resolve ?(plugins=Ir_dynlib.empty) name =
  let named () =
    List.find_map (fun resolve -> resolve name)
      [Ir_ffi.resolve; Ir_text.resolve; resolve_object; Ir_expr.resolve; Ir_mvars.resolve;
       Ir_os.resolve; Ir_system.resolve; Ir_task.resolve; Ir_sync.resolve; Ir_async.resolve; Ir_signal.resolve;
       Ir_blocking.resolve; Ir_udp.resolve; Ir_dynlib.resolve plugins; Ir_region.resolve;
       Ir_kernel.resolve; Ir_env.resolve; Ir_inductive.resolve; Ir_cadical.resolve] in
  match primitive name with
  | Some p -> Some (Ir_primitive.apply p)
  | None ->
      match String.index_opt name '.' with
      | None -> named ()
      | Some i ->
          let family = String.sub name 0 i
          and op = String.sub name (i+1) (String.length name - i - 1) in
          match family with
          | "Float" | "Float32" ->
              Option.map (fun f _ args -> f args) (float_op ~single:(family = "Float32") op)
          | "FloatArray" -> Option.map (fun f _ args -> f args) (float_array_op op)
          | _ -> named ()
