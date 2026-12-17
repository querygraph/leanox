(* Shared by generated programs and OCaml modules.
   Constructor tags retain their fully qualified Lean names. *)
type payload = ..

type value =
  | E
  | N of Z.t
  | S of string
  | C of string * value iarray
  | A of vector
  | F of (value -> value)
  | Abstract of payload

(* Only the prefix [0,length) belongs to a value. Those slots are
   immutable after publication. See array_push for extension ownership. *)
and vector = { data : value array; length : int; claimed : int Atomic.t }

let vector data =
  let length = Array.length data in
  {data; length; claimed=Atomic.make length}

let array_list v =
  let l = ref (C ("List.nil",[: :])) in
  for i = v.length-1 downto 0 do l := C ("List.cons",[:v.data.(i);!l:]) done;
  !l

let list_array xs =
  let rec collect acc = function
    | C ("List.nil",_) -> vector (Array.of_list (List.rev acc))
    | C ("List.cons",[:x;tl:]) -> collect (x::acc) tl
    | _ -> failwith "invalid list in array" in
  collect [] xs

(* A single request can use spare domains for data parallelism.
   Nested work inherits only its share of the original job limit. *)
let available = Domain.Safe.DLS.new_key (fun () -> 1)
let with_jobs n f =
  let prev = Domain.Safe.DLS.get available in
  if prev=n then f () else begin
    Domain.Safe.DLS.set available n;
    Fun.protect f ~finally:(fun () -> Domain.Safe.DLS.set available prev)
  end

let apply f x = match f with
  | F fn -> fn x
  | _ -> failwith "expected a function"

let nat = function N x -> x | _ -> failwith "expected a natural number"
let bool b = C ((if b then "Bool.true" else "Bool.false"),[: :])
let zero = N Z.zero
let succ a = N (Natural.succ (nat a))
let quot_mk _ _ x = x
let quot_lift _ _ _ f _ x = apply f x

(* Iterate from the zero case upwards, without retaining the call stack. *)
let fold_nat base step n =
  let limit = nat n in
  let rec loop i acc =
    if Z.equal i limit then acc else loop (Z.succ i) (step (N i) acc)
  in loop Z.zero base
(* WellFounded.fixF by its equation fixF_eq. Lean 4.37 defines it with
   Classical.choice, so its logical body cannot run. *)
let wf_fix _ _ _ f x _ =
  let rec go x = apply (apply f x) (F (fun y -> F (fun _ -> go y))) in
  go x

let nat_rec _ base step n = fold_nat base (fun i -> apply (apply step i)) n

(* A pure arithmetic step can run with unboxed nonnegative machine
   integers. On overflow replay the pure prefix in the ordinary loop.
   The terminal continuation runs exactly once, outside the handler. *)
exception Widen
let small_add x y =
  let z = x + y in
  if z < 0 then raise_notrace Widen else z
let small_sub x y = if y >= x then 0 else x-y
(* Nonnegative operands exclude the signed min_int / -1 case.
   Lean defines n / 0 = 0 and n % 0 = n. *)
let[@inline always] small_div x y = if y = 0 then 0 else x / y
let[@inline always] small_mod x y = if y = 0 then x else x mod y
let[@inline always] small_mul x y =
  if x <> 0 && y > max_int / x then raise_notrace Widen else x*y

(* LocalRec.repeatAddCorrect. Only the checked step is collapsed.
   The original zero branch still runs exactly once. *)
let[@inline always] descend_add descend limit initial increment =
  match initial,increment with
  | N seed,N step ->
      let total = Natural.add (Natural.mul step limit) seed in
      descend Z.zero (N total)
  | _ -> descend limit initial

let[@inline always] descend_small step descend limit initial =
  match initial with
  | N z when Natural.immediate z && Natural.immediate limit ->
      let rec loop n acc =
        if n = 0 then acc else
        let pred = n-1 in loop pred (step pred acc) in
      (match loop (Z.to_int limit) (Z.to_int z) with
       | result -> descend Z.zero (N (Z.of_int result))
       | exception Widen -> descend limit initial)
  | _ -> descend limit initial

(* Ordinary input, formatting, hashing and output can share immutable
   UTF-8 strings. Only projection and elimination need the Lean layout. *)
let lean_string s =
  if not (String.is_valid_utf_8 s) then failwith "invalid UTF-8";
  S s

let expand_string s =
  let bytes = ref (C ("List.nil",[: :])) in
  for i = String.length s - 1 downto 0 do
    let n = N (Z.of_int (Char.code s.[i])) in
    let fin = C ("Fin.mk",[: n;E :]) in
    let bits = C ("BitVec.ofFin",[: fin :]) in
    let byte = C ("UInt8.ofBitVec",[: bits :]) in
    bytes := C ("List.cons",[: byte;!bytes :])
  done;
  let data = C ("Array.mk",[: !bytes :]) in
  C ("String.ofByteArray",[: C ("ByteArray.mk",[: data :]);E :])

let as_ctor = function
  | S s -> expand_string s
  | A v -> C ("Array.mk",[:array_list v:])
  | v -> v

let field i v = match as_ctor v with
  | C (_,args) -> Iarray.get args i
  | _ -> failwith "expected a constructor"

let read_string bytes =
  let buf = Buffer.create 32 in
  let rec add = function
    | C ("List.nil",_) -> Buffer.contents buf
    | C ("List.cons",[: x;tail :]) ->
        let n = nat (field 0 (field 0 (field 0 x))) in
        Buffer.add_char buf (Char.chr (Z.to_int n));
        add tail
    | _ -> failwith "invalid string representation"
  in add (field 0 (field 0 bytes))

let string_value = function S s -> s | v -> read_string (field 0 v)
(* Keep the standard UInt64 / BitVec / Fin layout so ordinary Lean
   projections observe exactly the bits returned by the runtime. *)
let uint64 x = Z.to_int64_unsigned (nat (field 0 (field 0 (field 0 x))))
let of_uint64 x =
  let bits = C ("Fin.mk",[: N (Z.of_int64_unsigned x);E :]) in
  C ("UInt64.ofBitVec",[: C ("BitVec.ofFin",[: bits :]) :])
let mix_hash h k = of_uint64 (Hash64.mix (uint64 h) (uint64 k))
let string_hash s = of_uint64 (Hash64.string (string_value s))
(* Keep the UInt32 wrapper and the erased proof fields. Invalid code
   points in Char.ofNat yield U+0000, as in Init.Prelude. *)
let char_of_nat n =
  let z = nat n in
  let n = if Z.fits_int z && Uchar.is_valid (Z.to_int z) then n else zero in
  let bits = C ("BitVec.ofFin",[: C ("Fin.mk",[: n;E :]) :]) in
  C ("Char.mk",[: C ("UInt32.ofBitVec",[: bits :]);E :])
let char_to_nat c = field 0 (field 0 (field 0 (field 0 c)))
let decision b = C ("Decidable.intro",[:bool b;E:])
let string_dec_eq s t = decision (String.equal (string_value s) (string_value t))
let char_dec_eq x y = decision (Z.equal (nat (char_to_nat x)) (nat (char_to_nat y)))

let name_beq a b =
  let rec equal a b = a==b || match a,b with
    | C ("Lean.Name.anonymous",_),C ("Lean.Name.anonymous",_) -> true
    | C ("Lean.Name.str",[:p;s:]),C ("Lean.Name.str",[:q;t:]) ->
        String.equal (string_value s) (string_value t) && equal p q
    | C ("Lean.Name.num",[:p;i:]),C ("Lean.Name.num",[:q;j:]) ->
        Z.equal (nat i) (nat j) && equal p q
    | _ -> false in
  bool (equal a b)

let name_hash n =
  let rec collect acc = function
    | C ("Lean.Name.anonymous",_) -> List.fold_left Hash64.mix 1723L acc
    | C ("Lean.Name.str",[:p;s:]) ->
        collect (Hash64.string (string_value s)::acc) p
    | C ("Lean.Name.num",[:p;i:]) ->
        let i = nat i in
        let h = if Z.fits_int64_unsigned i then Z.to_int64_unsigned i else 17L in
        collect (h::acc) p
    | _ -> failwith "invalid name" in
  of_uint64 (collect [] n)

let internal_append s t = lean_string (string_value s ^ string_value t)
let concat_strings xs = lean_string (String.concat "" (List.map string_value xs))
let columns s pos stop =
  let n = ref 0 in
  for i = pos to stop-1 do
    if String.get_uint8 s i land 0xc0 <> 0x80 then incr n
  done;
  Z.of_int !n
let internal_length s =
  let s = string_value s in N (columns s 0 (String.length s))
let repr_nat n = lean_string (Z.to_string (nat n))

(* Lean.Prelude.panicCore returns the dictionary's default after
   reporting the message. Assemble each diagnostic before writing it. *)
let panic _ dict msg =
  prerr_endline (string_value msg);
  field 0 dict

let panic_at _ dict file decl line column msg =
  prerr_endline (Printf.sprintf "PANIC at %s %s:%s:%s: %s"
    (string_value decl) (string_value file) (Z.to_string (nat line))
    (Z.to_string (nat column)) (string_value msg));
  field 0 dict
