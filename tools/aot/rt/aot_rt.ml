(* The runtime for Lean code compiled ahead of time to OxCaml (prototype).

   A Lean value is an OxCaml value:
   - a scalar, a constructor without fields, or a natural number below
     2^62 is an immediate (Zarith's small integers are immediates too, so a
     Nat is a Z.t);
   - a constructor is a block whose tag is Lean's constructor index, its
     object fields first and its scalar area after them as unboxed 64-bit
     words (an OxCaml mixed block, so the collector scans only the
     objects, and Obj.Uniform_or_mixed tells them apart);
   - a String is an OxCaml string, an Array an [arr], a closure a [clo].

   An Array is a version array (as Ir_value.Varray): updating the newest
   version writes its buffer in place and turns the old handle into a
   difference, so linear use is constant time and shared use stays
   correct. Prototype limit: ptrAddrUnsafe gives no stable identity. *)
type o = Obj.t

external box64 : int64_u -> int64 = "%box_int64"
external unbox64 : int64 -> int64_u = "%unbox_int64"

let box0 : o = Obj.repr 0
let[@inline] int (x : o) : int = Obj.obj x
let[@inline] of_int (n : int) : o = Obj.repr n
let[@inline] bool b = if b then 1 else 0
let[@inline] tag_of (x : o) = if Obj.is_int x then int x else Obj.tag x

(* A boxed UInt64, USize or Float: one scalar word, tag 0. *)
type word = W of { mutable w : int64_u }
let[@inline] box_word (w : int64_u) : o = Obj.repr (W { w })
let[@inline] unbox_word (x : o) : int64_u = match (Obj.obj x : word) with W r -> r.w

(* Natural numbers. *)
let[@inline] z (x : o) : Z.t = Obj.obj x
let[@inline] of_z (n : Z.t) : o = Obj.repr n
let[@inline] nat_add a b =
  if Obj.is_int a && Obj.is_int b then
    let s = int a + int b in if s >= 0 then of_int s else of_z (Z.add (z a) (z b))
  else of_z (Z.add (z a) (z b))
let[@inline] nat_sub a b =
  if Obj.is_int a && Obj.is_int b then of_int (max 0 (int a - int b))
  else let d = Z.sub (z a) (z b) in of_z (if Z.sign d < 0 then Z.zero else d)
let nat_mul a b = of_z (Z.mul (z a) (z b))
let nat_div a b = if z b = Z.zero then box0 else of_z (Z.div (z a) (z b))
let nat_mod a b = if z b = Z.zero then a else of_z (Z.rem (z a) (z b))
let[@inline] nat_cmp a b =
  if Obj.is_int a && Obj.is_int b then compare (int a) (int b) else Z.compare (z a) (z b)
let small_nat (x : o) = if Obj.is_int x then int x else max_int

(* 64-bit words. *)
let[@inline] u64 (w : int64_u) = box64 w
let[@inline] w64 (i : int64) = unbox64 i
let word_of_nat (x : o) : int64_u =
  if Obj.is_int x then w64 (Int64.of_int (int x)) else w64 (Z.to_int64_unsigned (Z.extract (z x) 0 64))
let nat_of_word (w : int64_u) : o =
  let i = u64 w in
  if Int64.compare i 0L >= 0 && Int64.compare i (Int64.of_int max_int) <= 0 then of_int (Int64.to_int i)
  else of_z (Z.of_int64_unsigned i)

(* Closures: a function of its arguments, the arity and the arguments
   given so far. *)
type clo = { arity : int; fn : o array -> o; args : o array }
let closure arity fn args : o = Obj.repr { arity; fn; args }
let rec apply (f : o) (ys : o array) : o =
  let c : clo = Obj.obj f in
  let all = Array.append c.args ys in
  let n = Array.length all in
  if n < c.arity then Obj.repr { c with args = all }
  else if n = c.arity then c.fn all
  else apply (c.fn (Array.sub all 0 c.arity)) (Array.sub all c.arity (n - c.arity))

(* Arrays: versions of one buffer. A version is the buffer's owner
   (Root, with the differences made since it was copied) or the newer
   version with one element changed back (Diff). *)
type state = Root of o array * int | Diff of int * o * cell
and cell = { mutable state : state; lock : bool Atomic.t }
type arr = { cell : cell; size : int }
let[@inline] arr (x : o) : arr = Obj.obj x
let family state = { state; lock = Atomic.make false }
let of_array data size : o = Obj.repr { cell = family (Root (data,0)); size }
let new_arr cap : o = of_array (Array.make (max cap 4) box0) 0

let root cell =
  let rec path acc c = match c.state with
    | Root (buf,k) -> buf,k,acc
    | Diff (_,_,next) -> path (c::acc) next in
  let buf,k,older = path [] cell in
  List.iter (fun c -> match c.state with
    | Diff (i,v,next) ->
        let shadowed = buf.(i) in
        buf.(i) <- v; next.state <- Diff (i,shadowed,c); c.state <- Root (buf,k)
    | Root _ -> assert false) older;
  buf,k

(* A family is locked by one compare-and-set; contention is rare, since
   an array is mostly used on the domain that made it. *)
let[@inline] locked cell f =
  while not (Atomic.compare_and_set cell.lock false true) do Domain.cpu_relax () done;
  match f () with
  | v -> Atomic.set cell.lock false; v
  | exception e -> Atomic.set cell.lock false; raise e

let[@inline] lock cell =
  while not (Atomic.compare_and_set cell.lock false true) do Domain.cpu_relax () done
let[@inline] unlock cell = Atomic.set cell.lock false

let read (a : arr) i =
  let c = a.cell in
  lock c;
  let v = match c.state with
    | Root (buf,_) -> buf.(i)
    | Diff _ -> (match root c with buf,_ -> buf.(i)) in
  unlock c; v

let store cell i v = locked cell (fun () ->
  let buf,k = root cell in
  let n = Array.length buf in
  if i < n && k < max 4 n then begin
    let shadowed = buf.(i) in
    let next = { state = Root (buf,k+1); lock = cell.lock } in
    buf.(i) <- v; cell.state <- Diff (i,shadowed,next); next
  end else begin
    let fresh = Array.make (if i < n then n else max 4 (2 * (i+1))) box0 in
    Array.blit buf 0 fresh 0 n; fresh.(i) <- v; family (Root (fresh,0))
  end)

exception Unreachable
let panic default msg = prerr_endline (Obj.obj msg : string); default

(* Names: anonymous is 0, str and num carry their hash after the prefix
   and the component. *)
type name_view = { prefix : o; part : o; mutable hash : int64_u }
let[@inline] name_hash (x : o) = (Obj.obj x : name_view).hash
let rec name_eq (a : o) (b : o) =
  a == b ||
  (not (Obj.is_int a) && not (Obj.is_int b) && Obj.tag a = Obj.tag b
   && Int64.equal (u64 (name_hash a)) (u64 (name_hash b))
   && (let n : name_view = Obj.obj a and m : name_view = Obj.obj b in
       (if Obj.tag a = 1 then String.equal (Obj.obj n.part) (Obj.obj m.part)
        else nat_cmp n.part m.part = 0)
       && name_eq n.prefix m.prefix))

let rec list_to_array (l : o) acc =
  if Obj.is_int l then List.rev acc else list_to_array (Obj.field l 1) (Obj.field l 0 :: acc)

let addresses = ref 0

(* The runtime functions the compiled code calls, by Lean name. *)
let e_Nat__add a b = nat_add a b
let e_Nat__sub a b = nat_sub a b
let e_Nat__mul a b = nat_mul a b
let e_Nat__div a b = nat_div a b
let e_Nat__mod a b = nat_mod a b
let e_Nat__pow a b = of_z (Z.pow (z a) (small_nat b))
let e_Nat__ble a b = bool (nat_cmp a b <= 0)
let e_Nat__decLe a b = bool (nat_cmp a b <= 0)
let e_Nat__decLt a b = bool (nat_cmp a b < 0)
let e_Nat__decEq a b = bool (nat_cmp a b = 0)

let e_Array__mkEmpty _ cap = new_arr (small_nat cap)
let e_Array__mk _ l =
  let data = Array.of_list (list_to_array l []) in
  of_array (if Array.length data = 0 then Array.make 4 box0 else data) (Array.length data)
let e_Array__replicate _ n v =
  let n = small_nat n in of_array (Array.make (max n 4) v) n
let e_Array__size _ a = of_int (arr a).size
let e_Array__usize _ a = w64 (Int64.of_int (arr a).size)
let[@inline] get a i = let a = arr a in if i >= 0 && i < a.size then Some (read a i) else None
let e_Array__getInternal _ a i _ = match get a (small_nat i) with Some v -> v | None -> raise Unreachable
let e_Array__getInternalBorrowed _ a i _ = e_Array__getInternal () a i ()
let e_Array__get_21_InternalBorrowed _ d a i =
  match get a (small_nat i) with Some v -> v | None -> panic d (Obj.repr "index out of bounds")
let e_Array__ugetBorrowed _ a (i : int64_u) _ = read (arr a) (Int64.to_int (u64 i))
let e_Array__push _ a v =
  let r = arr a in Obj.repr { cell = store r.cell r.size v; size = r.size + 1 }
let e_Array__set _ a i v _ =
  let r = arr a and i = small_nat i in
  if i < r.size then Obj.repr { r with cell = store r.cell i v } else a
let e_Array__uset _ a (i : int64_u) v _ =
  let r = arr a in Obj.repr { r with cell = store r.cell (Int64.to_int (u64 i)) v }
let e_Array__propagateMark _ _ _ b = b

let e_getObjTagNat _ x = of_int (tag_of x)
let e_Lean__Name__beq a b = bool (name_eq a b)
let e_mixHash (a : int64_u) (b : int64_u) = w64 (Leanox.Hash64.mix (u64 a) (u64 b))
let e_panicCore _ d msg = panic d msg
let e_ptrAddrUnsafe _ _ = incr addresses; w64 (Int64.of_int !addresses)
let e_System__Platform__getNumBits _ = of_int 64

let[@inline] str (x : o) : string = Obj.obj x
let e_String__hash s = w64 (Leanox.Hash64.string (str s))
let e_String__append a b = Obj.repr (str a ^ str b)
let e_String__Internal__append a b = Obj.repr (str a ^ str b)
let e_String__decEq a b = bool (String.equal (str a) (str b))
let e_String__compare a b = let c = String.compare (str a) (str b) in if c < 0 then 0 else if c = 0 then 1 else 2
let e_String__length s = of_int (Leanox.Ir_runtime.chars (str s))
let e_String__utf8ByteSize s = of_int (String.length (str s))
let e_String__decodeChar s i _ =
  match Leanox.Ir_runtime.char_at (str s) (small_nat i) with Some (c,_) -> c | None -> 65
let e_String__getUTF8Byte s i _ = Char.code (str s).[small_nat i]
let next s i = match Leanox.Ir_runtime.char_at (str s) (small_nat i) with Some (_,n) -> n | None -> 1
let e_String__Pos__next s i _ = nat_add i (of_int (next s i))
let e_String__Pos__Raw__next s i = nat_add i (of_int (next s i))
let e_String__Pos__Raw__isValid s i =
  let s = str s and i = small_nat i in
  bool (i = String.length s || (i < String.length s && Char.code s.[i] land 0xc0 <> 0x80))
let e_String__push s c =
  let b = Buffer.create (String.length (str s) + 4) in
  Buffer.add_string b (str s); Leanox.Ir_runtime.push_char b c; Obj.repr (Buffer.contents b)
let e_String__ofList l =
  let b = Buffer.create 16 in
  List.iter (fun c -> Leanox.Ir_runtime.push_char b (int c)) (list_to_array l []);
  Obj.repr (Buffer.contents b)
let e_String__Slice__Pattern__Internal__memcmpStr a b i j n _ _ =
  let a = str a and b = str b and i = small_nat i and j = small_nat j and n = small_nat n in
  bool (i + n <= String.length a && j + n <= String.length b
        && String.equal (String.sub a i n) (String.sub b j n))

let e_UInt8__decEq (a : int) b = bool (a = b)
let e_UInt8__decLe (a : int) b = bool (a <= b)
let e_UInt32__decEq (a : int) b = bool (a = b)
let e_UInt32__decLe (a : int) b = bool (a <= b)
let e_UInt64__decEq a b = bool (Int64.equal (u64 a) (u64 b))
let e_UInt64__decLt a b = bool (Int64.unsigned_compare (u64 a) (u64 b) < 0)
let e_UInt64__ofNatLT n _ = word_of_nat n
let e_UInt64__shiftRight a b = w64 (Int64.shift_right_logical (u64 a) (Int64.to_int (u64 b) land 63))
let e_UInt64__toNat w = nat_of_word w
let e_UInt64__toUSize (w : int64_u) = w
let e_UInt64__xor a b = w64 (Int64.logxor (u64 a) (u64 b))
let e_USize__add a b = w64 (Int64.add (u64 a) (u64 b))
let e_USize__sub a b = w64 (Int64.sub (u64 a) (u64 b))
let e_USize__land a b = w64 (Int64.logand (u64 a) (u64 b))
let e_USize__decEq a b = bool (Int64.equal (u64 a) (u64 b))
let e_USize__decLt a b = bool (Int64.unsigned_compare (u64 a) (u64 b) < 0)
let e_USize__ofNat n = word_of_nat n
let e_USize__ofNatLT n _ = word_of_nat n
let e_USize__repr w = Obj.repr (Printf.sprintf "%Lu" (u64 w))
