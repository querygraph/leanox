(* An open-addressing map from three non-negative integers to one.
   Nothing here allocates after creation except growth, so a kernel
   worker can make millions of lookups without waking the collector.
   A slot holds key1+1, key2, key3 and the value. Zero marks a free slot. *)
type t = { mutable slots : int array; mutable mask : int; mutable used : int; bits : int }

let create bits = { slots = Array.make (4 lsl bits) 0; mask = (1 lsl bits) - 1; used = 0; bits }

let[@inline] index t a b c =
  let h = (a * 0x9E3779B97F4A7C1) lxor (b * 0xC2B2AE3D27D4EB5) lxor (c * 0x165667B19E3779F) in
  (h lxor (h lsr 31)) land t.mask

(* The value stored under the key, or -1. *)
let find t a b c =
  let slots = t.slots and mask = t.mask in
  let i = ref (index t a b c) and result = ref (-2) in
  while !result = -2 do
    let p = 4 * !i in
    let k = Array.unsafe_get slots p in
    if k = 0 then result := -1
    else if k = a+1 && Array.unsafe_get slots (p+1) = b && Array.unsafe_get slots (p+2) = c
    then result := Array.unsafe_get slots (p+3)
    else i := (!i + 1) land mask
  done;
  !result

let rec add t a b c v =
  if 2 * t.used > t.mask then begin
    let old = t.slots in
    t.slots <- Array.make (2 * Array.length old) 0;
    t.mask <- 2 * t.mask + 1;
    t.used <- 0;
    let n = Array.length old / 4 in
    for i = 0 to n - 1 do
      let p = 4 * i in
      if old.(p) <> 0 then add t (old.(p) - 1) old.(p+1) old.(p+2) old.(p+3)
    done
  end;
  let slots = t.slots and mask = t.mask in
  let i = ref (index t a b c) and placed = ref false in
  while not !placed do
    let p = 4 * !i in
    let k = Array.unsafe_get slots p in
    if k = 0 then begin
      slots.(p) <- a+1; slots.(p+1) <- b; slots.(p+2) <- c; slots.(p+3) <- v;
      t.used <- t.used + 1; placed := true
    end else if k = a+1 && slots.(p+1) = b && slots.(p+2) = c then begin
      slots.(p+3) <- v; placed := true
    end else i := (!i + 1) land mask
  done

(* Forget everything, and give back the space a large table took. *)
let clear t =
  if t.used > 0 then begin
    if t.mask + 1 > 1 lsl t.bits then begin
      t.slots <- Array.make (4 lsl t.bits) 0; t.mask <- (1 lsl t.bits) - 1
    end else Array.fill t.slots 0 (Array.length t.slots) 0;
    t.used <- 0
  end
