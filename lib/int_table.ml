(* An open-addressing map from three non-negative integers to one, all
   below 2^31. The slots live outside the OCaml heap, so neither lookups
   nor growth give the collector anything to do, and a domain that fills
   its tables never stops the others. A slot holds key1+1, key2, key3 and
   the value. Zero marks a free slot. *)
type t = { mutable slots : Ints.t; mutable mask : int; mutable used : int }

let create bits = { slots = Ints.make (4 lsl bits) 0; mask = (1 lsl bits) - 1; used = 0 }

let[@inline] index t a b c =
  let h = (a * 0x9E3779B97F4A7C1) lxor (b * 0xC2B2AE3D27D4EB5) lxor (c * 0x165667B19E3779F) in
  (h lxor (h lsr 31)) land t.mask

(* The value stored under the key, or -1. *)
let[@inline] find t a b c =
  let slots = t.slots and mask = t.mask in
  let i = ref (index t a b c) and result = ref (-2) in
  while !result = -2 do
    let p = 4 * !i in
    let k = Ints.get slots p in
    if k = 0 then result := -1
    else if k = a+1 && Ints.get slots (p+1) = b && Ints.get slots (p+2) = c
    then result := Ints.get slots (p+3)
    else i := (!i + 1) land mask
  done;
  !result

let rec add t a b c v =
  if 2 * t.used > t.mask then begin
    let old = t.slots in
    t.slots <- Ints.make (2 * Ints.length old) 0;
    t.mask <- 2 * t.mask + 1;
    t.used <- 0;
    for i = 0 to Ints.length old / 4 - 1 do
      let p = 4 * i in
      if Ints.get old p <> 0 then
        add t (Ints.get old p - 1) (Ints.get old (p+1)) (Ints.get old (p+2)) (Ints.get old (p+3))
    done
  end;
  let slots = t.slots and mask = t.mask in
  let i = ref (index t a b c) and placed = ref false in
  while not !placed do
    let p = 4 * !i in
    let k = Ints.get slots p in
    if k = 0 then begin
      Ints.set slots p (a+1); Ints.set slots (p+1) b; Ints.set slots (p+2) c; Ints.set slots (p+3) v;
      t.used <- t.used + 1; placed := true
    end else if k = a+1 && Ints.get slots (p+1) = b && Ints.get slots (p+2) = c then begin
      Ints.set slots (p+3) v; placed := true
    end else i := (!i + 1) land mask
  done

(* Forget everything and keep the space. *)
let clear t =
  if t.used > 0 then begin Ints.fill t.slots 0; t.used <- 0 end
