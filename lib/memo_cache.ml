(* A direct-mapped cache from three non-negative integers to one. It
   has a fixed size and forgets an entry when another lands on its slot,
   so it stays inside the processor cache however long a worker runs.
   Use it only where recomputing a forgotten answer gives the same
   answer. Keys and values must fit in 31 bits. *)
type t = { slots : Ints.t; mask : int }

let create bits = { slots = Ints.make (4 lsl bits) (-1); mask = (1 lsl bits) - 1 }

let[@inline] slot t a b c =
  let h = (a * 0x9E3779B97F4A7C1) lxor (b * 0xC2B2AE3D27D4EB5) lxor (c * 0x165667B19E3779F) in
  4 * ((h lxor (h lsr 29)) land t.mask)

let[@inline] find t a b c =
  let p = slot t a b c and slots = t.slots in
  if Ints.get slots p = a && Ints.get slots (p+1) = b && Ints.get slots (p+2) = c
  then Ints.get slots (p+3) else -1

let[@inline] add t a b c v =
  let p = slot t a b c and slots = t.slots in
  Ints.set slots p a; Ints.set slots (p+1) b; Ints.set slots (p+2) c; Ints.set slots (p+3) v

let clear t = Ints.fill t.slots (-1)

(* The same with the slot computed once, for a lookup followed on a
   miss by an add of the same key. *)
let[@inline] find_at t p a b c =
  let slots = t.slots in
  if Ints.get slots p = a && Ints.get slots (p+1) = b && Ints.get slots (p+2) = c
  then Ints.get slots (p+3) else -1

let[@inline] add_at t p a b c v =
  let slots = t.slots in
  Ints.set slots p a; Ints.set slots (p+1) b; Ints.set slots (p+2) c; Ints.set slots (p+3) v
