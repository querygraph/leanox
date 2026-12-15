(* A direct-mapped cache. Four 31-bit words per entry, with -1 reserved
   for a miss. Collisions only evict results we can recompute. The two
   layouts have distinct types so that a value cannot be read as a key. *)
module Storage () = struct
  type t = { slots : Ints.t; mask : int }
  type slot = int

  let create bits = { slots = Ints.make (4 lsl bits) (-1); mask = (1 lsl bits) - 1 }
  let clear t = Ints.fill t.slots (-1)

  let[@inline] index t a b c =
    let h = (a * 0x9E3779B97F4A7C1) lxor (b * 0xC2B2AE3D27D4EB5) lxor (c * 0x165667B19E3779F) in
    4 * ((h lxor (h lsr 29)) land t.mask)

  let[@inline] write t p a b c d =
    let slots = t.slots in
    Ints.set slots p a; Ints.set slots (p+1) b;
    Ints.set slots (p+2) c; Ints.set slots (p+3) d

  let[@inline] matches t p a b =
    Ints.get t.slots p = a && Ints.get t.slots (p+1) = b
end

(* Three keys and one result. A caller doing a lookup followed by an
   insertion can compute the slot just once. *)
include Storage ()
let slot = index
let add_at = write

let[@inline] find_at t p a b c =
  if matches t p a b && Ints.get t.slots (p+2) = c
  then Ints.get t.slots (p+3) else -1

let[@inline] find t a b c = find_at t (slot t a b c) a b c
let[@inline] add t a b c v = add_at t (slot t a b c) a b c v

(* Two keys and an unboxed pair of results. Both are evicted together. *)
module Pair = struct
  include Storage ()
  let[@inline] slot t a b = index t a b 0

  let[@inline] find_at t p a b =
    if matches t p a b then #(Ints.get t.slots (p+2), Ints.get t.slots (p+3))
    else #(-1,-1)

  let[@inline] add_at t p a b #(x,y) = write t p a b x y
end
