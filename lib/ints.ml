(* Flat arrays of 32-bit integers outside the OCaml heap. The collector
   never scans them and an element takes half the space of a word, so
   twice as much of a worker's state stays in the processor cache. *)
type t = (int32, Bigarray.int32_elt, Bigarray.c_layout) Bigarray.Array1.t

let make n fill : t =
  let a = Bigarray.Array1.create Bigarray.Int32 Bigarray.C_layout n in
  Bigarray.Array1.fill a (Int32.of_int fill); a
(* [n] zeros in reserved address space: a page takes memory only once
   written, so the array may be far larger than what is used. *)
external reserve_ : int -> t = "leanox_reserve"
external unreserve : t -> unit = "leanox_unreserve"
let reserve n = let a = reserve_ n in Gc.finalise unreserve a; a
(* Give an array from [make] or [reserve] back at once; only for an
   array no one else holds, since its reads are unchecked. *)
external free_made : t -> unit = "leanox_free" [@@noalloc]
let free a = free_made a; unreserve a
let[@inline] length (a : t) = Bigarray.Array1.dim a
let[@inline] get (a : t) i = Int32.to_int (Bigarray.Array1.unsafe_get a i)
let[@inline] set (a : t) i v = Bigarray.Array1.unsafe_set a i (Int32.of_int v)
let fill (a : t) v = Bigarray.Array1.fill a (Int32.of_int v)

(* A copy at least [extra] longer and at least twice as long. *)
let grow (a : t) extra fill =
  let b = make (2 * length a + extra) fill in
  Bigarray.Array1.blit a (Bigarray.Array1.sub b 0 (length a)); b

let of_array (xs : int array) n : t =
  let a = Bigarray.Array1.create Bigarray.Int32 Bigarray.C_layout n in
  for i = 0 to n - 1 do Bigarray.Array1.unsafe_set a i (Int32.of_int xs.(i)) done; a

(* Copy n elements; the ranges may overlap. A loop, since the runs
   are short and a slice would be allocated. *)
let blit (a : t) i (b : t) j n =
  if i < j then
    for k = n - 1 downto 0 do
      Bigarray.Array1.unsafe_set b (j+k) (Bigarray.Array1.unsafe_get a (i+k))
    done
  else
    for k = 0 to n - 1 do
      Bigarray.Array1.unsafe_set b (j+k) (Bigarray.Array1.unsafe_get a (i+k))
    done

(* The first n elements, sharing the storage. *)
let sub (a : t) n : t = Bigarray.Array1.sub a 0 n
