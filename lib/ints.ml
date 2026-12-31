(* Flat arrays of 32-bit integers outside the OCaml heap. The collector
   never scans them and an element takes half the space of a word, so
   twice as much of a worker's state stays in the processor cache. *)
type t = (int32, Bigarray.int32_elt, Bigarray.c_layout) Bigarray.Array1.t

external prefer_huge : t -> unit = "leanox_prefer_huge" [@@noalloc]
(* Tables are emptied with 0 or -1 for every session: by memset, where
   Bigarray's own fill writes word by word. *)
external fill : t -> (int [@untagged]) -> unit = "leanox_fill_boxed" "leanox_fill" [@@noalloc]
let huge = 1 lsl 20   (* 4 MB, two huge pages *)

let filled a n v : t =
  if n >= huge then prefer_huge a;
  fill a v; a
let make n v = filled (Bigarray.Array1.create Bigarray.Int32 Bigarray.C_layout n) n v
(* The runtime collects faster for every byte that [make] allocates, to
   get back what garbage holds. For the tables a worker grows that is
   work for nothing: they are in use until their owner gives them back
   with [free]. One that is dropped instead is still found, but nothing
   hastens it. *)
external uncounted : int -> t = "leanox_uncounted"
let make_owned n v = filled (uncounted n) n v
(* [n] zeros in reserved address space: a page takes memory only once
   written, so the array may be far larger than what is used. *)
external reserve_ : int -> t = "leanox_reserve"
external unreserve : t -> unit = "leanox_unreserve"
let reserve n = let a = reserve_ n in Gc.finalise unreserve a; a
(* Little of this array from [reserve] will be written, here and there. *)
external prefer_small : t -> unit = "leanox_prefer_small" [@@noalloc]
(* Give an array from [make], [make_owned] or [reserve] back at once;
   only for an array no one else holds, since its reads are unchecked. *)
external free_made : t -> unit = "leanox_free" [@@noalloc]
let free a = free_made a; unreserve a
let[@inline] length (a : t) = Bigarray.Array1.dim a
let[@inline] get (a : t) i = Int32.to_int (Bigarray.Array1.unsafe_get a i)
let[@inline] get64 (a : t) i = Int64.of_int32 (Bigarray.Array1.unsafe_get a i)
let[@inline] set (a : t) i v = Bigarray.Array1.unsafe_set a i (Int32.of_int v)

(* For an array that domains write while others read it. Whoever reads
   the number that [publish] wrote also sees all that its domain wrote
   before. *)
external publish : t -> (int [@untagged]) -> (int [@untagged]) -> unit
  = "leanox_publish_boxed" "leanox_publish" [@@noalloc]
external published : t -> (int [@untagged]) -> (int [@untagged])
  = "leanox_published_boxed" "leanox_published" [@@noalloc]

(* Write to each page between two places of an array from [reserve] that
   nobody has used yet: it is all zeros, and stays so. *)
let touch a from until =
  let page = 1024 in
  let at = ref from in
  while !at < until do set a !at 0; at := (!at / page + 1) * page done

(* [set] keeps the low 32 bits, so whoever stores a number must know that
   it fits. An array that grows never gets longer than this. Places in
   one, and the numbers of what is kept in one, then fit by themselves. *)
let longest = 0x7FFFFFFF

(* A copy at least [extra] longer and at least twice as long. *)
let grow ?(make=make) (a : t) extra fill =
  let least = length a + extra in
  if least > longest then failwith "too many values: a table's places no longer fit 32 bits";
  let b = make (Int.min longest (length a + least)) fill in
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
