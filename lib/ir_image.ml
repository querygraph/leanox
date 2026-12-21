(* Frozen images (FROZEN-IMAGES.md), on unless LEANOX_IMAGES=0: a
   compacted region whose dependencies are images is translated once
   into OxCaml values outside the collected heap (image_stubs.c), and
   its root is read from the image instead of in place. A region that
   cannot be translated, or one with a dependency that was not, is read
   in place as before; an image never points into such a region. *)
open Ir_value

external translate_stub :
  Compact.data * int * int * int * int * int array * bool * Obj.t * Obj.t -> int
  = "leanox_image_translate"
external value_stub : int -> int -> value = "leanox_image_value"

let enabled = Ir_environment.get "LEANOX_IMAGES" <> Some "0"


(* The image index of a translated region, or None. *)
let translate (r : region) (deps : int list) =
  let p = r.part in
  let k = translate_stub (p.data, p.first, p.limit, p.base, r.identity_base,
                          Array.of_list deps, p.gmp, image_array_proto, image_nat_proto) in
  if k < 0 then None else Some k

let root k (r : region) = value_stub k r.part.root
