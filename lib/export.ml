include Reader

(* The bundled input is decoded by the same reader at build time. *)
let prelude () = Prelude.load ()
