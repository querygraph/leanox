(* Compare the inputs to the IR evaluator. Decode each side independently
   so pointer layout, allocation order and object sharing do not matter. *)
open Leanox

let check left right =
  let load path =
    let companion = Filename.remove_extension path ^ ".ir" in
    fst (Ir.load (if Sys.file_exists companion then companion else path)) in
  let a = load left and b = load right in
  if a.imports <> b.imports then failwith "different IR imports";
  if a.exports <> b.exports then failwith "different IR exports";
  if a.inits <> b.inits then failwith "different IR initializers";
  let n = Iarray.length a.decls and m = Iarray.length b.decls in
  if n <> m then failwith (Printf.sprintf "IR declaration counts %d and %d" n m);
  Iarray.iteri (fun i x ->
    let y = Iarray.get b.decls i in
    if Ir.id x <> Ir.id y then
      failwith (Printf.sprintf "IR declaration %d: %s versus %s" i (Ir.id x) (Ir.id y));
    if Ir.decode x <> Ir.decode y then
      failwith ("different IR for " ^ Ir.id x)) a.decls;
  n
