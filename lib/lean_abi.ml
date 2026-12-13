(* Read only the calling conventions, never the executable import bodies.
   See slean-ir/src/decode.rs and Lean.Compiler.IR.Basic. *)
open Compact

type signature = int * int list
type t = signature Env.Names.t

let read (src:Olean_decode.source) =
  let img = src.names.image in
  let name = Olean_decode.name src.names in
  let boxed = function 13 | 15 | 17 | 25 -> true | _ -> false in
  let entries = ref [] in
  let decl p =
    let d = locate img p in
    (match d.tag with
     | 0 -> check d 0 5
     | 1 -> check d 1 4
     | _ -> fail "invalid IR declaration");
    if boxed (field d 2) then begin
      let params = array img (field d 1) in
      let borrow = ref [] and supported = ref true in
      Iarray.iteri (fun i p ->
        let param = ctor img p 2 in
        if not (boxed (field param 1)) then supported := false;
        if bool param 0 then borrow := i :: !borrow) params;
      if !supported then
        entries := (name (field d 0),(Iarray.length params,List.rev !borrow)) :: !entries
    end in
  Iarray.iter (fun p ->
    let o = ctor img p 2 in
    if name (field o 0)="Lean.IR.declMapExt" then
      Iarray.iter decl (array img (field o 1))) (array img src.entries);
  !entries

let collect ~jobs (graph:Olean.graph) : t =
  let batches = Parallel.init ~jobs ~grain:1 (Iarray.length graph.sources) (fun i ->
    let src = Iarray.get graph.sources i in
    Olean_decode.at src.path (fun () -> read src)) in
  Iarray.fold_left (fun map items -> List.fold_left (fun map (name,abi) ->
    Env.Names.add name abi map) map items) Env.Names.empty batches
