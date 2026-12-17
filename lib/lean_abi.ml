(* Read only the calling conventions, never the executable import bodies.
   See slean-ir/src/decode.rs and Lean.Compiler.IR.Basic. *)
open Compact

type signature = int * int list

(* Calls to a constant that a @[csimp] theorem replaces go to its
   replacement. Lean 4.37 compiles no code for the replaced constant. *)
type t = { signatures : signature Env.Names.t; replaced : string Env.Names.t }

let signature (t:t) name =
  let name = Option.value (Env.Names.find_opt name t.replaced) ~default:name in
  Option.map (fun s -> name,s) (Env.Names.find_opt name t.signatures)

let read (src:Olean_decode.source) =
  let img = src.names.ctx in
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

(* Global entries of Lean.Compiler.CSimp.ext: fromDeclName, toDeclName,
   thmName. A scoped entry applies only inside its namespace. *)
let replacements (src:Olean_decode.source) =
  let img = src.names.ctx in
  let name = Olean_decode.name src.names in
  Iarray.fold_left (fun acc p ->
    let o = ctor img p 2 in
    if name (field o 0) <> "Lean.Compiler.CSimp.ext" then acc else
    Iarray.fold_left (fun acc p ->
      let wrapper = locate img p in
      if wrapper.tag <> 0 then acc else begin
        check wrapper 0 1;
        let e = ctor img (field wrapper 0) 3 in
        (name (field e 0),name (field e 1)) :: acc
      end) acc (array img (field o 1))) [] (array img src.entries)

let collect ~jobs (graph:Olean.graph) : t =
  let batches = Parallel.init ~jobs ~grain:1 (Iarray.length graph.sources) (fun i ->
    let src = Iarray.get graph.sources i in
    Olean_decode.at src.path (fun () -> read src,replacements src)) in
  let add map items = List.fold_left (fun map (k,v) -> Env.Names.add k v map) map items in
  Iarray.fold_left (fun t (signatures,replaced) ->
    {signatures=add t.signatures signatures;replaced=add t.replaced replaced})
    {signatures=Env.Names.empty;replaced=Env.Names.empty} batches
