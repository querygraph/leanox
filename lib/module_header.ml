(* Lean.Elab.Import.HeaderSyntax.imports and Lean.Environment.ModuleData. *)
type import = { id : string; exported : bool; all : bool; meta : bool }

let initial = {id="Init";exported=true;all=false;meta=false}
let implicit = [initial;{initial with meta=true}]

(* An ordinary file depends on Init twice, for code and for elaboration.
   Keep explicit duplicates and the source order of the imports. *)
let imports ~initial specs =
  let explicit = List.map snd specs in
  if initial then implicit @ explicit else explicit

let flags i =
  String.init 3 (fun n ->
    let set = match n with 0 -> i.all | 1 -> i.exported | _ -> i.meta in
    if set then '\001' else '\000')

(* None denotes an inaccessible dependency. Once an ordinary import
   has been crossed only exported edges can extend the path. *)
let through ~full edge =
  if full then Some edge.all else if edge.exported then Some false else None
