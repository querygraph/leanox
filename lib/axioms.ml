(* Lean.Util.CollectAxioms. Public views can hide values, so their
   dependency summaries must come from the checked private definitions.
   Propagate each axiom backwards over the reachable graph. This also
   handles cycles between inductives and constructor signatures. *)
open Env

module Set = Set.Make(String)

let collect ~logical declarations roots =
  let reverse = Hashtbl.create 128 and deps = Hashtbl.create 128 in
  let pending = Stack.create () and work = Queue.create () in
  Iarray.iter (fun d -> if logical d then Stack.push d.name pending) roots;
  while not (Stack.is_empty pending) do
    let name = Stack.pop pending in
    if not (Hashtbl.mem deps name) then begin
      Hashtbl.add deps name Set.empty;
      let d = Names.find name declarations in
      let edges = match d.kind with
        | Axiom -> Queue.add (name,name) work; dependencies d
        | Inductive k -> k.ctors @ dependencies d
        | Recursor _ -> dependencies {d with kind=Axiom}
        | Quotient -> []
        | _ -> dependencies d in
      List.iter (fun child ->
        Hashtbl.add reverse child name; Stack.push child pending) edges
    end
  done;
  while not (Queue.is_empty work) do
    let name,axiom = Queue.take work in
    let found = Hashtbl.find deps name in
    if not (Set.mem axiom found) then begin
      Hashtbl.replace deps name (Set.add axiom found);
      List.iter (fun user -> Queue.add (user,axiom) work) (Hashtbl.find_all reverse name)
    end
  done;
  fun name -> Set.elements (Hashtbl.find deps name)
