(* Lean.Class.checkOutParam, computeOutLevelParams and
   Lean.Meta.Instances.computeSynthOrder. Use declaration binder indices
   throughout, so no local or universe variable can escape into a file. *)
open Env
open Term

module Positions = Set.Make(Int)

let parameters (d:decl) =
  let rec loop acc kinds ty = match ty.node with
    | Pi (dom,b) ->
        let k,ks = next_binder kinds in
        loop ((dom,k)::acc) ks b
    | _ -> Array.of_list (List.rev acc),ty in
  loop [] d.binders d.ty

(* Collect the outer telescope positions mentioned in one expression.
   Under nested binders a shared subterm can denote different variables. *)
let variables ?levels count t =
  let result = ref Positions.empty and seen = Pairs.create () in
  let rec level = function
    | Level.Zero -> ()
    | Param p -> Option.iter (fun set -> set := Names.add p () !set) levels
    | Succ u -> level u
    | Max (u,v) | Imax (u,v) -> level u; level v in
  let rec visit depth t =
    if (t.loose>depth || (levels<>None && t.poly)) && not (Pairs.mem seen #(t.id,depth)) then begin
      Pairs.add seen #(t.id,depth) ();
      match t.node with
      | Bound i when i>=depth -> result := Positions.add (count-1-(i-depth)) !result
      | Const (_,us) -> List.iter level us
      | Sort u -> level u
      | Lam (a,b) | Pi (a,b) -> visit depth a; visit (depth+1) b
      | Let (a,v,b,_) -> visit depth a; visit depth v; visit (depth+1) b
      | App (a,b) -> visit depth a; visit depth b
      | Proj (_,_,x) -> visit depth x
      | _ -> ()
    end in
  visit 0 t; !result

let mode t = match (fst (spine t)).node with
  | Const ("outParam",_) -> `Output
  | Const ("semiOutParam",_) -> `Semi
  | _ -> `Input

let outputs d =
  let params,_ = parameters d in
  let inputs = ref Names.empty and out = ref Positions.empty in
  Array.iteri (fun i (dom,k) ->
    let add () = out := Positions.add i !out in
    if mode dom = `Output then add () else
    let levels = ref !inputs in
    let deps = variables ~levels i dom in
    if Positions.disjoint deps !out then inputs := !levels
    else if k=Instance then add ()
    else failwith (Printf.sprintf "class %s parameter %d depends on an output parameter" d.name (i+1))) params;
  let levels = List.mapi (fun i n -> if Names.mem n !inputs then None else Some i) d.params in
  Positions.elements !out,List.filter_map Fun.id levels

let order env d =
  let params,result = parameters d in
  let n = Array.length params in
  let assigned = ref Positions.empty in
  let rec assign i =
    if i>=0 && i<n && not (Positions.mem i !assigned) then begin
      assigned := Positions.add i !assigned;
      Positions.iter assign (variables i (fst params.(i)))
    end in
  let needs count t =
    let head,args = spine t in
    match head.node with
    | Const (cls,_) ->
        (match Env.find env cls with
         | None -> variables count t
         | Some cls ->
             (* A dictionary depending on an output is itself an
                output. Requiring it here can make a solvable instance
                look cyclic, e.g. [Key β] before [ReadKey α β]. *)
             let out,_ = outputs cls in
             let rec loop i acc ty args = match ty.node,args with
               | Pi (dom,b),arg::rest ->
                   let acc = if mode dom=`Semi || List.mem i out then acc
                     else Positions.union acc (variables count arg) in
                   loop (i+1) acc b rest
               | _,[] -> acc
               | _ -> variables count t in
             loop 0 Positions.empty cls.ty args)
    | _ -> variables count t in
  Positions.iter assign (needs n result);
  let todo = List.filter_map (fun i ->
    let dom,k = params.(i) in
    if k=Instance then Some (i,needs i dom) else None) (List.init n Fun.id) in
  let rec schedule acc = function
    | [] -> List.rev acc
    | pending ->
        match List.find_opt (fun (_,deps) -> Positions.subset deps !assigned) pending with
        | None -> failwith ("cannot find instance synthesis order for " ^ d.name)
        | Some (i,_) ->
            assign i;
            schedule (i::acc) (List.remove_assoc i pending) in
  schedule [] todo
