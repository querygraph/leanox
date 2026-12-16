(* The kernel has checked the environment. Require the named statements
   to reach the exported definitions, even through predicates such as
   Writes. A proof body mentioning a function is insufficient. *)
open Env

type t = { proofs : string list; bounds : string list; allowed : string list }

type bound = { entry : string; argument : int }
type evidence = { assumptions : string list; bounds : bound list }

let audit ~allowed env proofs entries =
  let lookup = Lower.lookup_decl env in
  let statements = List.concat_map (fun name ->
    let d = lookup name in
    match d.kind with
    | Theorem _ -> dependencies {d with kind=Axiom}
    | _ -> failwith ("expected a theorem: " ^ name)) proofs in
  let closure deps roots =
    let seen = Hashtbl.create 64 in
    let rec visit name =
      if not (Hashtbl.mem seen name) then begin
        Hashtbl.add seen name ();
        List.iter visit (deps (lookup name))
      end in
    List.iter visit roots;
    seen in
  let expand d = match d.kind with
    | Definition _ -> dependencies d
    | _ -> [] in
  let mentioned = closure expand statements in
  List.iter (fun name ->
    if not (Hashtbl.mem mentioned name) then
      failwith ("no required theorem mentions " ^ name)) entries;
  let assumptions = ref [] in
  let assumption d =
    if not (List.mem d.name allowed) then
      failwith ("verified module depends on axiom " ^ d.name);
    assumptions := d.name :: !assumptions;
    Printf.eprintf "verified module assumes %s\n" d.name;
    dependencies d in
  let follow d = match d.kind with
    | Axiom -> assumption d
    | Quotient when d.name = "Quot.sound" -> assumption d
    | _ -> dependencies d in
  ignore (closure follow (entries @ proofs));
  List.sort String.compare !assumptions

(* A nonnegative machine input is an upper bound for the result. Match
   every argument exactly once in binder order. No hidden hypotheses,
   fixed arguments or calls on a transformed input can discharge this. *)
let bounded_entry env entries proof =
  let open Term in
  let reject () = failwith ("expected a universal Nat.le bound on an entry: " ^ proof) in
  let rec statement arity t = match t.node with
    | Pi ({node=Const ("Nat",[]);_},body) -> statement (arity+1) body
    | _ ->
        match spine t with
        | {node=Const ("Nat.le",[]);_},[lhs;{node=Bound i;_}] when i < arity ->
            let head,args = spine lhs in
            let rec ordered n = function
              | [] -> n=0
              | {node=Bound j;_}::rest when j=n-1 -> ordered j rest
              | _ -> false in
            (match head.node with
             | Const (name,[]) when List.mem name entries && ordered arity args ->
                 {entry=name;argument=arity-1-i}
             | _ -> reject ())
        | _ -> reject () in
  statement 0 (Lower.lookup_decl env proof).ty

let check {proofs;bounds;allowed} env entries =
  if proofs=[] && bounds=[] then failwith "verified modules require a theorem";
  let assumptions = audit ~allowed env (proofs @ bounds) entries in
  let seen = Hashtbl.create 4 in
  let check_bound proof =
    let b = bounded_entry env entries proof in
    if Hashtbl.mem seen b.entry then failwith ("duplicate bound for " ^ b.entry);
    Hashtbl.add seen b.entry ();
    b in
  {assumptions;bounds=List.map check_bound bounds}
