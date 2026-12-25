(* Native reductions may coexist with delta reduction only when the
   declarations behind both paths agree. A type check alone would let
   a definition such as Nat.add := fun a _ => a prove 0 = 1. Compare
   against the pinned Init terms without invoking conversion itself. *)
open Env
open Term

(* One registry determines which definitions require a trusted
   comparison, which may compute, and which get a direct runtime call. *)
type operation =
  | Number of (Z.t -> Z.t -> Z.t)
  | Predicate of (Z.t -> Z.t -> bool)

let operations = [
  "Nat.add",("add",Number Kernel_nat.add);
  "Nat.sub",("sub",Number Kernel_nat.sub);
  "Nat.mul",("mul",Number Kernel_nat.mul);
  "Nat.div",("div",Number Natural.div);
  "Nat.mod",("rem",Number Natural.rem);
  "Nat.pow",("power",Number Kernel_nat.power);
  "Nat.gcd",("gcd",Number Natural.gcd);
  "Nat.beq",("beq",Predicate Natural.beq);
  "Nat.ble",("ble",Predicate Natural.ble);
  "Nat.land",("land_nat",Number Natural.land_nat);
  "Nat.lor",("lor_nat",Number Natural.lor_nat);
  "Nat.xor",("xor_nat",Number Natural.xor_nat);
  "Nat.shiftLeft",("shift_left",Number Kernel_nat.shift_left);
  "Nat.shiftRight",("shift_right",Number Natural.shift_right)
]

let binary =
  let table = Hashtbl.create 16 in
  List.iter (fun (name,op) -> Hashtbl.add table name op) operations;
  fun name -> Hashtbl.find_opt table name

let roots = List.map fst operations @ [
  "Nat"; "Nat.zero"; "Nat.succ"; "Nat.rec";
  "Bool"; "Bool.true"; "Bool.false"; "Bool.and"; "Bool.or"; "Bool.not"; "Bool.beq";
  "Nat.decidableForallFin"; "instDecidableEqFin";
  "cond"; "Ordering.then"; "instOrdNat"; "Ord.compare";
  "ite"; "dite"; "Decidable.decide"; "Decidable.isTrue"; "Decidable.isFalse"; "instDecidableEqBool"; "instDecidableEqNat";
  "Nat.decEq"; "Nat.decLe"; "Nat.decLt"; "instDecidableAnd"; "instDecidableOr"; "instDecidableNot";
  "panicWithPosWithDecl"; "panic"; "panicCore";
  "Char"; "Char.ofNat"; "String"; "String.ofList"; "String.ofByteArray";
  "Lean.Name"; "Lean.Name.anonymous"; "Lean.Name.str"; "Lean.Name.num";
  "List"; "List.nil"; "List.cons"; "List.get!Internal"; "List.get"; "List.concat"; "List.get?Internal";
  "List.length"; "List.set"; "List.getD";
  "Array"; "Array.mk"; "Prod"; "Prod.mk"
]

(* From 4.38 the kernel also computes with byte arrays. *)
let roots_of = function
  | Edition.Lean_4_37 -> roots
  | Lean_4_38 -> roots @ ["ByteArray"; "ByteArray.size"; "ByteArray.getAsNat!"; "UInt8.ofNat"]

(* The Init of each release, the one of the edition's own rules first. An
   export says only its format, which an older Lean's may share. That of
   4.35 is the same as that of 4.36. *)
let sources edition =
  let older = [Primitive_source.load; Primitive_source_4_36.load; Primitive_source_4_34.load] in
  match edition with
  | Edition.Lean_4_37 -> older
  | Lean_4_38 -> Primitive_source_4_38.load :: older

(* Follow reference edges, never the untrusted definition's choice of
   dependencies. A constructor's type can mention its own family. Rules
   and nested recursors are reconstructed independently by Recursor. *)
let required_from ?load roots env =
  let load = Option.value ~default:(List.hd (sources env.edition)) load in
  let selected = List.filter (fun name -> Env.find env name <> None) roots in
  if selected = [] then Names.empty else
  let reference = load () in
  let seen = Ids.create 256 and required = ref Names.empty in
  let rec visit t =
    if not (Ids.mem seen t.id) then begin
      Ids.add seen t.id ();
      match t.node with
      | Const (s,_) -> require s
      | App (x,y) | Pi (x,y) | Lam (x,y) -> visit x; visit y
      | Proj (s,_,x) -> require s; visit x
      | Let (ty,x,b,_) -> visit ty; visit x; visit b
      | Nat _ -> require "Nat"
      | Str _ -> require "String"
      | Bytes _ -> require "ByteArray"
      | Local _ | Bound _ | Sort _ -> ()
    end
  and require name =
    if not (Names.mem name !required) then begin
      let d = match Names.find_opt name reference.names with
        | Some d -> d
        | None -> failwith ("missing pinned primitive dependency " ^ name) in
      required := Names.add name d !required;
      visit d.ty;
      match d.kind with
      | Definition (_,v) | Opaque v -> visit v
      | Inductive k -> List.iter require k.all; List.iter require k.ctors
      | Constructor k -> require k.parent
      | Recursor k -> List.iter require k.all
      | Axiom | Theorem _ | Quotient -> ()
    end
  in
  List.iter require selected;
  !required


let check_kind required d kind =
  match Names.find_opt d.name required with
  | None -> ()
  | Some refd ->
      let reject what =
        failwith ("primitive dependency " ^ d.name ^ " differs from the pinned Init (" ^ what ^ ")") in
      if List.length refd.params <> List.length d.params then reject "universe arity";
      (* Universe names are local to declarations, just like binder names.
         Do not rely on equal numeric ids across the two term stores. *)
      let matches =
        if refd.params = d.params then same else
        let a = arena ~shared:false in
        let us = List.map (fun p -> Level.Param p) refd.params in
        fun x y -> same x (specialize a d.params us y) in
      if not (matches refd.ty d.ty) then reject "type";
      match refd.kind,kind with
      | Definition (_,x),Definition (_,y) | Opaque x,Opaque y ->
          if not (matches x y) then reject "body"
      | Inductive x,Inductive y when x.ctors = y.ctors && x.all = y.all &&
          x.params = y.params && x.indices = y.indices -> ()
      | Constructor x,Constructor y when x.parent = y.parent && x.index = y.index &&
          x.params = y.params && x.fields = y.fields -> ()
      | Recursor x,Recursor y when x.all = y.all -> ()
      | Theorem _,Theorem _ | Axiom,Axiom | Quotient,Quotient -> ()
      (* Lean's elaborator first adds a definition or theorem as an axiom
         of the same type (addAsAxioms) and then drops that environment.
         The pinned declaration, whose type was compared above, is a
         model of the axiom, so the kernel's arithmetic on the name stays
         consistent. *)
      | _,Axiom -> ()
      | _ -> reject "declaration kind or inductive shape"

let check required d = check_kind required d d.kind

(* The pinned declarations for an environment: those of the first release
   that it matches throughout, so that everything required comes from one
   Init. One that matches none is compared with its own edition's. *)
let required env =
  let agrees pins = Names.for_all (fun name _ -> match Env.find env name with
    | None -> true
    | Some d -> match check pins d with () -> true | exception Failure _ -> false) pins in
  let from load = match required_from ~load (roots_of env.edition) env with
    | pins when agrees pins -> Some pins
    | _ | exception Failure _ -> None in
  match List.find_map from (sources env.edition) with
  | Some pins -> pins
  | None -> required_from (roots_of env.edition) env
