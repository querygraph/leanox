(* The generated signature hides the Lean representation. Each boundary
   type supplies both directions, including conversion under products. *)
type 'a codec = { into : 'a -> value; out : value -> 'a }

(* A fresh extension constructor witnesses the type of one parameter
   for one invocation. Only the matching decoder can recover its value. *)
let abstract_codec (type a) () : a codec =
  let module Tag = struct type payload += Pack of a end in
  { into = (fun x -> Abstract (Tag.Pack x));
    out = (function
      | Abstract (Tag.Pack x) -> x
      | _ -> failwith "wrong abstract type in generated binding") }

let natural = {
  into = (fun z ->
    if Z.sign z < 0 then invalid_arg "expected a natural number";
    N (Natural.bounded z));
  out = nat;
}

let boolean = {
  into = bool;
  out = (function
    | C ("Bool.true",_) -> true
    | C ("Bool.false",_) -> false
    | _ -> failwith "expected Bool");
}

let text = { into=lean_string; out=string_value }
let character = {
  into = (fun c -> char_of_nat (N (Z.of_int (Uchar.to_int c))));
  out = (fun x -> Uchar.of_int (Z.to_int (nat (char_to_nat x))));
}

(* Arguments cross in the opposite direction from results. *)
let arrow domain range = {
  into = (fun f -> F (fun x -> range.into (f (domain.out x))));
  out = (fun f x -> range.out (apply f (domain.into x)));
}

let pair a b = {
  into = (fun (x,y) -> C ("Prod.mk",[: a.into x; b.into y :]));
  out = (function
    | C ("Prod.mk",[:x;y:]) -> a.out x, b.out y
    | _ -> failwith "expected Prod");
}

let option a = {
  into = (function
    | None -> C ("Option.none",[: :])
    | Some x -> C ("Option.some",[: a.into x :]));
  out = (function
    | C ("Option.none",[: :]) -> None
    | C ("Option.some",[: x :]) -> Some (a.out x)
    | _ -> failwith "expected Option");
}

let list a =
  let rec read acc = function
    | C ("List.nil",_) -> List.rev acc
    | C ("List.cons",[:x;tail:]) -> read (a.out x :: acc) tail
    | _ -> failwith "expected List" in
  { into = (fun xs ->
      List.fold_left (fun tail x -> C ("List.cons",[: a.into x; tail :]))
        (C ("List.nil",[: :])) (List.rev xs));
    out = read [] }

let array a = {
  into = (fun xs -> A (vector (Array.map a.into xs)));
  out = (fun v ->
    let xs = match v with A xs -> xs | _ -> list_array (field 0 v) in
    Array.init xs.length (fun i -> a.out xs.data.(i)));
}

(* Keep the checked narrowing even with a proof. Intermediate arithmetic
   still uses the usual unbounded Nat operations. *)
let machine_nat = {
  into = (fun i -> natural.into (Z.of_int i));
  out = (fun v -> Z.to_int (natural.out v));
}
