(* Pure #eval for closed data. Reduce with the same checker and budget
   used for declarations. Never display a stuck computation as a value. *)
open Term
open Type_checker

(* Report only constants actually reached by reduction. The names are
   hints, not a claim that every observed dependency blocked the result.
   Never substitute a partial worker or an extern's logical fallback. *)
let stuck c x =
  let result = whnf c x in
  let observed = Ids.fold (fun _ t names ->
    match (fst (spine t)).node with
    | Const (name,_) ->
        (match Env.Names.find_opt name c.env.names with
         | Some {kind=(Opaque _ | Axiom);_} -> Env.Names.add name () names
         | _ -> names)
    | _ -> names) c.reduced Env.Names.empty in
  let hint = match Env.Names.bindings observed with
    | [] -> ""
    | entries ->
        let names = List.map fst (List.take 4 entries) in
        " (reduction encountered opaque constants or axioms including " ^
        String.concat ", " names ^ ")" in
  fail "unsupported or stuck result%s %s" hint (show result)

let run ~fuel env (d:Env.decl) =
  let c = checker ~fuel env d in
  (* The kernel must stay architecture independent. Only the evaluator
     observes the host word size behind Lean's getNumBits extern. *)
  let c = match Env.Names.find_opt "System.Platform.numBits" env.names with
    | Some ({kind=Definition _;ty={node=Const ("Nat",[]);_};_} as bits)
      when List.mem "System.Platform.getNumBits" (Env.dependencies bits) ->
        let bits = {bits with kind=Definition (1,nat c (Z.of_int Sys.word_size))} in
        {c with env={env with names=Env.Names.add bits.name bits env.names}}
    | _ -> c in
  let rec render x =
    tick c;
    let h,args = spine (whnf c x) in
    match h.node,args with
    | Nat n,[] -> Z.to_string n
    | Str s,[] -> Yojson.Basic.to_string (`String s)
    | Const ((("Ordering.lt"|"Ordering.eq"|"Ordering.gt") as name),[]),[] -> name
    | Const ("Bool.true",_),[] -> "true"
    | Const ("Bool.false",_),[] -> "false"
    | Const ("Unit.unit",_),[] -> "()"
    | Const ("Option.none",_),[_] -> "none"
    | Const ("Option.some",_),[_;x] ->
        let value = render x in
        if String.starts_with ~prefix:"some " value || String.starts_with ~prefix:"-" value
        then "some (" ^ value ^ ")" else "some " ^ value
    | Const ("Int.ofNat",_),[n] -> render n
    | Const ("Int.negSucc",_),[n] ->
        (match (whnf c n).node with
         | Nat n -> "-" ^ Z.to_string (Z.succ n)
         | _ -> fail "stuck negative integer")
    | Const ("Fin.mk",_),[_;v;_] -> render v
    | Const ("BitVec.ofFin",_),[width;v] ->
        let w = match (whnf c width).node with
          | Nat n when Z.fits_int n && Z.to_int n <= c.fuel -> Z.to_int n
          | _ -> fail "unsupported bit vector width" in
        let digits = Z.format "%x" (Z.of_string (render v)) in
        let zeros = max 0 ((w+3)/4 - String.length digits) in
        "0x" ^ String.make zeros '0' ^ digits ^ "#" ^ string_of_int w
    | Const (("UInt8.ofBitVec"|"UInt16.ofBitVec"|"UInt32.ofBitVec"|
              "UInt64.ofBitVec"|"USize.ofBitVec"),_),[v] ->
        (match spine (whnf c v) with
         | {node=Const ("BitVec.ofFin",_);_},[_;fin] -> render fin
         | _ -> fail "stuck unsigned integer")
    | Const ("Prod.mk",_),[_;_;x;y] ->
        let rec tuple y = match spine (whnf c y) with
          | {node=Const ("Prod.mk",_);_},[_;_;a;b] ->
              tick c; render a :: tuple b
          | _ -> [render y] in
        let items = render x :: tuple y in
        let flat = String.concat ", " items in
        let sep = if String.length flat + 2 > 120 then ",\n " else ", " in
        "(" ^ String.concat sep items ^ ")"
    | Const (("List.nil"|"List.cons"),_),_ -> list x
    | Const ("Array.mk",_),[_;xs] -> "#" ^ list xs
    | _ -> stuck c x
  and list xs =
    let rec loop acc xs =
      tick c;
      match spine (whnf c xs) with
      | {node=Const ("List.nil",_);_},[_] ->
          "[" ^ String.concat ", " (List.rev acc) ^ "]"
      | {node=Const ("List.cons",_);_},[_;x;tail] ->
          loop (render x::acc) tail
      | _ -> fail "stuck list tail" in
    loop [] xs in
  match d.kind with
  | Definition (_,v) when d.params=[] -> render v
  | _ -> fail "expected a closed expression"
