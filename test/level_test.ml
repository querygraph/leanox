open Leanox

(* Compare the decision procedures with the values of random levels at
   every small assignment of their parameters. *)
let params = [|"u";"v";"w"|]

let rec value env : Level.t -> int = function
  | Zero -> 0
  | Param p -> List.assoc p env
  | Succ u -> value env u + 1
  | Max (u,v) -> max (value env u) (value env v)
  | Imax (u,v) -> let b = value env v in if b = 0 then 0 else max (value env u) b

let rec level st n : Level.t =
  let sub () = level st (n-1) in
  match Random.State.int st (if n = 0 then 4 else 10) with
  | 0 -> Zero
  | 1 | 2 | 3 -> Param params.(Random.State.int st 3)
  | 4 | 5 -> Succ (sub ())
  | 6 | 7 -> let u = sub () in Max (u,sub ())
  | _ -> let u = sub () in Imax (u,sub ())

(* Offsets stay below 5, so a difference shows at a value up to 5. *)
let assignments =
  let upto = List.init 7 Fun.id in
  List.concat_map (fun a -> List.concat_map (fun b -> List.map (fun c ->
    ["u",a;"v",b;"w",c]) upto) upto) upto

let () =
  let st = Random.State.make [|38|] and equal = ref 0 and geq = ref 0 and more = ref 0 in
  for _ = 1 to 60_000 do
    let u = level st (Random.State.int st 5) and v = level st (Random.State.int st 5) in
    let all f = List.for_all (fun env -> f (value env u) (value env v)) assignments in
    let same = all ( = ) and above = all ( >= ) in
    let expect what found right =
      if found <> right then
        failwith (Printf.sprintf "%s: %s, %s" what (Level.show u) (Level.show v)) in
    expect "equal" (Level_canonical.equal u v) same;
    expect "geq" (Level_canonical.geq u v) above;
    (* The older procedures decide less, and never wrongly. *)
    if Level.equal u v then expect "incomplete equal" true same;
    if Level.geq u v then expect "incomplete geq" true above;
    if same then incr equal; if above then incr geq;
    if above && not (Level.geq u v) then incr more
  done;
  assert (!equal > 1000 && !geq > 10_000 && !more > 100);
  Printf.printf "60000 pairs of levels: %d equal, %d at least, %d of these only complete\n" !equal !geq !more
