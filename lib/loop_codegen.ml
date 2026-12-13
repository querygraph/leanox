(* Specialize only the checked Init implementations. A local ForIn or
   Monad dictionary can change the order of effects or skip the body. *)
open Lower
open Printf

let bridge = "instForInOfForIn'"
let list = "List.instForIn'InferInstanceMembershipOfMonad"
let array = "Array.instForIn'InferInstanceMembershipOfMonad"
let range = "Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad"

let validated env globals =
  let names = ["ForIn.forIn";"ForIn'.forIn'";bridge;list;array;range;
               "Id.instMonad";"instMonadOption"] in
  let available = List.filter (Hashtbl.mem globals) names in
  if not (List.mem "ForIn.forIn" available || List.mem "ForIn'.forIn'" available)
  then [] else
    let load = if List.mem range available then Ranges_prelude.load else Loops_prelude.load in
    try
      let required = Primitive.required_from ~load available env in
      Env.Names.iter (fun id _ -> Primitive.check required (lookup_decl env id)) required;
      available
    with Failure _ -> []

let recognize checked name args =
  let decode proof dict source init step =
    match dict with
    | Call (Global id,params) when List.mem id checked ->
        (match id,List.rev params with
         | _,Global m::types when List.mem m checked &&
              (m="Id.instMonad" || m="instMonadOption") &&
              ((id=range && List.length types=1) ||
               ((id=list || id=array) && List.length types=2)) ->
             Some (id,m="instMonadOption",proof,source,init,step)
         | _ -> None)
    | _ -> None in
  if not (List.mem name checked) then None else
  match name,args with
  | "ForIn.forIn",[_;_;_;Call (Global via,[_;_;_;_;dict]);_;source;init;step]
      when via=bridge && List.mem via checked -> decode false dict source init step
  | "ForIn'.forIn'",[_;_;_;_;dict;_;source;init;step] -> decode true dict source init step
  | _ -> None

(* Keep the callback inside the tail loop. The initial state and
   collection must each be evaluated exactly once, even on early exit. *)
let emit ~expr ~inline (id,optional,proof,source,init,fn) =
  let args = if proof then ["item";"E";"state"] else ["item";"state"] in
  let callback,step = match fn with
    | Lambda _ when List.length (fst (peel [] fn)) >= List.length args -> "",inline fn args
    | _ ->
        let apply f x = sprintf "(apply %s %s)" f x in
        sprintf "let callback = %s in " (expr fn),List.fold_left apply "callback" args in
  let result x = if optional then sprintf "C (\"Option.some\",[: %s :])" x else x in
  let pattern tag =
    let inner = sprintf "C (\"ForInStep.%s\",[: acc :])" tag in
    if optional then sprintf "C (\"Option.some\",[: %s :])" inner else inner in
  let body next =
    sprintf "(match %s with | %s -> %s | %s -> %s %s | _ -> failwith \"invalid iteration step\")"
      step (pattern "done") (result "acc") (pattern "yield") next
      (if optional then "| (C (\"Option.none\",_) as err) -> err" else "") in
  let loop =
    if id=list then
      sprintf {|let rec loop xs state = match xs with
        | C ("List.nil",_) -> %s
        | C ("List.cons",[:item;tail:]) -> %s
        | _ -> failwith "invalid list"
      in loop source initial|} (result "state") (body "loop tail acc")
    else if id=array then
      sprintf {|let v = match source with
        | A v -> v | C ("Array.mk",[:xs:]) -> list_array xs
        | _ -> failwith "invalid array" in
      let rec loop i state =
        if i = v.length then %s else let item = v.data.(i) in %s
      in loop 0 initial|} (result "state") (body "loop (i+1) acc")
    else
      sprintf {|let stop = nat (field 1 source) and stride = nat (field 2 source) in
      let rec loop i state =
        if Z.geq i stop then %s else let item = N i in %s
      in loop (nat (field 0 source)) initial|}
        (result "state") (body "loop (Natural.add i stride) acc") in
  sprintf "(let source = %s in let initial = %s in %s%s)" (expr source) (expr init) callback loop
