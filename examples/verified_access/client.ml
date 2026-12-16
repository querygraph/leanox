open Policies
open Access

let () =
  let tickets = [Z.zero; Z.shift_left Z.one 100] in
  let check request allowed =
    assert (lean_canEdit request = allowed);
    assert (lean_approvedTicket request None = None);
    List.iter (fun ticket ->
      let decision = if allowed then Granted (request,ticket) else Denied in
      let approved = if allowed then Some ticket else None in
      assert (lean_review request ticket = decision);
      assert (lean_approvedTicket request (Some ticket) = approved)) tickets in
  List.iter (fun lean_locked ->
    check {lean_role=Reader; lean_locked} false;
    check {lean_role=Editor; lean_locked} (not lean_locked))
    [false; true]

let () =
  List.iter (fun (request,limit) ->
    assert (Quota.lean_grant request limit = min request limit))
    [0,0; max_int,0; 3,5; 7,4; max_int,max_int];
  match Quota.lean_grant (-1) 4 with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "accepted a negative request"

let () =
  let request = {lean_role=Editor; lean_locked=false} in
  match lean_approvedTicket request (Some Z.minus_one) with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "accepted a negative ticket"

let () =
  let editor = {lean_role=Editor; lean_locked=false} in
  let reader = {editor with lean_role=Reader} in
  let rule = Both (Single editor, Single editor) in
  assert (lean_permits rule);
  let restricted = lean_requireEditor rule reader in
  assert (restricted = Both (rule, Single reader));
  assert (not (lean_permits restricted));
  assert (not (lean_permits (Both (restricted, rule))))
