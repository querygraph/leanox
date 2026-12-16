open Policies
open Access

let () =
  List.iter (fun lean_locked ->
    assert (not (lean_canEdit {lean_role=Reader; lean_locked}));
    assert (lean_canEdit {lean_role=Editor; lean_locked} = not lean_locked))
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
  let ticket = Z.shift_left Z.one 100 in
  assert (lean_review request ticket = Granted (request,ticket));
  assert (lean_review {request with lean_locked=true} ticket = Denied)
