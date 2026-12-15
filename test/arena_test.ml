(* Relocating a cached proof must give every term exactly the id it
   would get when decoding one term at a time, including across gaps
   left by another worker and partially filled chunks. *)
open Leanox
module S = Store

let () =
  let empty = S.of_env (Env.of_list ~last_id:0 []) in
  let store () = { empty with chunks = S.chunks 123 } in
  let direct = store () and cached = store () in
  let a = S.arena () and b = S.arena () in
  let compare n =
    let span = S.reserve_terms cached b n in
    for i = 0 to n - 1 do
      if S.alloc direct a <> S.span_id span i then failwith "wrong term id"
    done;
    if a.next <> b.next || a.stop <> b.stop || a.held <> b.held then
      failwith "wrong arena after relocation" in
  let other = S.arena () and peer = S.arena () in
  compare 0;
  compare 1;
  ignore (S.alloc direct other);
  ignore (S.alloc cached peer);
  List.iter compare [S.chunk - 2; 2; S.chunk - 1; 0; 2 * S.chunk + 17];
  S.clear direct a;
  S.clear cached b;
  S.clear direct other;
  S.clear cached peer;
  (* The first two recycled chunks now run in descending order. *)
  List.iter compare [0; S.chunk; S.chunk + 2; 3 * S.chunk];
  match S.reserve_terms cached b (-1) with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "negative reservation"
