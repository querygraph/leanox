open Leanox

(* One slot forces all keys to collide. Neither a different term nor
   a different universe scope may inherit the previous result. *)
let () =
  let module C = Memo_cache.Pair in
  let cache = C.create 0 in
  let set t scope env ty =
    C.add_at cache (C.slot cache t scope) t scope #(env,ty) in
  let expect t scope env ty =
    let #(e,v) = C.find_at cache (C.slot cache t scope) t scope in
    assert (e = env && v = ty) in
  let miss t scope = expect t scope (-1) (-1) in
  miss 0 0;
  set 2 3 0 10;
  expect 2 3 0 10;
  miss 3 3;
  miss 2 4;
  set 2 4 7 0;
  miss 2 3;
  expect 2 4 7 0;
  C.clear cache;
  miss 2 4
