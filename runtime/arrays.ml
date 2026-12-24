(* Init.Data.Array.Basic and Init.Prelude. The compiled operations are
   selected only after checking their reachable definitions against Init.
   All offsets are naturals. Clamp to the logical size before narrowing. *)
let array_value = function
  | A v -> v
  | C ("Array.mk",[:xs:]) -> list_array xs
  | _ -> failwith "expected Array"

let list_to_array _ xs = A (list_array xs)
let array_size _ a = N (Z.of_int (array_value a).length)
let offset v n = Z.to_int (Z.min (nat n) (Z.of_int v.length))
let count n =
  if Z.gt (nat n) (Z.of_int Sys.max_array_length) then failwith "array too large";
  Z.to_int (nat n)
let array_range n = A (vector (Array.init (count n) (fun i -> N (Z.of_int i))))
let array_replicate _ n x = A (vector (Array.make (count n) x))
let array_get _ a i _ =
  let v = array_value a in
  let i = offset v i in
  if i>=v.length then failwith "invalid array index";
  v.data.(i)

(* The logical definition uses getD. Lean's external implementation
   additionally reports a failed bounds check before returning default. *)
let array_get_bang _ dict a i =
  let v = array_value a in
  let i = offset v i in
  if i < v.length then v.data.(i) else begin
    prerr_endline "Error: index out of bounds";
    field 0 dict
  end

(* A call, not inlined: on x86, OxCaml 5.4.0-ox9 loses the expected value
   when an inlined compare-and-set fails (oxcaml#8009), and a losing push
   still needs it. *)
let[@inline never] claim cell n = Atomic.compare_and_set cell n (n+1)

(* A push claims one previously unused slot. Two callers extending the
   same prefix can never write the same slot. A losing caller copies only
   the immutable prefix, as does a push after a pop or a capacity miss.
   The new prefix is observable only after the owner has stored x. *)
let array_push _ a x =
  let v = array_value a in
  let n = v.length in
  if n < Array.length v.data && claim v.claimed n then begin
    v.data.(n) <- x;
    A {v with length=n+1}
  end else begin
    let data = Array.make (min Sys.max_array_length (max 8 (2*n))) E in
    Array.blit v.data 0 data 0 n;
    data.(n) <- x;
    A {data;length=n+1;claimed=Atomic.make (n+1)}
  end

let array_pop _ a =
  let v = array_value a in
  if v.length=0 then a else A {v with length=v.length-1}

let array_append _ a b =
  let a = array_value a and b = array_value b in
  let data = Array.make (a.length+b.length) E in
  Array.blit a.data 0 data 0 a.length;
  Array.blit b.data 0 data a.length b.length;
  A (vector data)

let array_set_if _ a i x =
  let v = array_value a in
  let i = offset v i in
  if i>=v.length then a else
  let data = Array.sub v.data 0 v.length in
  data.(i) <- x; A (vector data)
let array_set ty a i x _ = array_set_if ty a i x

let array_extract _ a start stop =
  let v = array_value a in
  let lo = offset v start and hi = offset v stop in
  A (vector (Array.sub v.data lo (max 0 (hi-lo))))

let array_reverse _ a =
  let v = array_value a in
  A (vector (Array.init v.length (fun i -> v.data.(v.length-1-i))))

(* Split independent elements only. Each job produces an
   ordered chunk. Joining in input order preserves stable filtering.
   A worker gets no further fan-out during a parallel traversal. *)
let array_chunks lo hi f =
  let jobs = Domain.Safe.DLS.get available in
  let n = max 0 (hi-lo) in
  if jobs<=1 || n<=2048 then f lo (lo+n) else
  let grain = max 1024 ((n+jobs*4-1)/(jobs*4)) in
  let blocks = Parallel.chunks ~grain n in
  let parts = Parallel.init ~jobs ~grain:1 blocks (fun k ->
    let #(a,b) = Parallel.range ~grain n k in
    with_jobs 1 (fun () -> f (lo+a) (lo+b))) in
  Array.concat (Iarray.to_list parts)

let array_map _ _ f a =
  let v = array_value a in
  A (vector (array_chunks 0 v.length (fun lo hi ->
    Array.init (hi-lo) (fun i -> apply f v.data.(lo+i)))))

let test p x = match apply p x with
  | C ("Bool.true",_) -> true | C ("Bool.false",_) -> false
  | _ -> failwith "expected Boolean array predicate"

let array_filter _ p a start stop =
  let v = array_value a in
  A (vector (array_chunks (offset v start) (offset v stop) (fun lo hi ->
    let dst = Array.make (hi-lo) E and used = ref 0 in
    for i = lo to hi-1 do
      let x = v.data.(i) in
      if test p x then (dst.(!used) <- x; incr used)
    done;
    if !used=hi-lo then dst else Array.sub dst 0 !used)))

(* Range folds and short-circuiting predicates must retain Lean's order. *)
let array_foldl _ _ f z a start stop =
  let v = array_value a and acc = ref z in
  for i = offset v start to offset v stop - 1 do
    acc := apply (apply f !acc) v.data.(i)
  done; !acc
let array_foldr _ _ f z a start stop =
  let v = array_value a and acc = ref z in
  for i = offset v start - 1 downto offset v stop do
    acc := apply (apply f v.data.(i)) !acc
  done; !acc

let array_search want (_ : value) a p start stop =
  let v = array_value a in
  let hi = offset v stop in
  let rec loop i =
    if i>=hi then bool (not want)
    else if test p v.data.(i)=want then bool want
    else loop (i+1) in
  loop (offset v start)
let array_any = array_search true
let array_all = array_search false
