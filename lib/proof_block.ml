(* A cached theorem owns precisely the terms private to its proof.
   Terms shared with declarations or other proofs already have frozen
   ids. The writer numbers private terms in allocation order. A reader
   assigns fresh ids in that order, translating only backward edges. *)
module S = Store

(* Each proof has one (offset, length) pair in 32-bit words, relative
   to the start of the blocks section. Unselected proofs have offset -1. *)
type index = int array

(* A proof block, in 32-bit words: a head of [nterms; nlevels; nlists;
   nparams; nnats; nstrs; root], then the universe names, levels, level
   lists, nat and string literals, and the terms the proof adds, as
   the store lays them out: head, operands and support. A reference at or
   above the store's count of its kind (terms, levels, lists, names,
   literals) is the block's own, by its place in the block; below, the
   store's. A block owns only terms that no other proof reaches: shared
   terms were promoted when loading the module. *)
let head = 7
let term_words = S.width

let push_bytes out s =
  let n = String.length s in
  if n > Ints.longest then failwith "store cache: a string's length does not fit 32 bits";
  S.push out n;
  for j = 0 to (n + 3) / 4 - 1 do
    let byte k = if 4*j + k < n then Char.code s.[4*j + k] else 0 in
    S.push out (byte 0 lor (byte 1 lsl 8) lor (byte 2 lsl 16) lor (byte 3 lsl 24))
  done

let read_bytes (buf : Ints.t) at limit =
  if at >= limit then failwith "store cache: missing string length";
  let n = Ints.get buf at in
  if n < 0 || at + 1 + (n + 3) / 4 > limit then failwith "store cache: a block's string runs out";
  let s = String.init n (fun k -> Char.chr ((Ints.get buf (at + 1 + k / 4) lsr (8 * (k land 3))) land 255)) in
  s,at + 1 + (n + 3) / 4

(* A fresh arena per proof. Chunks can come from different domains,
   so ids within a chunk are consecutive but the chunks may be in any
   order. All except the last one are full. An empty arena has no
   chunks and [next = stop]. *)
let encode (s : S.t) (a : S.arena) root out =
  let chunks = Array.of_list (List.rev a.held) in
  let n = Array.length chunks * S.chunk - (a.stop - a.next) in
  let id k = chunks.(k / S.chunk) + k mod S.chunk in
  let term x =
    let rec find k =
      let offset = x - chunks.(k) in
      if offset >= 0 && offset < S.chunk then s.terms + k * S.chunk + offset
      else find (k + 1) in
    if x < s.terms then x else find 0 in
  S.push out n; S.push out (a.alevels.len / 3); S.push out (Dynarray.length a.alists);
  S.push out (Dynarray.length a.aparams); S.push out (Dynarray.length a.anats);
  S.push out (Dynarray.length a.astrs); S.push out (term root);
  Dynarray.iter (push_bytes out) a.aparams;
  for i = 0 to a.alevels.len - 1 do S.push out (Ints.get a.alevels.data i) done;
  Dynarray.iter (fun xs -> S.push out (Array.length xs); Array.iter (S.push out) xs) a.alists;
  Dynarray.iter (fun z -> push_bytes out (Z.to_bits z)) a.anats;
  Dynarray.iter (push_bytes out) a.astrs;
  for k = 0 to n - 1 do
    let i = id k in
    let w j = Ints.get s.nodes (S.width * i + j) in
    let h = w 0 in
    let #(a,b,c) = S.map_operands ~term ~level:Fun.id ~levels:Fun.id ~nat:Fun.id ~str:Fun.id
        (h land 15) (w 1) (w 2) (w 3) in
    S.push_term out h a b c (S.support (fun _ k -> w k) i)
  done

(* A domain owns a whole module at a time. It writes a contiguous
   range of the file with one pwrite and fills disjoint index slots. *)
let write ~jobs fd ~at:blocks_at (store : S.t) =
  (* By module, its theorems' proofs, each written once. *)
  let modules = Array.fold_left (fun n (pr : S.proof) -> max n (pr.source + 1)) 0 store.proofs in
  let by_module = Array.make modules [] and wanted = Array.make (Array.length store.proofs) false in
  Array.iter (fun (d : S.decl) -> match d.kind with
    | S.Thm p -> wanted.(p) <- true
    | _ -> ()) store.decls;
  for p = Array.length store.proofs - 1 downto 0 do
    let m = store.proofs.(p).source in
    if wanted.(p) && m >= 0 then by_module.(m) <- p :: by_module.(m)
  done;
  let blocks = Array.make (2 * Array.length store.proofs) (-1) in
  let cursor = Atomic.make blocks_at in
  ignore (Parallel.init ~jobs ~grain:1 modules (fun m ->
    if by_module.(m) <> [] then begin
      let arena = S.arena () and out = S.buffer ~capacity:65536 () in
      let starts = List.map (fun p ->
        let start = out.len in
        let root = store.decode store arena store.proofs.(p) in
        encode store arena root out;
        S.clear store arena;
        p,start,out.len - start) by_module.(m) in
      let at = Atomic.fetch_and_add cursor (4 * out.len) in
      Cache_io.pwrite fd out.data 0 (4 * out.len) at;
      List.iter (fun (p,start,len) ->
        blocks.(2*p) <- (at - blocks_at) / 4 + start; blocks.(2*p+1) <- len) starts
    end));
  blocks,Atomic.get cursor

let validate ~bytes ~files (blocks : index) (proofs : S.proof array) (decls : S.decl array) =
  let words = bytes / 4 in
  if Array.length blocks <> 2 * Array.length proofs then failwith "malformed block index";
  Array.iteri (fun p (pr : S.proof) ->
    let start = blocks.(2*p) and len = blocks.(2*p+1) in
    if start <> -1 && (start < 0 || len < head || len > words - start) then
      failwith "malformed block index";
    (* A negative source would make Store.proof read the block index
       as a term id instead. Each source has at least one file. *)
    if pr.source < 0 || pr.source >= files || pr.root <> p then failwith "malformed proofs") proofs;
  Array.iter (fun (d : S.decl) -> match d.kind with
    | S.Thm p when p < 0 || p >= Array.length proofs || blocks.(2*p) < 0 ->
        failwith "a theorem without its proof"
    | _ -> ()) decls

(* Each domain reuses one input buffer. *)
let scratch : Ints.t ref Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> ref (Ints.make 0 0))

(* A proof's block put into an arena: its names, levels and lists made
   or found there, then each term, in one pass, a fresh term with its
   references rewritten. No term of the block can be in the arena
   already, as no other proof reaches it, so the arena ends as decoding
   the proof from its file would leave it. [base] is the store the
   blocks were written for: the one given may extend it. *)
let reader fd ~at:blocks_at (blocks : index) (base : S.t) =
  let line_named s = match Hashtbl.find_opt base.ids s with
    | Some c -> S.line_word base.decls.(c).line | None -> S.line_word max_int in
  let literal = S.literal_lines (S.literal_constants base.edition) line_named in
  let sp = Array.length base.params and sl = Array.length base.levels / 3
  and sli = Array.length base.lists and terms = base.terms
  and sn = Array.length base.nats and ss = Array.length base.strs in
  fun (s : S.t) (a : S.arena) (pr : S.proof) ->
  let late = S.latest_line s.latest ~line:(fun c -> S.line_word s.decls.(c).line) ~literal in
  let fail () = failwith "store cache: invalid proof block" in
  let p = pr.root in
  if p < 0 || 2 * p + 1 >= Array.length blocks || blocks.(2*p) < 0 then fail ();
  let at = blocks.(2*p) and len = blocks.(2*p+1) in
  let bufr = (Domain.DLS.get [@alert "-unsafe_multidomain"]) scratch in
  if Ints.length !bufr < len then bufr := Ints.make (max len (2 * Ints.length !bufr)) 0;
  let buf = !bufr in
  Cache_io.pread fd buf 0 (4 * len) (blocks_at + 4 * at);
  let w i = if i >= len then fail () else Ints.get buf i in
  let n = w 0 and nlv = w 1 and nli = w 2 and npa = w 3 and nna = w 4 and nst = w 5 in
  if n < 0 || nlv < 0 || nli < 0 || npa < 0 || nna < 0 || nst < 0 then fail ();
  let cur = ref head in
  let bytes () = let x,next = read_bytes buf !cur len in cur := next; x in
  let params = Array.init npa (fun _ -> S.arena_param s a (bytes ())) in
  let levels = Array.make nlv 0 in
  let level i x = if x < sl then x else let j = x - sl in if j >= i then fail () else levels.(j) in
  for i = 0 to nlv - 1 do
    let k = w !cur and x = w (!cur + 1) and y = w (!cur + 2) in
    cur := !cur + 3;
    levels.(i) <-
      if k = S.param then S.arena_level s a k (if x < sp then x else params.(x - sp)) 0
      else S.arena_level s a k (level i x) (level i y)
  done;
  let lists = Array.init nli (fun _ ->
    let m = w !cur in
    if m < 0 then fail ();
    let key = List.init m (fun j -> level nlv (w (!cur + 1 + j))) in
    cur := !cur + 1 + m; S.arena_list s a key) in
  let nats = Array.init nna (fun _ -> Z.of_bits (bytes ())) in
  let strs = Array.init nst (fun _ -> bytes ()) in
  if !cur + term_words * n <> len then fail ();
  let span = S.reserve_terms s a n in
  let term i x =
    if x < 0 then fail () else if x < terms then x else
    let j = x - terms in
    if j >= i then fail () else S.span_id span j in
  for i = 0 to n - 1 do
    let q = !cur + term_words * i in
    let h = Ints.get buf q and x = Ints.get buf (q + 1) and y = Ints.get buf (q + 2)
    and z = Ints.get buf (q + 3) in
    let #(x,y,z) = S.map_operands ~term:(term i) ~level:(level nlv)
        ~levels:(fun j -> if j < sli then j else lists.(j - sli))
        ~nat:(fun j -> S.arena_nat s a nats.(j - sn))
        ~str:(fun j -> S.arena_str s a strs.(j - ss))
        (h land 15) x y z in
    S.set_term s (S.span_id span i) h x y z (S.support (fun q k -> Ints.get buf (q + k)) q) (late (h land 15) x y z)
  done;
  term n (w 6)
