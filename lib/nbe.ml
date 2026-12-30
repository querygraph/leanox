(* The kernel as an evaluator. A term is never rebuilt: it is evaluated
   in an environment of values to a weak-head value, and a binder
   becomes a closure, so beta reduction is one environment push and
   universe instantiation rides on the closure. Values, environments
   and levels are hash-consed in flat integer arrays owned by one
   domain, so equal computations are one value, structural equality is
   an integer comparison, and the reduct and type of a value are stored
   beside it. Facts about values hold in every later declaration, so a
   worker keeps its arena from one declaration to the next.

   The design follows slean's evaluation kernel (itself after nano-lean
   and Gruszka). The rules are Lean's src/kernel/type_checker.cpp. *)
module S = Store
module Ids = Term.Ids

let fail fmt = Printf.ksprintf failwith fmt

(* On integers. Stdlib's compare any two values, by a call. *)
let min = Int.min and max = Int.max

(* Value tags. Bit 4 of the first word marks a value that mentions a
   free variable. *)
let vsort = 0 and vnat = 1 and vbig = 2 and vstr = 3 and vlam = 4 and vpi = 5
and vpit = 6 and vconst = 7 and vfvar = 8 and vproj = 9 and vapp = 10 and vdummy = 11
and vbytes = 12
(* A term with what it reads, keeping its value or its type. Never an
   operand of another value. *)
and vvalue = 13 and vtype = 14

(* A natural number below this bound is stored in the value itself. *)
let small_limit = 1 lsl 30

(* A value is eight words, half a cache line: its tag and three
   operands, then what it reduces to without unfolding, its weak head
   normal form, its type and the unfolding of its head, each -1 until
   it is known. Reading a value's reduct or type touches the line that
   holds the value. *)
let val_width = 8
(* The arguments an application keeps together, a power of two; see
   [run_start]. *)
let block = 256
let core_memo = 4 and whnf_memo = 5 and type_memo = 6 and unfold_memo = 7
(* A lambda's type does not unfold. It keeps there the type of the body
   under the whole run of lambdas, when that mentions no free variable:
   it is then the same for all arguments. *)
let body_type = unfold_memo

let ( .%() ) = Ints.get and ( .%()<- ) = Ints.set

(* Slots in the table of closed terms met lately, less one. *)
let front_mask = (1 lsl 15) - 1

(* A budget that is not counted down. *)
let unlimited = 0x3FFFFFFF

type worker = {
  (* The counters that change at every step, and the operation counts.
     On ARM a store to a heap word or a mutable field is preceded by a
     memory barrier; a store to a 32-bit cell off the heap is not. *)
  regs : Ints.t;
  store : S.t;
  nodes : Ints.t;
  mutable vals : Ints.t;        (* eight words a value, see val_width *)
  (* An application holds its head, where its arguments start in the
     spine pool (see run_start), and how many there are. Its head is
     never an application. *)
  mutable vtab : Ints.t;        (* value id + 1 by hash, 0 when free *)
  mutable spine : Ints.t;       (* what every application and closure holds *)
  mutable lvls : int array;     (* three words: kind, two operands *)
  mutable nlvls : int;
  lvl_ids : Int_table.t;
  mutable lists : int array;    (* two words: head, tail *)
  mutable nlists : int;
  list_ids : Int_table.t;
  mutable subs : int array;     (* two words: a constant with the parameters, level list *)
  mutable nsubs : int;
  sub_ids : Int_table.t;
  level_memo : Memo_cache.t;
  level_eqs : Int_table.t;
  mutable depths : Ints.t;     (* number of live locals of each type *)
  (* The free variables in scope, innermost last. *)
  mutable live : int array;
  mutable nlive : int;
  bigs : Z.t Dynarray.t;
  big_ids : (Z.t,int) Hashtbl.t;
  strs : string Dynarray.t;
  str_ids : (string,int) Hashtbl.t;
  evaluated : Frame_cache.t;    (* open term, substitution and what it reads → value *)
  typed : Frame_cache.t;        (* the same → type, under [ikey] *)
  infers : Memo_cache.t;        (* closed term → type, under [ikey] *)
  equal : Int_table.t;
  front : Ints.t;               (* three words: closed term, substitution, value *)
  closed : Int_table.t;         (* the value of a closed term, by term and substitution *)
  session : int;                (* values held before a new session starts *)
  masks : Int_table.t;          (* by constant and argument count, for every session *)
  wides : Int_table.t;          (* wide supports by store term, two halves, for every session *)
  arena : S.arena;              (* the proofs decoded in this session, see Store.proof *)
  arena_wides : Int_table.t;    (* wide supports of the arena's terms, for this session *)
  fars : Far_reads.t Ids.t;          (* by store term, see wide_support *)
  arena_fars : Far_reads.t Ids.t;    (* the same for this session's arena *)
  active : unit Ids.t;    (* unfinished deep beta calls, by closure *)
  mutable stack : Ints.t;       (* argument spines being applied *)
  mutable limit : int;
  mutable mode : int;           (* the safety of the declaration being checked *)
  mutable scope : int;
  mutable params : int array;
  renovated : bool;             (* the rules of Lean 4.38 apply *)
  mutable eager : bool;         (* within an argument [eagerReduce _ _] *)
  mutable allowance : int;      (* the steps this declaration started with *)
  (* From 4.38 a constructor is checked with the types of its block as
     axioms: the line of that block, or -1. What is remembered must not
     cross that border, so a session ends when it would: [newest] is
     the last line whose checking saw its types as they are, and
     [hidden] tells that a constructor's check met one as an axiom. *)
  mutable abstract : int;
  mutable newest : int;
  mutable hidden : bool;
}

let[@inline] get_sp w = Ints.get w.regs 0
let[@inline] set_sp w v = Ints.set w.regs 0 v
let[@inline] get_fuel w = Ints.get w.regs 1
let[@inline] set_fuel w v = Ints.set w.regs 1 v
let[@inline] get_budget w = Ints.get w.regs 2
let[@inline] set_budget w v = Ints.set w.regs 2 v
let[@inline] get_nvals w = Ints.get w.regs 3
let[@inline] set_nvals w v = Ints.set w.regs 3 v
let[@inline] get_nspine w = Ints.get w.regs 4
let[@inline] set_nspine w v = Ints.set w.regs 4 v

(* A worker that shares the processor's cache with others keeps less:
   on eight domains the smaller tables cost a few percent more
   operations and save more than that in time. *)
let create store = S.check_numbers store; {
  regs = (let r = Ints.make 32 0 in Ints.set r 2 unlimited; r);
  store; nodes = store.S.nodes;
  vals = Ints.make (val_width * 4096) (-1);
  vtab = Ints.make 8192 0; spine = Ints.make 8192 0;
  lvls = Array.make (3 * 256) 0; nlvls = 1; lvl_ids = Int_table.create 8;
  lists = Array.make (2 * 256) 0; nlists = 1; list_ids = Int_table.create 8;
  subs = Array.make (2 * 256) 0; nsubs = 1; sub_ids = Int_table.create 8;
  level_memo = Memo_cache.create 13; level_eqs = Int_table.create 6;
  depths = Ints.make 256 0; live = Array.make 64 0; nlive = 0;
  bigs = Dynarray.create (); big_ids = Hashtbl.create 16;
  strs = Dynarray.create (); str_ids = Hashtbl.create 16;
  evaluated = Frame_cache.create 15;
  typed = Frame_cache.create 14;
  infers = Memo_cache.create 16;
  (* A longer session and larger caches forget less and do less work, but
     past these sizes they take more memory and no less time. *)
  session = 1 lsl 21;
  equal = Int_table.create 11; closed = Int_table.create 12; front = Ints.make (3 * (front_mask + 1)) (-1);
  masks = Int_table.create 10; wides = Int_table.create 8;
  arena = S.arena (); arena_wides = Int_table.create 4;
  fars = Ids.create 16; arena_fars = Ids.create 16;
  active = Ids.create 16; stack = Ints.make 1024 0;
  limit = 0; mode = S.safe; scope = 0; params = [||];
  renovated = store.S.edition = Edition.Lean_4_38;
  eager = false; allowance = 0;
  abstract = -1; newest = -1; hidden = false;
}

(* Start a new session: forget every value and every fact about one. *)
let reset w =
  w.newest <- -1; w.hidden <- false;
  Ints.set w.regs 18 (Ints.get w.regs 18 + 1);
  Ints.set w.regs 30 0;   (* the placeholder value, made again on demand *)
  Ints.fill (Ints.sub w.vals (val_width * get_nvals w)) (-1);
  set_nvals w (0); set_nspine w (0); w.nlvls <- 1; w.nlists <- 1; w.nsubs <- 1;
  if w.nlive > 0 then begin Ints.fill w.depths 0; w.nlive <- 0 end;
  List.iter Int_table.clear
    [w.lvl_ids; w.list_ids; w.sub_ids; w.level_eqs; w.equal; w.closed; w.arena_wides];
  S.clear w.store w.arena;
  Memo_cache.clear w.level_memo;
  Memo_cache.clear w.infers; Frame_cache.clear w.evaluated; Frame_cache.clear w.typed;
  Ints.fill w.vtab 0; Ints.fill w.front (-1);
  Ids.clear w.active; Ids.reset w.arena_fars;
  Dynarray.clear w.bigs; Hashtbl.reset w.big_ids;
  Dynarray.clear w.strs; Hashtbl.reset w.str_ids

(* A longer copy of one of a worker's arrays, which [give_back] ends. *)
let longer ?(fill=0) a extra = Ints.grow ~make:Ints.make_owned a extra fill

(* Give back the tables that grow. The worker cannot be used again. *)
let give_back w =
  List.iter Ints.free [w.vals; w.vtab; w.spine; w.depths; w.stack];
  List.iter Int_table.give_back
    [w.lvl_ids; w.list_ids; w.sub_ids; w.level_eqs; w.equal; w.closed; w.masks; w.wides; w.arena_wides;
     w.arena.S.decoded; w.arena.S.level_ids]

(* What a worker counts. Each belongs to one domain, so counting costs
   an increment and nothing is shared. *)
let evals = 0 and eval_misses = 1 and values = 2 and frames = 3 and infers = 4
and infer_misses = 5 and comparisons = 6 and comparison_misses = 7 and unfoldings = 8
and reductions = 9 and sessions = 10
let count_names = [|"evaluations";"evaluation misses";"values";"large frames";"inferences";
  "inference misses";"comparisons";"comparison misses";"unfoldings";"reductions";"sessions"|]
(* Counting is for LEANOX_STATS; otherwise it is one test of a constant. *)
let tracing = Sys.getenv_opt "LEANOX_TRACE" <> None
let counting = Sys.getenv_opt "LEANOX_STATS" <> None
let[@inline] count w k = if counting then Ints.set w.regs (8+k) (Ints.get w.regs (8+k) + 1)
let counted w k = Ints.get w.regs (8+k)

exception Out_of_budget

let tick w =
  set_fuel w ((get_fuel w) - 1);
  if (get_fuel w) < 0 then fail "kernel step budget exhausted";
  if (get_budget w) <> unlimited then begin
    set_budget w ((get_budget w) - 1);
    if (get_budget w) < 0 then raise_notrace Out_of_budget
  end

let grow a n fill =
  if Array.length a + n > Ints.longest then fail "too many universe levels or locals";
  let b = Array.make (2 * Array.length a + n) fill in
  Array.blit a 0 b 0 (Array.length a); b

(* Universe levels. Level 0 is zero. *)
let lvl w k a b =
  let r = Int_table.find w.lvl_ids k a b in
  if r >= 0 then r else begin
    let id = w.nlvls in
    if 3 * id + 3 > Array.length w.lvls then w.lvls <- grow w.lvls 3 0;
    w.lvls.(3*id) <- k; w.lvls.(3*id+1) <- a; w.lvls.(3*id+2) <- b;
    w.nlvls <- id + 1; Int_table.add w.lvl_ids k a b id; id
  end
let lkind w l = if l = 0 then S.zero else w.lvls.(3*l)
let lsucc w a = lvl w S.succ a 0
let rec positive w l =
  let k = lkind w l in
  if k = S.succ then true
  else if k = S.max then positive w w.lvls.(3*l+1) || positive w w.lvls.(3*l+2)
  else if k = S.imax then positive w w.lvls.(3*l+2)
  else false
let lmax w a b = if a = 0 || a = b then b else if b = 0 then a else lvl w S.max a b
let limax w a b =
  if b = 0 || a = 0 || a = b || (lkind w a = S.succ && w.lvls.(3*a+1) = 0) then b
  else if positive w b then lmax w a b else lvl w S.imax a b

let rec to_level w l : Level.t =
  let k = lkind w l in
  if k = S.zero then Zero else
  let a = w.lvls.(3*l+1) and b = w.lvls.(3*l+2) in
  if k = S.succ then Succ (to_level w a)
  else if k = S.max then Max (to_level w a,to_level w b)
  else if k = S.imax then Imax (to_level w a,to_level w b)
  else Param (string_of_int a)

(* Whether a level is 0 whatever its parameters are. This is most of
   what is asked about levels. *)
let rec level_is_zero w l =
  l = 0 || begin
    let k = lkind w l in
    let zero i = level_is_zero w w.lvls.(3*l+i) in
    if k = S.max then zero 1 && zero 2 else k = S.imax && zero 2
  end

let level_eq w a b =
  let lo = min a b and hi = max a b in
  lo = hi || if lo = 0 then level_is_zero w hi else begin
    let m = Int_table.find w.level_eqs lo hi 0 in
    if m >= 0 then m = 1 else begin
      let r = Edition.level_equal w.store.edition (to_level w a) (to_level w b) in
      Int_table.add w.level_eqs lo hi 0 (if r then 1 else 0); r
    end
  end

(* Level lists are cons cells. List 0 is empty. *)
let cons w head tail =
  let r = Int_table.find w.list_ids head tail 0 in
  if r >= 0 then r else begin
    let id = w.nlists in
    if 2 * id + 2 > Array.length w.lists then w.lists <- grow w.lists 2 0;
    w.lists.(2*id) <- head; w.lists.(2*id+1) <- tail;
    w.nlists <- id + 1; Int_table.add w.list_ids head tail 0 id; id
  end
let rec list_length w l = if l = 0 then 0 else 1 + list_length w w.lists.(2*l+1)
let rec list_eq w a b =
  a = b || (a <> 0 && b <> 0 && level_eq w w.lists.(2*a) w.lists.(2*b)
            && list_eq w w.lists.(2*a+1) w.lists.(2*b+1))

(* A substitution instantiates the universe parameters of a constant.
   Substitution 0 is the identity. A constant applied to exactly its
   own parameters also gets the identity, so more closures coincide.
   Constants whose parameters have the same names (one [scope]) share
   their substitutions, and so the values of the terms they share. *)
let sub_of w n ls =
  let S.{ params; scope; name; _ } = w.store.decls.(n) in
  if list_length w ls <> Array.length params then fail "wrong universe arity for %s" name;
  let rec same i l =
    l = 0 || (lkind w w.lists.(2*l) = S.param && w.lvls.(3*w.lists.(2*l)+1) = params.(i)
              && same (i+1) w.lists.(2*l+1)) in
  if same 0 ls then 0 else
  let r = Int_table.find w.sub_ids scope ls 0 in
  if r >= 0 then r else begin
    let id = w.nsubs in
    if 2 * id + 2 > Array.length w.subs then w.subs <- grow w.subs 2 0;
    w.subs.(2*id) <- n; w.subs.(2*id+1) <- ls;
    w.nsubs <- id + 1; Int_table.add w.sub_ids scope ls 0 id; id
  end

let rec sub_level w l sub =
  if l = 0 then 0 else
  let lp = Memo_cache.slot w.level_memo l sub 0 in
  let m = Memo_cache.find_at w.level_memo lp l sub 0 in
  if m >= 0 then m else begin
    let level = S.level_at w.store w.arena l in
    let k = level 0 and a = level 1 and b = level 2 in
    let r =
      if k = S.succ then lsucc w (sub_level w a sub)
      else if k = S.max then let x = sub_level w a sub in lmax w x (sub_level w b sub)
      else if k = S.imax then let x = sub_level w a sub in limax w x (sub_level w b sub)
      else if sub = 0 then lvl w S.param a 0
      else begin
        let params = w.store.decls.(w.subs.(2*sub)).params in
        let rec nth i l =
          if i = Array.length params then fail "undeclared universe %s" (S.param_at w.store w.arena a)
          else if params.(i) = a then w.lists.(2*l) else nth (i+1) w.lists.(2*l+1) in
        nth 0 w.subs.(2*sub+1)
      end in
    Memo_cache.add_at w.level_memo lp l sub 0 r; r
  end

let sub_list w list sub =
  if list = 0 then 0 else
  let lp = Memo_cache.slot w.level_memo list sub 1 in
  let m = Memo_cache.find_at w.level_memo lp list sub 1 in
  if m >= 0 then m else begin
    let xs = S.list_at w.store w.arena list in
    let r = ref 0 in
    for i = Array.length xs - 1 downto 0 do r := cons w (sub_level w xs.(i) sub) !r done;
    Memo_cache.add_at w.level_memo lp list sub 1 !r; !r
  end

(* Values. *)
(* The first word holds the tag in bits 0-3 and the free variable mark
   in bit 4. *)
let[@inline] tag w v = Ints.get w.vals (val_width*v) land 15
let[@inline] is_open w v = Ints.get w.vals (val_width*v) land 16 <> 0
let[@inline] va w v = Ints.get w.vals (val_width*v+1)
let[@inline] vb w v = Ints.get w.vals (val_width*v+2)
let[@inline] vc w v = Ints.get w.vals (val_width*v+3)

let[@inline] mix a b c =
  let h = (a * 0x9E3779B97F4A7C1) lxor (b * 0xC2B2AE3D27D4EB5) lxor c in
  let h = (h lxor (h lsr 32)) * 0x165667B19E3779F in
  h lxor (h lsr 32)

(* The compiler's builtins, with a C function behind each. *)
external ctz : (int64 [@unboxed]) -> (int [@untagged])
  = "leanox_ctz_boxed" "caml_int64_ctz_unboxed_to_untagged" [@@noalloc] [@@builtin]
external popcount : (int [@untagged]) -> (int [@untagged])
  = "leanox_popcount_boxed" "caml_int_popcnt_untagged_to_untagged" [@@noalloc] [@@builtin]

(* Runs of values are hashed in 64-bit registers. The multiplier is
   small enough to be part of an instruction; [mix] or [slot] spreads
   the result over all bits at the end. *)
let[@inline] roll64 h x = Int64.mul (Int64.logxor h x) 0x5BD1E995L
let[@inline] roll h x = Int64.to_int (roll64 (Int64.of_int h) (Int64.of_int x))
let[@inline] hash_run xs at n h =
  let h = ref (Int64.of_int h) in
  for i = at to at + n - 1 do h := roll64 !h (Ints.get64 xs i) done;
  Int64.to_int !h

(* An application of [n] arguments holds those from [run_start n] on.
   Up to [block] arguments that is all of them. A longer one holds its
   last block, and before it in the spine pool a link to the
   application of the arguments before. So one more argument copies at
   most a block, however many there are: a function given n arguments
   one at a time costs n and not n^2, in time and in the pool.
   Argument i is at vb + i either way. *)
let[@inline] run_start n = (n - 1) land (- block)
let link w v = Ints.get w.spine (vb w v + run_start (vc w v) - 1)

let[@inline] node w t k = Ints.get w.nodes (S.width*t+k)
let[@inline] mask_of w t = S.support (node w) t


(* What a term reads of its frame, exactly: a mask of the variables below
   [near], in which the bit [far] says that there are others. *)
let near = S.near
let far = S.beyond

(* Past [near] variables the store's support says only that there are more.
   What the term reads is then found once and kept: the mask in two
   halves, and the variables from [near] on in a [Far_reads.t]. *)
let rec wide_support w t =
  let m = mask_of w t in
  if m land S.beyond = 0 then m else begin
    (* An arena term's id is another term's in the next session. *)
    let stored = t < w.store.terms in
    let wides = if stored then w.wides else w.arena_wides in
    let lo = Int_table.find wides t 0 0 in
    if lo >= 0 then lo lor (Int_table.find wides t 1 0 lsl 30) else begin
      let k = node w t 0 land 15 in
      let mask = ref 0 and others = ref Far_reads.none in
      let reads u =
        mask := !mask lor (wide_support w u land (far - 1));
        others := Far_reads.union !others (far_reads w u) in
      let reads_under u =
        let m = wide_support w u land (far - 1) in
        let #(entered,rest) = Far_reads.under ~near (far_reads w u) in
        mask := !mask lor (m lsr 1) lor (if entered then 1 lsl (near - 1) else 0);
        others := Far_reads.union !others rest in
      if k = S.bound then begin
        let i = node w t 1 in
        if i < near then mask := 1 lsl i else others := Far_reads.one i
      end
      else if k = S.app then (reads (node w t 1); reads (node w t 2))
      else if k = S.lam || k = S.pi then (reads (node w t 1); reads_under (node w t 2))
      else if k = S.let_ then (reads (node w t 1); reads (node w t 2); reads_under (node w t 3))
      else if k = S.proj then reads (node w t 3);
      let r = if Far_reads.is_none !others then !mask else begin
        Ids.replace (if stored then w.fars else w.arena_fars) t !others;
        !mask lor far
      end in
      Int_table.add wides t 0 0 (r land ((1 lsl 30) - 1));
      Int_table.add wides t 1 0 (r lsr 30);
      r
    end
  end

(* The variables from [near] on. Asked after [wide_support]. *)
and far_reads w t =
  if mask_of w t land S.beyond = 0 then Far_reads.none else
  match Ids.find_opt (if t < w.store.terms then w.fars else w.arena_fars) t with
  | Some r -> r
  | None -> Far_reads.none

let[@inline] support w t =
  let m = mask_of w t in
  if m land S.beyond = 0 then m else wide_support w t

(* How many values a term reads, by its support. *)
let[@inline] reads w t m =
  if m land far = 0 then popcount m
  else popcount (m land (far - 1)) + Far_reads.length (far_reads w t)

(* A closure holds its term, its substitution and, in the spine pool,
   the values its term reads, innermost first. *)
let[@inline] is_closure t = t = vlam || t = vpi || t = vpit || t = vvalue || t = vtype

let hash_value w id =
  let p = val_width * id in
  let t = Ints.get w.vals p land 15 and a = Ints.get w.vals (p+1) in
  if is_closure t then begin
    let h = hash_run w.spine (Ints.get w.vals (p+2)) (reads w a (support w a)) 0 in
    mix (t lor (a lsl 4)) (Ints.get w.vals (p+3)) h
  end
  else if t <> vapp then mix (t lor (a lsl 4)) (Ints.get w.vals (p+2)) (Ints.get w.vals (p+3))
  else begin
    let at = Ints.get w.vals (p+2) and n = Ints.get w.vals (p+3) in
    let from = run_start n in
    let h = hash_run w.spine (at + from) (n - from) (if from = 0 then 0 else link w id) in
    mix (t lor (a lsl 4)) n h
  end

(* What is remembered about a new value is -1 already: so are all words of
   the table that no value has. *)
let add_value w slot t a b c opened =
  let id = (get_nvals w) in
  if val_width * id + val_width > Ints.length w.vals then w.vals <- longer ~fill:(-1) w.vals val_width;
  let p = val_width * id in
  Ints.set w.vals p (t lor (if opened then 16 else 0));
  Ints.set w.vals (p+1) a; Ints.set w.vals (p+2) b; Ints.set w.vals (p+3) c;
  set_nvals w (id + 1); count w values;
  Ints.set w.vtab slot (id + 1);
  if 2 * (get_nvals w) > Ints.length w.vtab - 1 then begin
    let size = 2 * Ints.length w.vtab in
    let tab = Ints.make_owned size 0 and mask = size - 1 in
    for id = 0 to (get_nvals w) - 1 do
      let i = ref (hash_value w id land mask) in
      while Ints.get tab !i <> 0 do i := (!i + 1) land mask done;
      Ints.set tab !i (id + 1)
    done;
    (* Whoever looked in the old table has the place [slot] from it, and
       is done with it. *)
    Ints.free w.vtab; w.vtab <- tab
  end;
  id

let[@inline] intern w t a b c opened =
  let tab = w.vtab and vals = w.vals in
  let mask = Ints.length tab - 1 in
  let i = ref (mix (t lor (a lsl 4)) b c land mask) and found = ref (-1) in
  while
    let id = Ints.get tab !i - 1 in
    if id < 0 then false
    else begin
      let p = val_width * id in
      if Ints.get vals p land 15 = t && Ints.get vals (p+1) = a
         && Ints.get vals (p+2) = b && Ints.get vals (p+3) = c
      then (found := id; false)
      else (i := (!i + 1) land mask; true)
    end
  do () done;
  if !found >= 0 then !found else add_value w !i t a b c opened

let mk_sort w l = intern w vsort l 0 0 false
let mk_const w n ls = intern w vconst n ls 0 false
let known w n what = if n < 0 then fail "%s is not declared" what else mk_const w n 0
let of_z w n =
  if Z.sign n >= 0 && Z.fits_int n && Z.to_int n < small_limit then
    intern w vnat (Z.to_int n) 0 0 false
  else begin
    let i = match Hashtbl.find_opt w.big_ids n with
      | Some i -> i
      | None ->
          let i = S.next "numerals" w.bigs in
          Dynarray.add_last w.bigs n; Hashtbl.add w.big_ids n i; i in
    intern w vbig i 0 0 false
  end
let to_z w v = if tag w v = vnat then Z.of_int (va w v) else Dynarray.get w.bigs (va w v)
let is_lit w v = let t = tag w v in t = vnat || t = vbig
let of_text w tag s =
  let i = match Hashtbl.find_opt w.str_ids s with
    | Some i -> i
    | None ->
        let i = S.next "strings" w.strs in
        Dynarray.add_last w.strs s; Hashtbl.add w.str_ids s i; i in
  intern w tag i 0 0 false
let of_string w s = of_text w vstr s
let of_bytes w s = of_text w vbytes s

let head w v = if tag w v = vapp then va w v else v
let nargs w v = if tag w v = vapp then vc w v else 0
let rec early_arg w v i =
  if i >= run_start (vc w v) then Ints.get w.spine (vb w v + i) else early_arg w (link w v) i
let[@inline] arg w v i =
  if vc w v <= block then Ints.get w.spine (vb w v + i) else early_arg w v i

(* Two runs of values with one hash are nearly always the same, so they are
   compared to the end, with one test there and none on the way: [differ]
   adds what tells one pair apart to what told the pairs before. *)
let[@inline] differ other x y = Int64.logor other (Int64.logxor x y)
let[@inline] same_run xs i ys j n =
  let other = ref 0L in
  for k = 0 to n - 1 do
    other := differ !other (Ints.get64 xs (i + k)) (Ints.get64 ys (j + k))
  done;
  Int64.equal !other 0L

(* The application of the head [f] whose last block holds the [m]
   arguments at [lo] in the spine pool, then stack slots first to
   stop-1. Before the block come [from] arguments, those of the
   application [before]; both are 0 when there is one block. The two
   runs are hashed and compared where they are, and copied into the
   pool only when the application is new. *)
let[@inline always] intern_joined w f before from lo m first stop =
  let k = stop - first in
  let n = from + m + k in
  let spine = w.spine and stack = w.stack in
  let h = hash_run stack first k (hash_run spine lo m before) in
  let tab = w.vtab and vals = w.vals in
  let mask = Ints.length tab - 1 in
  let i = ref (mix (vapp lor (f lsl 4)) n h land mask) and found = ref (-1) in
  while
    let id = Ints.get tab !i - 1 in
    if id < 0 then false
    else begin
      let p = val_width * id in
      if Ints.get vals p land 15 = vapp && Ints.get vals (p+1) = f && Ints.get vals (p+3) = n
         && begin
           let start = Ints.get vals (p+2) + from in
           (from = 0 || Ints.get spine (start - 1) = before)
           && same_run spine start spine lo m && same_run spine (start + m) stack first k
         end
      then (found := id; false)
      else (i := (!i + 1) land mask; true)
    end
  do () done;
  if !found >= 0 then !found else begin
    let opened = ref (is_open w f || (from > 0 && is_open w before)) in
    for j = lo to lo + m - 1 do if is_open w (Ints.get spine j) then opened := true done;
    for j = first to stop - 1 do if is_open w (Ints.get stack j) then opened := true done;
    let start = get_nspine w + (if from = 0 then 0 else 1) in
    let top = start + m + k in
    if top > Ints.length w.spine then w.spine <- longer w.spine (m + k + 1);
    let spine = w.spine in
    if from > 0 then Ints.set spine (start - 1) before;
    for j = 0 to m - 1 do Ints.set spine (start + j) (Ints.get spine (lo + j)) done;
    for j = 0 to k - 1 do Ints.set spine (start + m + j) w.stack.%(first + j) done;
    set_nspine w top;
    add_value w !i vapp f (start - from) n !opened
  end

let intern_run w f before from lo m first stop = intern_joined w f before from lo m first stop
(* The usual case, by itself: at most [block] arguments, all on the stack. *)
let intern_args w f first stop = intern_joined w f 0 0 0 0 first stop

(* Apply a value that will not reduce to stack slots first to stop-1. *)
let rec mk_apps w v first stop =
  if first >= stop then v
  else if tag w v <> vapp then begin
    if stop - first <= block then intern_args w v first stop
    else mk_apps w (intern_run w v 0 0 0 0 first (first + block)) (first + block) stop
  end
  else if vc w v + stop - first <= block then
    intern_run w (va w v) 0 0 (vb w v) (vc w v) first stop
  else begin
    (* Fill the last block, or begin one that links to v. *)
    let n = vc w v in
    let from = run_start (n + 1) in
    let before = if from = 0 then 0 else if from = n then v else link w v in
    let cut = min stop (first + from + block - n) in
    mk_apps w (intern_run w (va w v) before from (vb w v + from) (n - from) first cut) cut stop
  end

let reserve w n =
  let base = (get_sp w) in
  if base + n > Ints.length w.stack then w.stack <- longer w.stack n;
  set_sp w (base + n);
  base

(* Copy the arguments of an application onto the worker's stack and
   return where they start. The caller restores the stack pointer. *)
let spread w v =
  let n = nargs w v in
  let base = reserve w n in
  let rec copy v n =
    let from = run_start n and at = vb w v in
    for i = from to n - 1 do w.stack.%(base+i) <- Ints.get w.spine (at+i) done;
    if from > 0 then copy (link w v) from in
  if n > 0 then copy v n;
  base

let mk_app w f x =
  let base = reserve w 1 in
  w.stack.%(base) <- x;
  let r = mk_apps w f base (base+1) in
  set_sp w (base); r

(* The frame of a term is a run of the worker's stack that ends at [top]:
   variable [i] is one read, at [top - 1 - i]. It holds a value for every
   variable the term reads. Nothing reads the slots of the others, so
   they may hold anything. The arguments of a call are the frame of what is
   called, a binder is opened by writing one slot, and everything
   remembered about an open term is kept by the values it reads. *)
let[@inline] var w top i = Ints.get w.stack (top - 1 - i)

(* What the term reads with support [m], hashed where it is. *)
let hash_far w t top h =
  Far_reads.fold (fun h i -> roll h (var w top i)) h (far_reads w t)

let holds_far w t top xs at =
  Far_reads.for_all_from at (fun at i -> Ints.get xs at = var w top i) (far_reads w t)

(* The variables of a support mask below [far], as a set to take from. *)
let[@inline] low_set ~near m = Int64.of_int (if near then m else m land (far - 1))
let[@inline] rest_of set = Int64.logand set (Int64.pred set)
let[@inline] none set = Int64.equal set 0L

(* What the term with support [m] reads in the frame at [top]: hashed,
   compared with a run of [xs], and copied to one. [near] says that the
   mask is all there is. It is a constant wherever these are inlined, so
   the usual paths carry nothing of the other case. *)
let[@inline] hash_frame ~near w t m top h =
  let stack = w.stack and h = ref (Int64.of_int h) and set = ref (low_set ~near m) in
  while not (none !set) do
    h := roll64 !h (Ints.get64 stack (top - 1 - ctz !set));
    set := rest_of !set
  done;
  let h = Int64.to_int !h in
  if near || m land far = 0 then h else hash_far w t top h

let[@inline] holds ~near w t m top xs at =
  let stack = w.stack and set = ref (low_set ~near m) and at = ref at and other = ref 0L in
  while not (none !set) do
    other := differ !other (Ints.get64 xs !at) (Ints.get64 stack (top - 1 - ctz !set));
    set := rest_of !set; incr at
  done;
  Int64.equal !other 0L && (near || m land far = 0 || holds_far w t top xs !at)

let[@inline] save ~near w t m top xs at =
  let stack = w.stack and set = ref (low_set ~near m) and at = ref at in
  while not (none !set) do
    Ints.set xs !at (Ints.get stack (top - 1 - ctz !set));
    set := rest_of !set; incr at
  done;
  if not near && m land far <> 0 then
    Far_reads.iter_from !at (fun at i -> Ints.set xs at (var w top i)) (far_reads w t)

(* Where [n] more values go in the spine pool. *)
let room_for_values w n =
  let start = get_nspine w in
  if start + n > Ints.length w.spine then w.spine <- longer w.spine n;
  set_nspine w (start + n);
  start
let any_open w start n =
  let opened = ref false in
  for j = start to start + n - 1 do if is_open w (Ints.get w.spine j) then opened := true done;
  !opened

(* The closure of a term in the frame at [top]. Terms that differ only
   in the numbers of their loose variables have one first copy, which
   reads the same values in the same order and stands for them all. *)
let[@inline] copy_of w t = node w t 5

let rec closure w kind t top sub =
  let m = mask_of w t in
  if m land S.beyond = 0 then closure_of ~near:true w kind t m top sub
  else closure_far w kind t top sub

and closure_far w kind t top sub = closure_of ~near:false w kind t (wide_support w t) top sub

and[@inline always] closure_of ~near w kind t m top sub =
  let c = copy_of w t in
  let tab = w.vtab and vals = w.vals and spine = w.spine in
  let mask = Ints.length tab - 1 in
  let h = mix (kind lor (c lsl 4)) sub (hash_frame ~near w t m top 0) in
  let i = ref (h land mask) and found = ref (-1) in
  while
    let id = Ints.get tab !i - 1 in
    if id < 0 then false
    else begin
      let p = val_width * id in
      if Ints.get vals (p+1) = c && Ints.get vals p land 15 = kind && Ints.get vals (p+3) = sub
         && holds ~near w t m top spine (Ints.get vals (p+2))
      then (found := id; false)
      else (i := (!i + 1) land mask; true)
    end
  do () done;
  if !found >= 0 then !found else begin
    let n = if near then popcount m else reads w t m in
    let start = room_for_values w n in
    save ~near w t m top w.spine start;
    add_value w !i kind c start sub (any_open w start n)
  end

(* The key inference results are kept under: the universe scope, for a
   term that mentions universe parameters, and the mode, since what is
   allowed differs between safe, partial and unsafe declarations. Two
   bits hold the mode, so a scope has 29 of the 31 there are. *)
let scopes = 1 lsl 29
let[@inline] ikey w h = ((if h land 16 <> 0 then w.scope else 0) lsl 2) lor w.mode

(* A placeholder for a variable its scope never mentions. *)
let dummy w =
  let d = Ints.get w.regs 30 in
  if d > 0 then d - 1 else begin
    let d = intern w vdummy 0 0 0 false in
    Ints.set w.regs 30 (d + 1); d
  end

(* Lay out the frame of a closure's term at the top of the stack, with
   room for [room] more variables, and return its top. The caller gives
   the stack back. *)
let enter w v room =
  let t = va w v in
  let range = node w t 0 lsr S.range_shift in
  let top = reserve w (range + room) + range in
  if range > 0 then begin
    let m = support w t and stack = w.stack and spine = w.spine in
    let set = ref (low_set ~near:false m) and at = ref (vb w v) in
    while not (none !set) do
      Ints.set stack (top - 1 - ctz !set) (Ints.get spine !at);
      set := rest_of !set; incr at
    done;
    if m land far <> 0 then
      Far_reads.iter_from !at (fun at i -> Ints.set stack (top - 1 - i) (Ints.get spine at))
        (far_reads w t)
  end;
  top

(* The frame of [t] with room for more variables: where it is, when it
   ends the stack, else a copy. *)
let extend w t top room =
  if top = get_sp w then (ignore (reserve w room); top)
  else begin
    let range = node w t 0 lsr S.range_shift in
    let copy = reserve w (range + room) + range in
    let close = min range near in
    Ints.blit w.stack (top - close) w.stack (copy - close) close;
    if range > near then
      Far_reads.iter_from 0 (fun _ i -> Ints.set w.stack (copy - 1 - i) (var w top i))
        (ignore (wide_support w t); far_reads w t);
    copy
  end

(* Binders of one kind that follow each other from a term on. *)
let chain w t k =
  let body = if k = S.let_ then 3 else 2 in
  let t = ref t and n = ref 0 in
  while node w !t 0 land 15 = k do t := node w !t body; incr n done;
  !n

(* A local is its type and its rank among the live locals of that
   type. Scopes nest, so the live ranks are exactly 0 to depth - 1.
   Each rank has a distinct value and fits wherever a value id does.
   Opening a binder again reuses its value and everything learnt about
   it, even with unrelated binders in scope. *)
let open_local w ty =
  if ty < 0 || ty >= get_nvals w then fail "invalid local type";
  let size = Ints.length w.depths in
  if ty >= size then w.depths <- longer w.depths (ty + 1 - size);
  let rank = Ints.get w.depths ty in
  let v = intern w vfvar ty rank 0 true in
  if w.nlive = Array.length w.live then w.live <- grow w.live 1 0;
  Ints.set w.depths ty (rank + 1);
  w.live.(w.nlive) <- v; w.nlive <- w.nlive + 1;
  v

let close_to w depth =
  while w.nlive > depth do
    w.nlive <- w.nlive - 1;
    let v = w.live.(w.nlive) in
    Ints.set w.depths (va w v) (vb w v)
  done

let close_local w v =
  if w.nlive = 0 || w.live.(w.nlive - 1) <> v then fail "free variable closed out of order";
  close_to w (w.nlive - 1)

(* Try a comparison within a number of steps: 1 yes, 0 no, -1 when the
   steps ran out, which says nothing. An attempt that is cut short
   leaves only finished facts behind: the tables are written when a
   result is known. Running out of an enclosing attempt's steps ends
   that attempt too. *)
let attempt w steps f =
  let outer = (get_budget w) in
  let mine = if steps < outer then steps else outer in
  let depth = w.nlive and sp = (get_sp w) in
  set_budget w (mine);
  match f () with
  | r ->
      set_budget w (if outer <> unlimited then outer - (mine - get_budget w) else unlimited);
      if r then 1 else 0
  | exception Out_of_budget ->
      close_to w depth;
      set_sp w (sp);
      if outer = unlimited then (set_budget w (unlimited); -1)
      else begin
        set_budget w (outer - mine);
        if (get_budget w) <= 0 then raise_notrace Out_of_budget else -1
      end

(* A theorem's proof, decoded into the session's arena if need be. *)
let proof w p = S.proof w.store w.arena p

(* A projection of a constructor application is its field, or -1. *)
let field w s i v =
  if tag w v <> vapp then -1 else
  let h = va w v in
  if tag w h <> vconst then -1 else
  match w.store.decls.(va w h).kind with
  | S.Ctor k when k.parent = s && vc w v = k.params + k.fields && i < k.fields ->
      arg w v (k.params + i)
  | _ -> -1
let proj w s i v =
  (* A legacy recursor inspects a proof as written. A projection of a
     constructor proof is still a projection until reduction is requested. *)
  let r = if w.renovated then field w s i v else -1 in
  if r >= 0 then r else intern w vproj s i v (is_open w v)

(* Two terms, each in its frame, that are the same term once
   every free variable is replaced by its value. Nothing is evaluated.
   The same type written at two binder depths is such a pair: its
   indices are shifted and its frames are laid out differently,
   so the two closures are different values that only a comparison
   level by level, under a fresh variable each, would find equal.
   False says nothing; `room` bounds the walk. *)
let rec alike w room t e ts s f ss depth =
  decr room;
  !room >= 0 && begin
    let h = node w t 0 and g = node w s 0 in
    let k = h land 15 in
    let l = g land 15 in
    if k <> l then
      if k = S.bound then captured w room depth t e s ss
      else if l = S.bound then captured w room depth s f t ts
      else false
    else begin
      if k = S.bound then begin
        let i = node w t 1 and j = node w s 1 in
        if i < depth || j < depth then i = j
        else begin
          let x = var w e (i - depth) in
          x = var w f (j - depth) && tag w x <> vdummy
        end
      end
      else if t = s && h lsr S.range_shift <= depth && (h land 16 = 0 || ts = ss) then true
      else if k = S.app then
        alike w room (node w t 1) e ts (node w s 1) f ss depth
        && alike w room (node w t 2) e ts (node w s 2) f ss depth
      else if k = S.lam || k = S.pi then
        alike w room (node w t 1) e ts (node w s 1) f ss depth
        && alike w room (node w t 2) e ts (node w s 2) f ss (depth + 1)
      else if k = S.const then
        node w t 1 = node w s 1 && sub_list w (node w t 2) ts = sub_list w (node w s 2) ss
      else if k = S.sort then sub_level w (node w t 1) ts = sub_level w (node w s 1) ss
      else if k = S.let_ then
        alike w room (node w t 1) e ts (node w s 1) f ss depth
        && alike w room (node w t 2) e ts (node w s 2) f ss depth
        && alike w room (node w t 3) e ts (node w s 3) f ss (depth + 1)
      else if k = S.proj then
        node w t 1 = node w s 1 && node w t 2 = node w s 2
        && alike w room (node w t 3) e ts (node w s 3) f ss depth
      else false
    end
  end

(* After substitution, a captured function may be written out as a
   constant or a closed binder on the other side. A closed term reads
   no enclosing binders, so we can compare it starting at depth zero. *)
and captured w room depth loose env term sub =
  let index = node w loose 1 and h = node w term 0 in
  index >= depth && h lsr S.range_shift = 0 && begin
    let v = var w env (index - depth) and k = h land 15 in
    if k = S.const then
      tag w v = vconst && va w v = node w term 1 && vb w v = sub_list w (node w term 2) sub
    else ((k = S.lam && tag w v = vlam) || (k = S.pi && tag w v = vpi)) && begin
      let base = get_sp w in
      let r = alike w room (va w v) (enter w v 0) (vc w v) term 0 sub 0 in
      set_sp w base; r
    end
  end

(* The same for two closures of one kind. *)
let alike_closures w room a b =
  let base = get_sp w in
  let x = enter w a 0 in
  let y = enter w b 0 in
  let r = alike w room (va w a) x (vc w a) (va w b) y (vc w b) 0 in
  set_sp w base; r

(* The stack slots in use from which beta calls are tracked, see eval_body. *)
let deep = 1 lsl 14

(* What the head [h] of a term says about evaluating it. A closed term
   needs no frame. One without universe parameters needs no substitution:
   drop it with a mask, not a branch, which mispredicted on a twelfth of
   all evaluations' mispredictions. *)
let[@inline] is_closed h = h lsr S.range_shift = 0
let[@inline] sub_for h sub = sub land (- ((h lsr 4) land 1))

(* The value of a term in the frame that ends at [top]. *)
let rec eval w t top sub =
  let h = node w t 0 in
  if h land 15 = S.bound then var w top (node w t 1)
  else if is_closed h then eval_closed w t (h land 15) (sub_for h sub)
  else eval_open w t (h land 15) top (sub_for h sub)

and eval_open w t k top sub =
  count w evals;
  if k = S.lam then closure w vlam t top sub
  else if k = S.pi then closure w vpi t top sub
  else begin
    let m = mask_of w t in
    if m land S.beyond <> 0 || popcount m > Frame_cache.most then eval_large w t k top sub
    else begin
      let c = copy_of w t and cache = w.evaluated in
      let p = Frame_cache.slot cache (hash_frame ~near:true w t m top (roll (roll 0 c) sub)) in
      let slots = cache.slots in
      if Ints.get slots p = c && Ints.get slots (p+1) = sub && holds ~near:true w t m top slots (p+2)
      then Ints.get slots (p + Frame_cache.result)
      else begin
        let r = compute w t k top sub in
        Ints.set slots p c; Ints.set slots (p+1) sub;
        save ~near:true w t m top slots (p+2);
        Ints.set slots (p + Frame_cache.result) r; r
      end
    end
  end

(* A closed term has one value in a session, for each substitution. A
   table indexed by the low bits of both answers for the ones met lately,
   constants and closures included. By the term alone, one constant at
   changing universe levels would keep putting itself out. Applications
   are kept exactly behind it. *)
and eval_closed w t k sub =
  count w evals;
  let front = w.front and p = 3 * ((t lxor (sub * 0x9E3779B1)) land front_mask) in
  if Ints.get front p = t && Ints.get front (p+1) = sub then Ints.get front (p+2)
  else begin
    let r =
      if k = S.app || k = S.let_ || k = S.proj then begin
        let r = Int_table.find w.closed t sub 0 in
        if r >= 0 then r else begin
          let r = compute w t k (get_sp w) sub in
          Int_table.add w.closed t sub 0 r; r
        end
      end
      else if k = S.lam then closure w vlam t 0 sub
      else if k = S.pi then closure w vpi t 0 sub
      else if k = S.const then mk_const w (node w t 1) (sub_list w (node w t 2) sub)
      else if k = S.sort then mk_sort w (sub_level w (node w t 1) sub)
      else if k = S.nat then of_z w (S.nat_at w.store w.arena (node w t 1))
      else if k = S.str then of_string w (S.str_at w.store w.arena (node w t 1))
      else of_bytes w (S.str_at w.store w.arena (node w t 1)) in
    Ints.set front p t; Ints.set front (p+1) sub; Ints.set front (p+2) r; r
  end

(* A term that reads more values than an entry of the cache holds has a
   closure of its own, which remembers its value. *)
and eval_large w t k top sub =
  count w frames;
  let v = closure w vvalue t top sub in
  let m = Ints.get w.vals (val_width*v+core_memo) in
  if m >= 0 then m else begin
    let r = compute w t k top sub in
    Ints.set w.vals (val_width*v+core_memo) r; r
  end

(* An application, let or projection, evaluated. *)
and compute w t k top sub =
  count w eval_misses;
  if k = S.app then begin
    (* The store keeps the spine length, so one walk evaluates the
       arguments and ends at the head. *)
    let n = node w t 3 in
    let base = reserve w n in
    let u = ref t in
    for i = n - 1 downto 0 do
      (* A variable, the commonest argument, takes no call. *)
      let a = node w !u 2 in
      let h = node w a 0 in
      let x =
        if h land 15 = S.bound then var w top (node w a 1)
        else if is_closed h then eval_closed w a (h land 15) (sub_for h sub)
        else eval_open w a (h land 15) top (sub_for h sub) in
      Ints.set w.stack (base+i) x; u := node w !u 1
    done;
    let f = eval w !u top sub in
    let r = if tag w f = vconst && n <= block then intern_args w f base (base + n)
      else apply_from w f base (base + n) in
    set_sp w base; r
  end
  else if k = S.proj then proj w (node w t 1) (node w t 2) (eval w (node w t 3) top sub)
  else begin
    let base = get_sp w and n = chain w t S.let_ in
    let top = extend w t top n in
    let t = ref t in
    for i = top to top + n - 1 do
      let x = eval w (node w !t 2) i sub in
      Ints.set w.stack i x; t := node w !t 3
    done;
    let r = eval w !t (top + n) sub in
    set_sp w base; r
  end

and apply w f x =
  let base = reserve w 1 in
  w.stack.%(base) <- x;
  let r = apply_from w f base (base+1) in
  set_sp w (base); r

(* Apply to the arguments in stack slots first to stop-1. A run of
   lambdas takes its arguments with no closure in between. When the
   function holds no values the arguments are its body's frame where
   they are. Otherwise the frame is what it holds, then the arguments. *)
and apply_from w f first stop =
  if first >= stop then f
  else if tag w f <> vlam then mk_apps w f first stop
  else begin
    tick w;
    let sub = vc w f in
    let body = ref (node w (va w f) 2) and i = ref (first + 1) in
    while !i < stop && node w !body 0 land 15 = S.lam do body := node w !body 2; incr i done;
    let r =
      if node w (va w f) 0 lsr S.range_shift = 0 then eval_body w !body !i sub
      else begin
        let base = get_sp w and n = !i - first in
        let top = enter w f n in
        Ints.blit w.stack first w.stack top n;
        let r = eval_body w !body (top + n) sub in
        set_sp w base; r
      end in
    apply_from w r !i stop
  end

(* Once the stack is [deep], a beta call is remembered by the closure of
   its body while it is open. Meeting one again before it ends means a
   cycle, even if its frame has moved. This can happen in a declaration
   using an earlier, rejected inductive type. The threshold only starts
   tracking calls. It never limits a reduction. A cycle passes any
   threshold, long before the native stack is used up; tracking from the
   first block on cost ordinary deep proofs a third of their time. *)
and eval_body w t top sub =
  if top < deep then eval w t top sub else begin
    let key = closure w vvalue t top sub in
    if Ids.mem w.active key then begin
      if get_budget w <> unlimited then raise_notrace Out_of_budget;
      fail "cyclic beta reduction"
    end;
    Ids.add w.active key ();
    match eval w t top sub with
    | r -> Ids.remove w.active key; r
    | exception exn -> Ids.remove w.active key; raise exn
  end

(* Apply a function to the arguments of an application. *)
let apply_spine w f v =
  let base = spread w v in
  let r = apply_from w f base (get_sp w) in
  set_sp w (base); r

(* A whole term of a declaration: its type, value or rule. A variable is
   read from the frame without a test, so what has no frame must have no
   loose variable. That cannot be left to the declaration's own check,
   which another worker may not have begun. *)
let eval_root w t sub =
  if node w t 0 lsr S.range_shift <> 0 then fail "loose bound variable";
  eval w t 0 sub

let const_type w n ls = eval_root w w.store.decls.(n).ty (sub_of w n ls)

(* Constructor forms of literals. *)
let nat_ctor w v =
  let n = to_z w v in
  if Z.sign n = 0 then known w w.store.known.nat_zero "Nat.zero"
  else mk_app w (known w w.store.known.nat_succ "Nat.succ") (of_z w (Z.pred n))

let str_ctor w v =
  let k = w.store.known in
  let s = Dynarray.get w.strs (va w v) in
  let zero = cons w 0 0 in
  let char = known w k.char "Char" in
  let level_const n what = if n < 0 then fail "%s is not declared" what else mk_const w n zero in
  let cons_ = mk_app w (level_const k.list_cons "List.cons") char in
  let of_nat = known w k.char_of_nat "Char.ofNat" in
  let rec chars i acc =
    if i = String.length s then acc else
    let u = String.get_utf_8_uchar s i in
    if not (Uchar.utf_decode_is_valid u) then fail "invalid UTF-8";
    chars (i + Uchar.utf_decode_length u)
      (mk_app w of_nat (of_z w (Z.of_int (Uchar.to_int (Uchar.utf_decode_uchar u)))) :: acc) in
  let nil = mk_app w (level_const k.list_nil "List.nil") char in
  let xs = List.fold_left (fun xs x -> mk_app w (mk_app w cons_ x) xs) nil (chars 0 []) in
  mk_app w (known w k.string_of_list "String.ofList") xs

(* The first field of a literal of Lean 4.38, or -1: of a string its
   UTF-8 encoding, of a byte array the array of its bytes. The second
   field of a string, a proof, does not reduce. *)
let literal_field w s i x =
  let k = w.store.known in
  if i <> 0 then -1
  else if tag w x = vstr then
    (if s = k.string then of_bytes w (Dynarray.get w.strs (va w x)) else -1)
  else if s = k.byte_array then begin
    let byte = known w k.uint8 "UInt8" and of_nat = known w k.uint8_of_nat "UInt8.ofNat" in
    let zero = cons w 0 0 in
    let at c what = if c < 0 then fail "%s is not declared" what else mk_app w (mk_const w c zero) byte in
    let cons_ = at k.list_cons "List.cons" in
    let bytes = Dynarray.get w.strs (va w x) in
    let xs = ref (at k.list_nil "List.nil") in
    for j = String.length bytes - 1 downto 0 do
      let b = mk_app w of_nat (of_z w (Z.of_int (Char.code bytes.[j]))) in
      xs := mk_app w (mk_app w cons_ b) !xs
    done;
    mk_app w (at k.array_mk "Array.mk") !xs
  end else -1

(* Whether an inductive type is known here only as an axiom. *)
let[@inline] abstract w (d : S.decl) =
  d.line = w.abstract && (w.hidden <- true; true)

(* Whether the elements of an inductive type are their constructor
   applied to their projections. *)
let structure_like w n =
  n >= 0 && begin
    let d = w.store.decls.(n) in
    match d.kind with
    | S.Induct { ctors; recursive; indices; features; _ } ->
        Edition.eta features ~constructors:(Array.length ctors) ~indices ~recursive && not (abstract w d)
    | _ -> false
  end

let pi_dom w p =
  let base = get_sp w in
  let r = eval w (node w (va w p) 1) (enter w p 0) (vc w p) in
  set_sp w base; r

let rec whnf_core w v0 =
  let t = tag w v0 in
  if t <> vapp && t <> vproj then v0 else
  let m = Ints.get w.vals (val_width*v0+core_memo) in
  if m >= 0 then m else begin
    let v = ref v0 and more = ref true in
    while !more do
      let r = core_step w !v in
      if r < 0 then more := false
      else begin
        v := r;
        let t = tag w r in
        if t <> vapp && t <> vproj then more := false
        else if Ints.get w.vals (val_width*r+core_memo) >= 0 then begin v := Ints.get w.vals (val_width*r+core_memo); more := false end
      end
    done;
    Ints.set w.vals (val_width*v0+core_memo) !v; !v
  end

and reduce_proj w p = field_of w (va w p) (vb w p) (vc w p)

(* A field of a structure, or -1. On the way to the constructor stands,
   as a rule, an instance: a definition that applies the constructor. Of
   that only the field is evaluated, and not the others beside it. *)
and field_of w s i v =
  let t = tag w v in
  if t <> vapp && t <> vconst || Ints.get w.vals (val_width*v+whnf_memo) >= 0
  then field_of_whnf w s i (whnf w v) else
  let c = whnf_core w v in
  let h = head w c in
  if tag w h <> vconst || rank w c < 0 || nat_op w c <> S.NotArithmetic
  then field_of_whnf w s i (whnf w c) else
  let n = va w h in
  match w.store.shapes.(n) with
  | Some (S.Maker m) when m.parent = s && m.arity = nargs w c && i < Array.length m.fields ->
      tick w;
      let base = spread w c in
      let r = eval w m.fields.(i) (get_sp w) (sub_of w n (vb w h)) in
      set_sp w base; r
  | _ ->
      let r = unfold w c in
      if r < 0 then -1 else field_of w s i r

and field_of_whnf w s i x =
  let t = tag w x in
  if t = vbytes || (t = vstr && w.renovated) then literal_field w s i x else
  field w s i (if t = vstr then whnf w (str_ctor w x) else x)

and core_step w v =
  if tag w v = vproj then reduce_proj w v else
  let h = va w v in
  let t = tag w h in
  if t = vproj then begin
    let r = reduce_proj w h in
    if r < 0 then -1 else apply_spine w r v
  end else if t = vconst then begin
    match w.store.decls.(va w h).kind with
    | S.Rec r -> reduce_rec w v h r.params r.indices r.prefix r.k r.rules r.major
    | S.Quot q when q >= 2 ->
        let pos = if q = 2 then 5 else 4 in
        if vc w v <= pos then -1 else begin
          let base = spread w v in
          let q = whnf w w.stack.%(base+pos) in
          let qh = head w q in
          let r =
            if tag w q = vapp && vc w q = 3 && tag w qh = vconst
               && w.store.decls.(va w qh).kind = S.Quot 1
            then apply_from w (apply w w.stack.%(base+3) (arg w q 2)) (base+pos+1) (get_sp w)
            else -1 in
          set_sp w (base); r
        end
    | _ -> -1
  end else -1

(* A recursor without rules, as of an empty type, names no type here. *)
and eliminates w n =
  n >= 0 && match w.store.decls.(n).kind with
  | S.Induct k -> Edition.eliminates k.features
  | _ -> false

and reduce_rec w v h params indices prefix k rules major_ind =
  let pos = prefix + indices in
  if vc w v <= pos || (w.renovated && not (eliminates w major_ind)) then -1 else begin
    tick w;
    let base = spread w v in
    let stop = (get_sp w) in
    (* The rule's right-hand side takes the parameters, motives and
       minor premises, then the fields, then what follows the major. *)
    let fire i field =
      let r = rules.(i) in
      let rhs = eval_root w r.S.rhs (sub_of w (va w h) (vb w h)) in
      let n = prefix + r.fields + (stop - base - pos - 1) in
      let start = reserve w n in
      Ints.blit w.stack base w.stack start prefix;
      for j = 0 to r.fields - 1 do w.stack.%(start+prefix+j) <- field j done;
      Ints.blit w.stack (base+pos+1) w.stack (start+prefix+r.fields) (stop - base - pos - 1);
      apply_from w rhs start (start+n) in
    let result = with_rule w (va w h) params indices k rules major_ind w.stack.%(base+pos) fire in
    set_sp w (base); result
  end

(* The rule of a recursor that fires on a major premise: [fire i field]
   with the rule's index and its fields, or -1 when none does. *)
and with_rule w recursor params indices k rules major_ind major fire =
  let rule_of m =
    let mh = head w m in
    if tag w mh <> vconst then -1 else begin
      let c = va w mh and found = ref (-1) in
      for i = 0 to Array.length rules - 1 do
        if rules.(i).S.ctor = c && nargs w m >= rules.(i).fields then found := i
      done;
      !found
    end in
  let fields_of m i = let skip = nargs w m - rules.(i).S.fields in fun j -> arg w m (skip + j) in
  let i = rule_of major in
  if i >= 0 then fire i (fields_of major i) else
  (* A structure is its constructor applied to its projections,
     even when evaluating it would not expose the constructor. *)
  let eta =
    Array.length rules = 1 && indices = 0 && structure_like w major_ind && begin
      let ty = whnf w (type_of w major) in
      let th = head w ty in
      tag w th = vconst && va w th = major_ind
      && (Array.length w.store.decls.(recursor).params > Array.length w.store.decls.(major_ind).params
          || not (is_prop w ty))
    end in
  if eta then fire 0 (fun j -> proj w major_ind j major) else
  (* K: a proof of an indexed proposition with one constructor
     without fields is that constructor when the indices agree. *)
  let by_k =
    k && Array.length rules = 1 && rules.(0).fields = 0 && begin
      let ty = whnf w (type_of w major) in
      let th = head w ty in
      tag w th = vconst && begin
        let n = min params (nargs w ty) in
        let at = reserve w n in
        for i = 0 to n - 1 do w.stack.%(at+i) <- arg w ty i done;
        let intro = mk_apps w (mk_const w rules.(0).ctor (vb w th)) at (at+n) in
        set_sp w (at);
        defeq w (type_of w intro) ty
      end
    end in
  if by_k then fire 0 (fun _ -> 0) else begin
    (* A proof is not evaluated (Lean 4.37): a recursion on a theorem
       and one on a variable must stay equal, as the two proofs are. *)
    let m = if is_prop w (type_of w major) then major else whnf w major in
    let m = match tag w m with
      | t when t = vnat || t = vbig -> nat_ctor w m
      | t when t = vstr && not w.renovated -> whnf w (str_ctor w m)
      | _ -> m in
    let i = rule_of m in
    if i >= 0 then fire i (fields_of m i) else -1
  end

(* A casesOn applied to enough arguments, its major premise a
   constructor: the picked minor premise applied to the fields and the
   arguments after, which is what unfolding gives (see S.cases_of)
   without the recursor's application, its rule or the closures of the
   minor premises it does not pick. *)
and cases w v (c : S.cases) =
  match w.store.decls.(c.recursor).kind with
  | S.Rec r when nargs w v >= c.arity ->
      let base = spread w v in
      let stop = get_sp w in
      let major = r.params + 1 + r.indices in
      let fire i field =
        let nf = r.rules.(i).S.fields and rest = stop - base - c.arity in
        let start = reserve w (nf + rest) in
        for j = 0 to nf - 1 do w.stack.%(start+j) <- field j done;
        Ints.blit w.stack (base + c.arity) w.stack (start + nf) rest;
        apply_from w w.stack.%(base + major + 1 + i) start (start + nf + rest) in
      let result = with_rule w c.recursor r.params r.indices r.k r.rules r.major w.stack.%(base + major) fire in
      set_sp w base; result
  | _ -> -1

(* A projection function applied to enough arguments. From 4.38 on, the
   field at once if it can be had; before, two projections are compared as
   they are, see [projected]. *)
and getter w v arity s i from =
  if nargs w v < arity then -1 else begin
    let x = arg w v from in
    let r = if w.renovated then field_of w s i x else -1 in
    let r = if r >= 0 then r else proj w s i x in
    if nargs w v = arity then r else begin
      let base = spread w v in
      let r = apply_from w r (base + arity) (get_sp w) in
      set_sp w base; r
    end
  end

(* A matcher applied to enough arguments: its casesOn's major premise
   evaluated, and of the minor premises only the one picked. *)
and matcher w v n (m : S.matcher) =
  match w.store.cases.(m.cases_on) with
  | Some c when nargs w v >= m.arity -> begin
      match w.store.decls.(c.recursor).kind with
      | S.Rec r ->
          let base = spread w v in
          let stop = get_sp w in
          let sub = sub_of w n (vb w (head w v)) in
          let at t = eval w t (base + m.arity) sub in
          let major = r.params + 1 + r.indices in
          let fire i field =
            let nf = r.rules.(i).S.fields and extra = Array.length m.args - c.arity
            and rest = stop - base - m.arity in
            let minor = at m.args.(major + 1 + i) in
            let start = reserve w (nf + extra + rest) in
            for j = 0 to nf - 1 do let x = field j in w.stack.%(start+j) <- x done;
            for j = 0 to extra - 1 do
              let x = at m.args.(c.arity + j) in w.stack.%(start+nf+j) <- x done;
            Ints.blit w.stack (base + m.arity) w.stack (start + nf + extra) rest;
            apply_from w minor start (start + nf + extra + rest) in
          let result =
            with_rule w c.recursor r.params r.indices r.k r.rules r.major (at m.args.(major)) fire in
          set_sp w base; result
      | _ -> -1
    end
  | _ -> -1

and whnf w v0 =
  let t = tag w v0 in
  if t <> vapp && t <> vproj && t <> vconst then v0 else
  let m = Ints.get w.vals (val_width*v0+whnf_memo) in
  if m >= 0 then m else begin
    count w reductions;
    let v = ref v0 and more = ref true in
    while !more do
      let c = whnf_core w !v in
      let t = tag w c in
      if t <> vapp && t <> vconst then begin v := c; more := false end
      else if c <> !v && Ints.get w.vals (val_width*c+whnf_memo) >= 0 then begin v := Ints.get w.vals (val_width*c+whnf_memo); more := false end
      else begin
        let r = reduce_nat w c (nat_op w c) in
        let r = if r >= 0 then r else unfold w c in
        if r < 0 then begin v := c; more := false end else v := r
      end
    done;
    Ints.set w.vals (val_width*v0+whnf_memo) !v; !v
  end

(* Native arithmetic on literals. Primitive.check has compared the
   definitions with the pinned ones before any of this is trusted. *)
and nat_op w v =
  if tag w v <> vapp || tag w (va w v) <> vconst then S.NotArithmetic else
  match Array.unsafe_get w.store.ops (va w (va w v)) with
  | S.Successor when vc w v = 1 -> S.Successor
  | (S.Binary _ | S.Byte_at) as op when vc w v = 2 -> op
  | S.Byte_count when vc w v = 1 -> S.Byte_count
  | _ -> S.NotArithmetic

(* The numeral a value comes to, or -1. The constant Nat.zero is the
   numeral 0. Every operand of native arithmetic is read here, so that no
   operation can take the two for different numbers, and none is left to
   count up to the other operand by its definition. *)
and numeral w v =
  let x = whnf w v in
  if is_lit w x then x
  else if tag w x = vconst && va w x = w.store.known.nat_zero then of_z w Z.zero
  else -1

and reduce_nat w v = function
  | S.NotArithmetic -> -1
  | S.Successor ->
      let x = numeral w (arg w v 0) in
      if x >= 0 then of_z w (Kernel_nat.succ (to_z w x)) else -1
  | S.Byte_count ->
      let x = whnf w (arg w v 0) in
      if tag w x <> vbytes then -1 else
      of_z w (Z.of_int (String.length (Dynarray.get w.strs (va w x))))
  | S.Byte_at ->
      let x = whnf w (arg w v 0) in
      if tag w x <> vbytes then -1 else
      let y = numeral w (arg w v 1) in
      if y < 0 then -1 else
      let bytes = Dynarray.get w.strs (va w x) and i = to_z w y in
      of_z w (if Z.lt i (Z.of_int (String.length bytes)) then Z.of_int (Char.code bytes.[Z.to_int i]) else Z.zero)
  | S.Binary op ->
      let x = numeral w (arg w v 0) in
      if x < 0 then -1 else
      let y = numeral w (arg w v 1) in
      if y < 0 then -1 else
      match op with
      | Primitive.Number f -> of_z w (f (to_z w x) (to_z w y))
      | Predicate f ->
          let k = w.store.known in
          if f (to_z w x) (to_z w y) then known w k.bool_true "Bool.true"
          else known w k.bool_false "Bool.false"

(* The definition a value's head would unfold to, or -1 with no rank. *)
and rank w v =
  let h = head w v in
  if tag w h <> vconst then -1 else
  match w.store.decls.(va w h).kind with
  | S.Defn d -> d.rank
  | S.Thm _ when not w.renovated -> 0   (* a theorem is opaque from 4.38 *)
  | _ -> -1

and unfold w v =
  let h = head w v in
  if tag w h <> vconst then -1 else
  let n = va w h in
  let kind = w.store.decls.(n).kind in
  match kind with
  | S.Thm _ when w.renovated -> -1
  | S.Defn _ | S.Thm _ -> begin
    let m = Ints.get w.vals (val_width*v+unfold_memo) in
    if m >= 0 then m else begin
      tick w; count w unfoldings;
      let r = if tag w v <> vapp then -1 else match w.store.cases.(n) with
        | Some c -> cases w v c
        | None -> match w.store.matchers.(n) with
          | Some m -> matcher w v n m
          | None -> match w.store.shapes.(n) with
            | Some (S.Getter g) -> getter w v g.arity g.parent g.index g.from
            | _ -> -1 in
      let r = if r >= 0 then r else begin
        let body = match kind with S.Defn d -> d.value | S.Thm p -> proof w p | _ -> assert false in
        let f = eval_root w body (sub_of w n (vb w h)) in
        if tag w v = vapp then apply_spine w f v else f
      end in
      Ints.set w.vals (val_width*v+unfold_memo) r; r
    end
  end
  | _ -> -1

and ensure_pi w ty =
  let p = whnf w ty in
  let t = tag w p in
  if t = vpi || t = vpit then p else fail "expected a function type"

and ensure_sort w ty =
  let s = whnf w ty in
  if tag w s = vsort then va w s else fail "expected a sort"

and is_prop w ty = level_is_zero w (ensure_sort w (type_of w ty))

(* The codomain of a function type at an argument. The type of a
   lambda has no codomain term: it is the type of the body. *)
and pi_apply w p x =
  let known = if tag w p = vpit then Ints.get w.vals (val_width*p+body_type) else -1 in
  if known >= 0 && node w (node w (va w p) 2) 0 land 15 <> S.lam then known else
  let base = get_sp w in
  let top = enter w p 1 in
  Ints.set w.stack top x;
  let body = node w (va w p) 2 and sub = vc w p in
  let r =
    if tag w p = vpi then eval w body (top + 1) sub
    else begin
      let known = if sub <> 0 then -1 else type_on_record w body (top + 1) in
      if known >= 0 then known else type_of w (eval w body (top + 1) sub)
    end in
  (* What is left of the run of lambdas has the same body. *)
  if known >= 0 && tag w r = vpit then Ints.set w.vals (val_width*r+body_type) known;
  set_sp w base; r

(* The type inferred for a term in a frame, if it is still remembered. *)
and type_on_record w t top =
  let h = node w t 0 in
  let key = ikey w h in
  if h lsr S.range_shift = 0 then Memo_cache.find w.infers t 0 key
  else begin
    let m = mask_of w t in
    if m land S.beyond <> 0 || popcount m > Frame_cache.most then -1 else begin
      let c = copy_of w t and slots = w.typed.slots in
      let p = Frame_cache.slot w.typed (hash_frame ~near:true w t m top (roll (roll 0 c) key)) in
      if Ints.get slots p = c && Ints.get slots (p+1) = key && holds ~near:true w t m top slots (p+2)
      then Ints.get slots (p + Frame_cache.result) else -1
    end
  end

(* The type of a value that is already known to be well typed. *)
and type_of w v =
  let m = Ints.get w.vals (val_width*v+type_memo) in
  if m >= 0 then m else begin
    let t = tag w v in
    let r =
      if t = vapp then apply_type w (type_of w (va w v)) v 0
      else if t = vfvar then va w v
      else if t = vconst then const_type w (va w v) (vb w v)
      else if t = vlam then begin
        let base = get_sp w in
        let r = closure w vpit (va w v) (enter w v 0) (vc w v) in
        set_sp w base; r
      end
      else if t = vsort then mk_sort w (lsucc w (va w v))
      else if t = vnat || t = vbig then known w w.store.known.nat "Nat"
      else if t = vstr then known w w.store.known.string "String"
      else if t = vbytes then known w w.store.known.byte_array "ByteArray"
      else if t = vproj then proj_type w (va w v) (vb w v) (vc w v) (type_of w (vc w v)) false
      else begin
        let dom = pi_dom w v in
        let u = ensure_sort w (type_of w dom) in
        let x = open_local w dom in
        let l = ensure_sort w (type_of w (pi_apply w v x)) in
        close_local w x;
        mk_sort w (limax w u l)
      end in
    Ints.set w.vals (val_width*v+type_memo) r; r
  end

(* The type of an application from the type of its head: walk the
   function type's Pi chain with the arguments as its frame, evaluating
   only the final codomain. *)
and apply_type w ty v i =
  if i = vc w v then ty else begin
    let p = ensure_pi w ty in
    if tag w p = vpit then apply_type w (pi_apply w p (arg w v i)) v (i+1)
    else begin
      let base = get_sp w in
      let top = enter w p (vc w v - i) in
      Ints.set w.stack top (arg w v i);
      let r = apply_chain w (node w (va w p) 2) (top + 1) (vc w p) v (i+1) in
      set_sp w base; r
    end
  end

and apply_chain w t top sub v i =
  if i = vc w v then eval w t top sub
  else if node w t 0 land 15 = S.pi then begin
    Ints.set w.stack top (arg w v i);
    apply_chain w (node w t 2) (top + 1) sub v (i+1)
  end else apply_type w (eval w t top sub) v i

and proj_type w s i x tx check =
  let ty = whnf w tx in
  let h = head w ty in
  let bad () = fail "invalid projection %s.%d" (if s < 0 then "?" else w.store.decls.(s).name) i in
  if s < 0 || tag w h <> vconst || va w h <> s then bad ();
  let d = w.store.decls.(s) in
  match d.kind with
  | S.Induct { ctors = [|c|]; params; indices; features; _ }
    when nargs w ty = params + indices && not (abstract w d)
      && (match features with Declared f -> f.projections | Reflexive _ -> true) ->
      (match w.store.decls.(c).kind with
       | S.Ctor k when i >= 0 && i < k.fields -> ()
       | _ -> bad ());
      (* From 4.38 the type's declaration has settled this. *)
      let prop = check && not w.renovated && is_prop w ty in
      let cty = ref (const_type w c (vb w h)) in
      for j = 0 to params - 1 do cty := pi_apply w (ensure_pi w !cty) (arg w ty j) done;
      for j = 0 to i - 1 do
        let p = ensure_pi w !cty in
        if prop && depends w p && not (is_prop w (pi_dom w p)) then
          fail "data projection out of Prop";
        cty := pi_apply w p (proj w s j x)
      done;
      let dom = pi_dom w (ensure_pi w !cty) in
      if prop && not (is_prop w dom) then fail "data projection out of Prop";
      dom
  | _ -> bad ()

(* Does the codomain mention its argument? *)
and depends w p = tag w p <> vpi || node w (node w (va w p) 2) 4 land 1 <> 0

and defeq w a b =
  a = b || begin
    count w comparisons;
    let lo = min a b and hi = max a b in
    (* What was found unequal may be found equal eagerly. *)
    let slot = if w.eager then 3 else 0 in
    let m = Int_table.find w.equal lo hi slot in
    if m >= 0 then m = 1 else begin
      tick w; count w comparison_misses;
      if tracing then begin
        let d v =
          let h = head w v and n = if tag w v = vapp then vc w v else 0 in
          if tag w h = vconst then Printf.sprintf "%s/%d" w.store.decls.(va w h).name n
          else [|"Sort";"Nat";"NatBig";"Str";"Lam";"Pi";"PiTyped";"Const";"FVar";"Proj";"App";"Dummy";"Bytes"|].(tag w v) in
        let x = d a and y = d b in
        let x,y = if x <= y then x,y else y,x in
        Printf.eprintf "DQ %s = %s %d %d\n" x y (min a b) (max a b)
      end;
      let r = defeq_core w a b in
      Int_table.add w.equal lo hi slot (if r then 1 else 0);
      r
    end
  end

(* 1 yes, 0 no, -1 undecided. *)
and quick w a b =
  let s = tag w a and t = tag w b in
  if s = t && (s = vlam || s = vpi)
     && alike_closures w (ref 256) a b then 1
  else if s = vlam && t = vlam then (if binding w a b then 1 else 0)
  else if (s = vpi || s = vpit) && (t = vpi || t = vpit) then (if binding w a b then 1 else 0)
  else if s = vsort && t = vsort then (if level_eq w (va w a) (va w b) then 1 else 0)
  else if (s = vnat || s = vbig || s = vstr || s = vbytes)
       && (t = vnat || t = vbig || t = vstr || t = vbytes) then 0
  else -1

and instantiate w f x = if tag w f = vlam then apply w f x else pi_apply w f x

(* Two lambdas, or two function types: domains, then bodies at a shared
   free variable. While both bodies are binders of the same kind the two
   closures are walked as terms and frames, and a value is made
   only for the bodies the walk stops at. A binder neither body reads
   needs no variable. *)
and binding w a b =
  let depth = w.nlive in
  let lam = tag w a = vlam in
  let kind = if lam then S.lam else S.pi in
  let t = ref a and s = ref b and result = ref (-1) in
  while !result < 0 do
    if tag w !t = vpit || tag w !s = vpit then begin
      let dt = pi_dom w !t and ds = pi_dom w !s in
      if dt <> ds && not (defeq w dt ds) then result := 0
      else begin
        let x = open_local w ds in
        t := instantiate w !t x; s := instantiate w !s x
      end
    end else begin
      let tt = ref (va w !t) and tsub = vc w !t in
      let st = ref (va w !s) and ssub = vc w !s in
      let base = get_sp w and room = min (chain w !tt kind) (chain w !st kind) in
      let te = ref (enter w !t room) in
      let se = ref (enter w !s room) in
      let walking = ref true in
      while !result < 0 && !walking do
        let dt = eval w (node w !tt 1) !te tsub and ds = eval w (node w !st 1) !se ssub in
        if dt <> ds && not (defeq w dt ds) then result := 0
        else begin
          let tb = node w !tt 2 and sb = node w !st 2 in
          let tr = node w tb 4 land 1 <> 0 and sr = node w sb 4 land 1 <> 0 in
          let x = if tr || sr then open_local w ds else dummy w in
          Ints.set w.stack !te x; incr te;
          Ints.set w.stack !se x; incr se;
          if node w tb 0 land 15 = kind && node w sb 0 land 15 = kind then begin tt := tb; st := sb end
          else begin
            t := eval w tb !te tsub; s := eval w sb !se ssub; walking := false
          end
        end
      done;
      set_sp w base
    end;
    if !result < 0 then begin
      let binder v = let g = tag w v in g = vpi || g = vpit in
      let same = if lam then tag w !t = vlam && tag w !s = vlam else binder !t && binder !s in
      if not same then result := (if defeq w !t !s then 1 else 0)
    end
  done;
  close_to w depth;
  !result = 1

and defeq_core w a b =
  let q = quick w a b in
  if q >= 0 then q = 1 else
  let k = w.store.known in
  if k.bool_true >= 0 && tag w b = vconst && va w b = k.bool_true && computes w a
     && whnf w a = b then true else
  (* Try congruence before unfolding a definition or firing a recursor.
     Two copies of the same step closure can otherwise force the entire
     recursion. A failed probe says nothing about the selected branch. *)
  if same_head w a b && begin
    (* Even before 4.38, partial and unsafe definitions need the probe.
       Unfolding equal recursive calls in lockstep may never terminate. *)
    if w.renovated || w.store.decls.(va w (va w a)).safety <> S.safe
    then probe_args w a b else copied_args w a b
  end then true else
  if projected w a b then true else
  let a' = whnf_core w a and b' = whnf_core w b in
  if a' <> a || b' <> b then defeq w a' b' else
  if not (surely_data w a) && is_prop w (type_of w a) then defeq w (type_of w a) (type_of w b) else
  lazy_delta w a b

(* Whether a comparison computes numbers and Booleans in a value: when
   nothing in it is variable, or a proof asks for it by [eagerReduce].
   This is the order of Lean's kernel. The answers do not depend on it,
   but whether they come in time does. *)
and computes w v = w.eager || not (is_open w v)

(* Whether a term is [eagerReduce _ _]. *)
and is_eager w t =
  let k = w.store.known.eager_reduce in
  k >= 0 && node w t 0 land 15 = S.app && node w t 3 = 2 && begin
    let f = node w (node w t 1) 1 in
    node w f 0 land 15 = S.const && node w f 1 = k
  end

(* Compare matching projections before forcing the structures. When
   both constructors are visible Lean compares the selected fields. *)
and projected w x y =
  not w.renovated && tag w x = vproj && tag w y = vproj &&
  va w x = va w y && vb w x = vb w y && begin
    let a = vc w x and b = vc w y in
    let get = field w (va w x) (vb w x) in
    let l = get a and r = get b in
    if l >= 0 && r >= 0 then defeq w l r else defeq w a b
  end

(* Before 4.38, congruence by proof irrelevance can conceal a
   recursor step. Only skip that step for copies of the same arguments.
   A branch written out after substitution can differ in its closure
   and in the applications around it. This walk only compares syntax,
   even under binders. It shares the work budget of [alike]. *)
and copied_args w a b =
  let rec copies room x y =
    x = y || begin
      let k = tag w x in
      k = tag w y &&
      if k = vlam || k = vpi then
        alike_closures w room x y
      else if k = vapp && va w x = va w y && vc w x = vc w y then begin
        decr room;
        !room >= 0 && args room x y (vc w x - 1)
      end else false
    end
  and args room x y i =
    i < 0 || (copies room (arg w x i) (arg w y i) && args room x y (i-1)) in
  args (ref 256) a b (vc w a - 1)

and same_head w a b =
  tag w a = vapp && tag w b = vapp && vc w a = vc w b && begin
    let f = va w a and g = va w b in
    tag w f = vconst && tag w g = vconst && va w f = va w g
    && (match w.store.decls.(va w f).kind with S.Defn _ | S.Rec _ -> true | _ -> false)
    && list_eq w (vb w f) (vb w g)
  end

(* The pair is remembered when the arguments are not found equal. A term
   nested deeper than an attempt's steps last makes it fail again at each
   level. So the more steps a declaration has taken, the more an attempt
   may take: a deep term is then reached after a few, and what they cost
   stays in proportion to the rest. *)
and probe_args w a b =
  let lo = min a b and hi = max a b in
  Int_table.find w.equal lo hi 1 < 0 && begin
    let steps = match w.store.decls.(va w (va w a)).kind with
      | S.Defn { rank; _ } when rank < max_int -> max 16384 ((w.allowance - get_fuel w) / 16)
      | _ -> 1024 in
    attempt w steps (fun () -> same_args w a b) = 1
    || (Int_table.add w.equal lo hi 1 0; false)
  end

(* Whether a value is certainly not a proof, decided without its type:
   a type former or a literal, or an application of a constant whose
   type, past the arguments, is a sort or an application of a constant
   that lives in a sort above Prop. *)
and surely_data w v =
  let t = tag w v in
  t = vsort || t = vpi || t = vpit || t = vnat || t = vbig || t = vstr || t = vbytes
  || ((t = vconst || t = vapp) && begin
    let h = head w v in
    tag w h = vconst && begin
      let ty = strip_pis w w.store.decls.(va w h).ty (nargs w v) in
      ty >= 0 && begin
        let k = node w ty 0 land 15 in
        k = S.sort || begin
          let f = ref ty and n = ref 0 in
          while node w !f 0 land 15 = S.app do incr n; f := node w !f 1 done;
          node w !f 0 land 15 = S.const && node w !f 1 >= 0 && begin
            let s = strip_pis w w.store.decls.(node w !f 1).ty !n in
            s >= 0 && node w s 0 land 15 = S.sort
            && (let l = node w s 1 in l <> 0 && S.level_at w.store w.arena l 0 = S.succ)
          end
        end
      end
    end
  end)

(* The term under n Pi binders, or -1. *)
and strip_pis w ty n =
  let ty = ref ty and n = ref n in
  while !n > 0 && !ty >= 0 do
    if node w !ty 0 land 15 = S.pi then (ty := node w !ty 2; decr n) else ty := -1
  done;
  !ty

and nat_offset w t s =
  let k = w.store.known in
  let zero v = (tag w v = vnat && va w v = 0) || (tag w v = vconst && va w v = k.nat_zero) in
  let pred v =
    let t = tag w v in
    if t = vnat then (if va w v > 0 then of_z w (Z.of_int (va w v - 1)) else -1)
    else if t = vbig then of_z w (Z.pred (to_z w v))
    else if t = vapp && vc w v = 1 && tag w (va w v) = vconst && va w (va w v) = k.nat_succ
    then arg w v 0 else -1 in
  if k.nat_zero < 0 then -1
  else if zero t && zero s then 1
  else begin
    let pt = pred t in
    if pt < 0 then -1 else
    let ps = pred s in
    if ps < 0 then -1 else if defeq w pt ps then 1 else 0
  end

and same_args w a b =
  let n = vc w a and ok = ref true and i = ref 0 in
  let h = va w a in
  (* A shared expected proposition need not make two inferred
     propositions compare equal under legacy conversion. *)
  let mask = if w.renovated && tag w h = vconst then relevant w (va w h) n else -1 in
  while !ok && !i < n do
    if !i >= 30 || mask land (1 lsl !i) <> 0 then ok := defeq w (arg w a !i) (arg w b !i);
    incr i
  done;
  !ok

(* The arguments, of the first 30, that two applications of a constant
   to n arguments must agree on to be equal, as a mask. An argument the
   definition's body never mentions is not one: both sides unfold to the
   same term whatever it is. Nor is a proof of a proposition that
   mentions only arguments that are compared, since equal propositions
   have equal proofs. Agreement on these decides equality. Disagreement
   decides nothing. *)
and relevant w c n =
  let m = Int_table.find w.masks c n 0 in
  if m >= 0 then m else begin
    let k = if n < 30 then n else 30 in
    let mask = ref ((1 lsl k) - 1) in
    let d = w.store.decls.(c) in
    let value = match d.kind with
      | S.Defn { value; _ } when w.store.ops.(c) = S.NotArithmetic -> value
      | S.Thm p -> proof w p
      | _ -> -1 in
    if value >= 0 then begin
      let body = ref value and taken = ref 0 in
      while !taken < k && node w !body 0 land 15 = S.lam do body := node w !body 2; incr taken done;
      let support = mask_of w !body in
      if support land S.beyond = 0 then begin
        let used = ref 0 in
        for j = 0 to !taken - 1 do
          if support land (1 lsl j) <> 0 then used := !used lor (1 lsl (!taken - 1 - j))
        done;
        mask := (!mask land lnot ((1 lsl !taken) - 1)) lor !used
      end
    end;
    let doms = Dynarray.create () in
    let ty = ref d.ty and i = ref 0 in
    while !i < k && node w !ty 0 land 15 = S.pi do
      let dom = node w !ty 1 in
      if !mask land (1 lsl !i) <> 0 && proposition w dom doms then begin
        let support = mask_of w dom in
        let compared = ref (support land S.beyond = 0) in
        for j = 0 to S.near - 1 do
          if support land (1 lsl j) <> 0 && (j >= !i || !mask land (1 lsl (!i - 1 - j)) = 0) then
            compared := false
        done;
        if !compared then mask := !mask land lnot (1 lsl !i)
      end;
      Dynarray.add_last doms dom;
      ty := node w !ty 2; incr i
    done;
    Int_table.add w.masks c n 0 !mask; !mask
  end

(* Whether a term under binders of the given types, innermost last, is
   a proposition, judged by the declared type of its head. *)
and proposition w e doms =
  if node w e 0 land 15 = S.pi then begin
    Dynarray.add_last doms (node w e 1);
    let r = proposition w (node w e 2) doms in
    ignore (Dynarray.pop_last doms); r
  end else begin
    let h = ref e and n = ref 0 in
    while node w !h 0 land 15 = S.app do incr n; h := node w !h 1 done;
    let k = node w !h 0 land 15 in
    let ty =
      if k = S.const then (let c = node w !h 1 in if c < 0 then -1 else w.store.decls.(c).ty)
      else if k = S.bound then begin
        let i = Dynarray.length doms - 1 - node w !h 1 in
        if i >= 0 then Dynarray.get doms i else -1
      end else -1 in
    ty >= 0 && begin
      let s = strip_pis w ty !n in
      s >= 0 && node w s 0 land 15 = S.sort && node w s 1 = 0
    end
  end

(* Unfold the side with the larger definitional height first, and both
   when the heights agree, comparing arguments before unfolding the
   same definition on both sides. *)
and lazy_delta w t s = delta_loop w t s []

(* Keep earlier applications of regular definitions and abbreviations
   with the side that unfolded them. If the opposite side reaches that
   same value, transitivity settles the comparison. A matching head
   alone only justifies comparing arguments (nano-lean and slean). *)
and delta_loop w t s past =
  let o = nat_offset w t s in
  if o >= 0 then o = 1 else
  let dt = rank w t and ds = rank w s in
  let next t s past =
    t = s || (match quick w t s with
      | 1 -> true | 0 -> false | _ -> delta_loop w t s past) in
  let keep right v d past =
    if d > 0 && tag w v = vapp && List.length past < 4 then (right,v) :: past else past in
  let left () = next (whnf_core w (unfold w t)) s (keep false t dt past) in
  let right () = next t (whnf_core w (unfold w s)) (keep true s ds past) in
  (* A wrapper may expose the very same operation. Give it a chance
     before forcing either operand of a closed arithmetic expression. *)
  let ot = not (computes w t) and os = not (computes w s) in
  let bt = if ot then S.NotArithmetic else nat_op w t in
  let bs = if os then S.NotArithmetic else nat_op w s in
  match bt, bs with
  | (S.Binary _ | S.Successor | S.Byte_count | S.Byte_at), S.NotArithmetic when not os && ds >= 0 -> right ()
  | S.NotArithmetic, (S.Binary _ | S.Successor | S.Byte_count | S.Byte_at) when not ot && dt >= 0 -> left ()
  | S.Binary _, S.Binary _ when same_head w t s && probe_args w t s -> true
  | _ ->
      let rt = reduce_nat w t bt in
      if rt >= 0 then defeq w rt s else
      let rs = reduce_nat w s bs in
      if rs >= 0 then defeq w t rs else
      if past <> [] && met_past w t s past then true else
      if dt < 0 && ds < 0 then finish w t s else begin
        if ds < 0 then next (whnf_core w (unfold w t)) s past
        else if dt < 0 then next t (whnf_core w (unfold w s)) past
        else if dt > ds then left ()
        else if ds > dt then right ()
        else if same_head w t s
                && (if dt > 0 && dt < max_int then untried w t s && (same_args w t s || (tried w t s; false))
                    else w.renovated && probe_args w t s)
        then true
        else
          let x = unfold w t and y = unfold w s in
          projected w x y
          || next (whnf_core w x) (whnf_core w y) past
      end

and met_past w t s past =
  List.exists (fun (right,p) ->
    let cur = if right then t else s in
    cur = p ||
    (same_head w cur p && untried w cur p &&
     (attempt w 1024 (fun () -> same_args w cur p) = 1 || (tried w cur p; false)))) past

and untried w t s = Int_table.find w.equal (min t s) (max t s) 1 < 0
and tried w t s = Int_table.add w.equal (min t s) (max t s) 1 0

and finish w t s =
  let a = tag w t and b = tag w s in
  (a = vconst && b = vconst && va w t = va w s && list_eq w (vb w t) (vb w s))
  || (a = vproj && b = vproj && va w t = va w s && vb w t = vb w s && defeq w (vc w t) (vc w s))
  || (a = vapp && b = vapp && vc w t = vc w s && defeq w (va w t) (va w s) && same_args w t s)
  || eta w t s || eta w s t
  || (w.renovated && (eta_recursor w t s || eta_recursor w s t))
  || eta_struct w t s || eta_struct w s t
  || (not w.renovated && ((a = vstr && b <> vstr && defeq w (str_ctor w t) s)
                       || (b = vstr && a <> vstr && defeq w t (str_ctor w s))))
  || unit_like w t s

and eta w t s =
  tag w t = vlam && tag w s <> vlam && begin
    let ts = whnf w (type_of w s) in
    (tag w ts = vpi || tag w ts = vpit) && begin
      let d = pi_dom w ts in
      defeq w (pi_dom w t) d && begin
        let x = open_local w d in
        let r = defeq w (apply w t x) (mk_app w s x) in
        close_local w x; r
      end
    end
  end

and eta_struct w t s =
  let h = head w s in
  tag w h = vconst && match w.store.decls.(va w h).kind with
  | S.Ctor k when nargs w s <= k.params + k.fields && structure_like w k.parent ->
      let ty = type_of w s in
      defeq w (type_of w t) ty && begin
        (* Both sides take variables for the arguments it lacks. *)
        let depth = w.nlive in
        let rec saturate t s ty =
          if nargs w s = k.params + k.fields then begin
            let ok = ref true and i = ref 0 in
            while !ok && !i < k.fields do
              ok := defeq w (proj w k.parent !i t) (arg w s (k.params + !i)); incr i
            done;
            !ok
          end else begin
            let p = ensure_pi w ty in
            let x = open_local w (pi_dom w p) in
            saturate (apply w t x) (mk_app w s x) (pi_apply w p x)
          end in
        let r = saturate t s ty in
        close_to w depth;
        r
      end
  | _ -> false

(* From 4.38 a recursor short of its major premise is applied to
   variables when it computes on any: by K, or by the eta of the major
   premise's type (lean4#12520). *)
and eta_recursor w t s =
  let h = head w s in
  tag w h = vconst && match w.store.decls.(va w h).kind with
  | S.Rec r when nargs w s <= r.prefix + r.indices && Array.length r.rules > 0
                 && (r.k || structure_like w r.major) ->
      let ty = type_of w s in
      defeq w (type_of w t) ty && begin
        let depth = w.nlive in
        let rec saturate t s ty n =
          if n = 0 then begin
            let reduct = core_step w s in
            reduct >= 0 && defeq w t reduct
          end else begin
            let p = ensure_pi w ty in
            let x = open_local w (pi_dom w p) in
            saturate (apply w t x) (mk_app w s x) (pi_apply w p x) (n - 1)
          end in
        let r = saturate t s ty (r.prefix + r.indices + 1 - nargs w s) in
        close_to w depth;
        r
      end
  | _ -> false

(* Whether a type has one element up to conversion (4.38): functions
   into such a type, or a structure with eta whose fields are proofs or
   of such types themselves. *)
and unit_type w ty =
  let m = Int_table.find w.equal ty ty 2 in
  if m >= 0 then m = 1 else begin
    tick w;
    let depth = w.nlive in
    let ty' = whnf w ty in
    let t = tag w ty' in
    let r =
      if t = vpi || t = vpit then
        unit_type w (pi_apply w ty' (open_local w (pi_dom w ty')))
      else begin
        let h = head w ty' in
        tag w h = vconst && structure_like w (va w h) && match w.store.decls.(va w h).kind with
        | S.Induct k ->
            let cty = ref (const_type w k.ctors.(0) (vb w h)) in
            for j = 0 to k.params - 1 do cty := pi_apply w (ensure_pi w !cty) (arg w ty' j) done;
            let rec fields ty =
              let p = whnf w ty in
              if tag w p <> vpi && tag w p <> vpit then true else begin
                let dom = pi_dom w p in
                (is_prop w dom || unit_type w dom) && fields (pi_apply w p (open_local w dom))
              end in
            fields !cty
        | _ -> false
      end in
    close_to w depth;
    Int_table.add w.equal ty ty 2 (if r then 1 else 0); r
  end

and unit_like w t s =
  let ty = type_of w t in
  if w.renovated then unit_type w ty && defeq w ty (type_of w s) else
  let h = head w (whnf w ty) in
  tag w h = vconst && match w.store.decls.(va w h).kind with
  | S.Induct { ctors = [|c|]; recursive = false; indices = 0; _ } ->
      (match w.store.decls.(c).kind with
       | S.Ctor { fields = 0; _ } -> defeq w ty (type_of w s)
       | _ -> false)
  | _ -> false

(* Check a term of the declaration being added in the frame that ends at
   [top], and return its type. *)
let rec infer w t top =
  let h = node w t 0 in
  let k = h land 15 in
  if k = S.bound then type_of w (var w top (node w t 1)) else begin
    let key = ikey w h in
    count w infers;
    if h lsr S.range_shift = 0 then begin
      let p = Memo_cache.slot w.infers t 0 key in
      let r = Memo_cache.find_at w.infers p t 0 key in
      if r >= 0 then r else begin
        let r = infer_node w t k top in
        Memo_cache.add_at w.infers p t 0 key r; r
      end
    end else begin
      let m = mask_of w t in
      if m land S.beyond <> 0 || popcount m > Frame_cache.most then begin
        let v = closure w vtype t top key in
        let r = Ints.get w.vals (val_width*v+type_memo) in
        if r >= 0 then r else begin
          let r = infer_node w t k top in
          Ints.set w.vals (val_width*v+type_memo) r; r
        end
      end else begin
        let c = copy_of w t and slots = w.typed.slots in
        let p = Frame_cache.slot w.typed (hash_frame ~near:true w t m top (roll (roll 0 c) key)) in
        if Ints.get slots p = c && Ints.get slots (p+1) = key && holds ~near:true w t m top slots (p+2)
        then Ints.get slots (p + Frame_cache.result)
        else begin
          let r = infer_node w t k top in
          Ints.set slots p c; Ints.set slots (p+1) key;
          save ~near:true w t m top slots (p+2);
          Ints.set slots (p + Frame_cache.result) r; r
        end
      end
    end
  end

and infer_node w t k top =
  tick w; count w infer_misses;
  if k = S.app then begin
    (* Check the whole spine against the Pi chain of the head's type;
       the store keeps the spine's length. *)
    let n = node w t 3 in
    let base = reserve w n in
    let u = ref t in
    for i = n - 1 downto 0 do w.stack.%(base+i) <- node w !u 2; u := node w !u 1 done;
    let r = check_args w (infer w !u top) top base (base + n) in
    set_sp w (base); r
  end else if k = S.const then begin
    let n = node w t 1 in
    if n < 0 then fail "unknown constant";
    let d = w.store.decls.(n) in
    if d.line >= w.limit then fail "forward or recursive reference to %s" d.name;
    if d.safety > w.mode then
      fail "%s is %s and may not be used here" d.name (if d.safety = S.unsafe then "unsafe" else "partial");
    let us = S.list_at w.store w.arena (node w t 2) in
    Array.iter (validate w) us;
    if Array.length us <> Array.length d.params then fail "wrong universe arity for %s" d.name;
    const_type w n (sub_list w (node w t 2) 0)
  end else if k = S.lam then begin
    (* A run of lambdas is one walk. Its type is found again from the
       term, so nothing is kept for the lambdas inside. *)
    let base = get_sp w and depth = w.nlive and n = chain w t S.lam in
    let top = extend w t top n in
    let body = ref t in
    for i = top to top + n - 1 do
      ignore (ensure_sort w (infer w (node w !body 1) i));
      let x = open_local w (eval w (node w !body 1) i 0) in
      Ints.set w.stack i x; body := node w !body 2
    done;
    let ty = infer w !body (top + n) in
    let r = closure w vpit t top 0 in
    if not (is_open w ty) then Ints.set w.vals (val_width*r+body_type) ty;
    close_to w depth;
    set_sp w base; r
  end else if k = S.pi then begin
    let base = get_sp w in
    let u = ensure_sort w (infer w (node w t 1) top) in
    let x = open_local w (eval w (node w t 1) top 0) in
    let inner = extend w t top 1 in
    Ints.set w.stack inner x;
    let v = ensure_sort w (infer w (node w t 2) (inner + 1)) in
    close_local w x;
    set_sp w base;
    mk_sort w (limax w u v)
  end else if k = S.let_ then begin
    let base = get_sp w and n = chain w t S.let_ in
    let top = extend w t top n in
    let t = ref t in
    for i = top to top + n - 1 do
      ignore (ensure_sort w (infer w (node w !t 1) i));
      let tv = infer w (node w !t 2) i in
      if not (defeq w tv (eval w (node w !t 1) i 0)) then fail "type mismatch in a let";
      let x = eval w (node w !t 2) i 0 in
      Ints.set w.stack i x; t := node w !t 3
    done;
    let r = infer w !t (top + n) in
    set_sp w base; r
  end else if k = S.sort then begin
    validate w (node w t 1);
    mk_sort w (lsucc w (sub_level w (node w t 1) 0))
  end else if k = S.proj then begin
    let tx = infer w (node w t 3) top in
    proj_type w (node w t 1) (node w t 2) (eval w (node w t 3) top 0) tx true
  end else begin
    let n,what =
      if k = S.nat then w.store.known.nat,"Nat"
      else if k = S.str then w.store.known.string,"String"
      else w.store.known.byte_array,"ByteArray" in
    if n < 0 || w.store.decls.(n).line >= w.limit then fail "%s is not declared" what;
    (* A literal stands for constructors, which an axiom lacks. *)
    (match w.store.decls.(n).kind with
     | S.Induct _ -> ()
     | _ -> fail "a literal needs the inductive type %s" what);
    if k = S.nat then ignore (Kernel_nat.literal (S.nat_at w.store w.arena (node w t 1)))
    else if k = S.str && not (String.is_valid_utf_8 (S.str_at w.store w.arena (node w t 1))) then
      fail "invalid UTF-8 in string literal";
    mk_const w n 0
  end

(* Whether a term has the given type. *)
and check_arg w x top ty =
  if is_eager w x && not w.eager then begin
    let t = infer w x top in
    w.eager <- true;
    match defeq w t ty with
    | r -> w.eager <- false; r
    | exception e -> w.eager <- false; raise e
  end else
  if node w x 0 land 15 = S.lam && tag w ty = vpi then check_lam w x top ty
  else defeq w (infer w x top) ty

(* A lambda against a function type, binder by binder: each binder's
   type must be a type equal to the expected domain, and the body must
   have the codomain at the same variable. This decides what inferring
   the lambda's type and comparing it would, without making that type.
   The expected type's Pi chain is walked as a term and a frame. *)
and check_lam w t top want =
  let depth = w.nlive and base = get_sp w in
  let top = ref (extend w t top (chain w t S.lam)) in
  let t = ref t and want = ref want and ok = ref true in
  while !ok && node w !t 0 land 15 = S.lam && tag w !want = vpi do
    let p = !want and inner = get_sp w in
    let wt = ref (va w p) and ws = vc w p in
    let wtop = ref (enter w p (min (chain w !t S.lam) (chain w !wt S.pi))) in
    let walking = ref true in
    while !ok && !walking do
      let dom = node w !t 1 in
      ignore (ensure_sort w (infer w dom !top));
      let d = eval w dom !top 0 in
      if not (defeq w d (eval w (node w !wt 1) !wtop ws)) then ok := false
      else begin
        let x = open_local w d in
        Ints.set w.stack !top x; incr top;
        Ints.set w.stack !wtop x; incr wtop;
        t := node w !t 2; wt := node w !wt 2;
        if not (node w !wt 0 land 15 = S.pi && node w !t 0 land 15 = S.lam) then begin
          want := eval w !wt !wtop ws; walking := false
        end
      end
    done;
    set_sp w inner
  done;
  let r = !ok && check_arg w !t !top !want in
  close_to w depth;
  set_sp w base; r

(* A function type applied to the argument terms in stack slots i to
   stop-1, each checked in the frame at [top] against its domain. *)
and check_args w ty top i stop =
  if i = stop then ty else begin
    let p = ensure_pi w ty in
    if tag w p = vpit then begin
      let x = w.stack.%(i) in
      if not (check_arg w x top (pi_dom w p)) then fail "type mismatch in an application";
      check_args w (pi_apply w p (eval w x top 0)) top (i+1) stop
    end else begin
      let base = get_sp w in
      let r = check_chain w (va w p) (enter w p (stop - i)) (vc w p) top i stop in
      set_sp w base; r
    end
  end

(* The rest of a Pi chain, the term [t] in the frame at [inner], against
   the argument terms in slots i to stop-1. The arguments' values are
   the chain's own frame. An argument the codomain does not mention is
   checked but not evaluated. *)
and check_chain w t inner sub top i stop =
  if i < stop && node w t 0 land 15 = S.pi then begin
    let x = w.stack.%(i) in
    if not (check_arg w x top (eval w (node w t 1) inner sub)) then
      fail "type mismatch in an application";
    let body = node w t 2 in
    let v = if node w body 4 land 1 <> 0 then eval w x top 0 else dummy w in
    Ints.set w.stack inner v;
    check_chain w body (inner + 1) sub top (i+1) stop
  end else check_args w (eval w t inner sub) top i stop

and validate w l =
  if l <> 0 then begin
    let level = S.level_at w.store w.arena l in
    let k = level 0 in
    if k = S.param then begin
      if not (Array.exists (Int.equal (level 1)) w.params) then
        fail "undeclared universe %s" (S.param_at w.store w.arena (level 1))
    end else begin
      validate w (level 1);
      if k <> S.succ then validate w (level 2)
    end
  end


(* Start on a declaration: no locals in scope, and only what was
   declared before it visible. Its type must be a type. *)
let start w ~fuel (d : S.decl) =
  let constructor = match d.kind with S.Ctor _ -> w.renovated | _ -> false in
  if get_nvals w > w.session || w.hidden || (constructor && w.newest >= d.line) then reset w;
  w.abstract <- (if constructor then d.line else -1);
  (match d.kind with S.Induct _ | S.Ctor _ -> () | _ -> w.newest <- max w.newest d.line);
  if d.scope >= scopes then fail "too many lists of universe names";
  close_to w 0;
  set_budget w (unlimited); w.eager <- false;
  (* Lean checks an opaque constant as safe code whatever its mark. *)
  w.mode <- (match d.kind with S.Opaque _ -> S.safe | _ -> d.safety);
  set_sp w (0); w.allowance <- min fuel unlimited; set_fuel w w.allowance; w.limit <- S.line_word d.line; w.scope <- d.scope; w.params <- d.params

(* A term of the declaration must be closed and mention only what is
   visible. Inference repeats the second test for each constant it
   meets, but it answers from memory for a term it has seen under
   another declaration, so the whole term is tested here. *)
let closed w t =
  if node w t 0 lsr S.range_shift <> 0 then fail "loose bound variable";
  let latest = w.store.latest in
  if Ints.length latest > 0 && Ints.get latest t >= w.limit then
    fail "forward or recursive reference"

(* Family headers see only earlier lines. Later phases can see some
   members of the current line. Check that subset before inference. *)
let block_signature w (d : S.decl) =
  match d.kind with
  | S.Induct _ -> closed w d.ty
  | S.Ctor _ | S.Rec _ ->
      w.limit <- d.line + 1;
      closed w d.ty;
      Block_visibility.check_signature w.store d
  | _ -> invalid_arg "expected an inductive declaration"

let check w ~fuel i =
  let d = w.store.decls.(i) in
  start w ~fuel d;
  (* A theorem's proof is decoded first, in the session just started,
     and its module told, so that its file's pages may go. *)
  let value = match d.kind with
    | S.Thm p ->
        let v = try proof w p with e -> S.checked w.store p; raise e in
        S.checked w.store p; v
    | _ -> -1 in
  closed w d.ty;
  let u = ensure_sort w (infer w d.ty 0) in
  let expect v =
    closed w v;
    if not (check_arg w v 0 (eval_root w d.ty 0)) then fail "type mismatch for %s" d.name in
  match d.kind with
  | S.Thm _ ->
      if not (level_is_zero w u) then fail "theorem must have type Prop";
      if d.safety <> S.safe then fail "a theorem must be safe";
      expect value
  | Defn { value; _ } when d.safety <> S.safe ->
      (* An unsafe or partial definition may call itself and the rest
         of its block. *)
      w.limit <- d.line + 1; expect value
  | Defn { value; _ } | Opaque value -> expect value
  | Axiom -> ()
  | _ -> invalid_arg "Nbe.check: inductive declarations are checked elsewhere"

(* A function type applied to a value of its domain. *)
let applied w ty x =
  let p = ensure_pi w ty in
  if not (defeq w (pi_dom w p) (type_of w x)) then fail "binder type mismatch";
  pi_apply w p x

(* Open n binders of a function type: the locals and what is left. *)
let binders w ty n =
  let ty = ref ty in
  let xs = Array.init n (fun _ ->
    let p = ensure_pi w !ty in
    let x = open_local w (pi_dom w p) in
    ty := pi_apply w p x; x) in
  xs,!ty

let close_all w xs = for i = Array.length xs - 1 downto 0 do close_local w xs.(i) done

(* A recursor's type and its computation rules. Each rule's right-hand
   side is checked, and applied to the parameters, motives, minor
   premises and the constructor's fields it must have the type of the
   recursor applied to that constructor. That the type and the rules
   are the ones the inductive types generate is checked elsewhere. *)
let check_recursor w ~fuel i =
  let d = w.store.decls.(i) in
  match d.kind with
  | S.Rec r ->
      start w ~fuel d;
      block_signature w d;
      ignore (ensure_sort w (infer w d.ty 0));
      let prefix,rest = binders w (eval_root w d.ty 0) r.prefix in
      let indices,motive = binders w rest r.indices in
      let major = whnf w (pi_dom w (ensure_pi w motive)) in
      close_all w indices;
      let head = if tag w major = vapp then va w major else major in
      if tag w head <> vconst then fail "recursor major is not inductive";
      let levels = vb w head in
      (* The type the major premise belongs to has its own parameters:
         for a nested occurrence they are not the block's. *)
      let np = match w.store.decls.(va w head).kind with
        | S.Induct k when k.indices = r.indices -> k.params
        | _ -> fail "recursor major is not inductive" in
      if (if tag w major = vapp then vc w major else 0) <> np + r.indices then
        fail "recursor major is not inductive";
      let params = Array.init np (fun j -> arg w major j) in
      Array.iter (fun (rule : S.rule) ->
        closed w rule.rhs;
        let ctor = const_type w rule.ctor levels in
        let ctor = ref ctor in
        Array.iter (fun x -> ctor := applied w !ctor x) params;
        let fields,result = binders w !ctor rule.fields in
        let result = whnf w result in
        let n = if tag w result = vapp then vc w result else 0 in
        if n <> np + r.indices then fail "bad constructor result for a rule";
        let base = reserve w (np + rule.fields) in
        Array.iteri (fun j x -> w.stack.%(base + j) <- x) params;
        Array.iteri (fun j x -> w.stack.%(base + np + j) <- x) fields;
        let intro = mk_apps w (mk_const w rule.ctor levels) base (base + np + rule.fields) in
        set_sp w (base);
        let expected = ref rest in
        for j = 0 to r.indices - 1 do expected := applied w !expected (arg w result (np + j)) done;
        let expected = applied w !expected intro in
        let actual = ref (infer w rule.rhs 0) in
        Array.iter (fun x -> actual := applied w !actual x) prefix;
        Array.iter (fun x -> actual := applied w !actual x) fields;
        if not (defeq w !actual expected) then
          fail "wrong rule result for %s" w.store.decls.(rule.ctor).name;
        close_all w fields) r.rules;
      close_all w prefix
  | _ -> invalid_arg "Nbe.check_recursor: not a recursor"

(* Whether a value mentions a member of the inductive block declared at
   [line]: through a constant, an argument, a projected structure, or a
   closure's term and the values it holds. *)
let mentions_block w line v =
  let decls = w.store.decls in
  let terms = Hashtbl.create 16 and values = Hashtbl.create 16 in
  let rec term t =
    match Hashtbl.find_opt terms t with
    | Some r -> r
    | None ->
        let k = node w t 0 land 15 in
        let r =
          if k = S.const then (let c = node w t 1 in c >= 0 && decls.(c).line = line)
          else if k = S.app || k = S.lam || k = S.pi then term (node w t 1) || term (node w t 2)
          else if k = S.let_ then term (node w t 1) || term (node w t 2) || term (node w t 3)
          else if k = S.proj then term (node w t 3)
          else false in
        Hashtbl.add terms t r; r
  and value v =
    match Hashtbl.find_opt values v with
    | Some r -> r
    | None ->
        let t = tag w v in
        let r =
          if t = vconst then decls.(va w v).line = line
          else if t = vapp then begin
            value (va w v) || begin
              let found = ref false and i = ref 0 in
              while not !found && !i < vc w v do found := value (arg w v !i); incr i done;
              !found
            end
          end
          else if t = vproj then value (vc w v)
          else if t = vlam || t = vpi || t = vpit then begin
            let body = va w v in
            term body || begin
              let n = reads w body (support w body) and found = ref false and i = ref 0 in
              while not !found && !i < n do
                found := value (Ints.get w.spine (vb w v + !i));
                incr i
              done;
              !found
            end
          end
          else false in
        Hashtbl.add values v r; r in
  value v

(* A constructor field's type mentions the block only positively: never
   in a binder's domain, and in an application of a member only outside
   its arguments. Lean src/kernel/inductive.cpp check_positivity. *)
let rec strictly_positive w line ty =
  if mentions_block w line ty then begin
    let t = whnf w ty in
    if tag w t = vpi || tag w t = vpit then begin
      let dom = pi_dom w t in
      if mentions_block w line dom then fail "negative inductive occurrence";
      let x = open_local w dom in
      strictly_positive w line (pi_apply w t x);
      close_local w x
    end else begin
      let head = if tag w t = vapp then va w t else t in
      let n = if tag w t = vapp then vc w t else 0 in
      if tag w head = vconst && w.store.decls.(va w head).line = line then begin
        for i = 0 to n - 1 do
          if mentions_block w line (arg w t i) then fail "recursive occurrence in an index"
        done
      end else
        for i = 0 to n - 1 do strictly_positive w line (arg w t i) done
    end
  end

(* The universe parameters of a declaration, as a level list. *)
let own_levels w (d : S.decl) =
  let r = ref 0 in
  for i = Array.length d.params - 1 downto 0 do r := cons w (lvl w S.param d.params.(i) 0) !r done;
  !r

(* An inductive type of a block, or one of its constructors: the type
   is well formed and has the shape the metadata says. That the block
   generates the recursors it declares is checked elsewhere. *)
let check_inductive w ~fuel ~positivity i =
  let decls = w.store.decls in
  let d = decls.(i) in
  start w ~fuel d;
  block_signature w d;
  ignore (ensure_sort w (infer w d.ty 0));
  match d.kind with
  | S.Induct k ->
      let ps,rest = binders w (eval_root w d.ty 0) k.params in
      let is,rest = binders w rest k.indices in
      ignore (ensure_sort w rest);
      close_all w is; close_all w ps;
      Array.iter (fun c -> match decls.(c).kind with
        | S.Ctor v when decls.(c).line = d.line && v.parent = i -> ()
        | _ -> fail "missing constructor %s" decls.(c).name) k.ctors
  | S.Ctor k ->
      let parent = decls.(k.parent) in
      (match parent.kind with
       | S.Induct v when parent.line = d.line && k.params = v.params
                         && Array.mem i v.ctors && parent.params = d.params ->
           let ps,rest = binders w (eval_root w d.ty 0) k.params in
           (* The parameters have the types the inductive type gives them. *)
           let pty = ref (eval_root w parent.ty 0) in
           Array.iter (fun x -> pty := applied w !pty x) ps;
           let fs,result = binders w rest k.fields in
           if positivity then Array.iter (fun x -> strictly_positive w d.line (type_of w x)) fs;
           let result = whnf w result in
           let head = if tag w result = vapp then va w result else result in
           let n = if tag w result = vapp then vc w result else 0 in
           if tag w head <> vconst || va w head <> k.parent
              || not (list_eq w (vb w head) (own_levels w d))
              || n <> k.params + v.indices
              || not (Array.for_all Fun.id (Array.mapi (fun j x -> defeq w (arg w result j) x) ps))
           then fail "invalid constructor result";
           close_all w fs; close_all w ps
       | _ -> fail "inconsistent constructor metadata")
  | _ -> invalid_arg "Nbe.check_inductive: not an inductive type or constructor"
