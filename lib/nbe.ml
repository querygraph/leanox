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

let fail fmt = Printf.ksprintf failwith fmt

(* Value tags. Bit 4 of the first word marks a value that mentions a
   free variable. *)
let vsort = 0 and vnat = 1 and vbig = 2 and vstr = 3 and vlam = 4 and vpi = 5
and vpit = 6 and vconst = 7 and vfvar = 8 and vproj = 9 and vapp = 10 and vdummy = 11

(* A natural number below this bound is stored in the value itself. *)
let small_limit = 1 lsl 30

(* Words in an environment record. *)
let env_width = 6

(* A value is eight words, half a cache line: its tag and three
   operands, then what it reduces to without unfolding, its weak head
   normal form, its type and the unfolding of its head, each -1 until
   it is known. Reading a value's reduct or type touches the line that
   holds the value. *)
let val_width = 8
let core_memo = 4 and whnf_memo = 5 and type_memo = 6 and unfold_memo = 7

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
     spine pool, and how many there are. Its head is never an application. *)
  mutable vtab : Ints.t;        (* value id + 1 by hash, 0 when free *)
  mutable spine : Ints.t;       (* the arguments of every application *)
  (* Environments, described where they are made, and the pool that
     holds their values. *)
  mutable envs : Ints.t;
  mutable slots : Ints.t;
  trims : Memo_cache.t;
  mutable etab : Ints.t;
  mutable lvls : int array;     (* three words: kind, two operands *)
  mutable nlvls : int;
  lvl_ids : Int_table.t;
  mutable lists : int array;    (* two words: head, tail *)
  mutable nlists : int;
  list_ids : Int_table.t;
  mutable subs : int array;     (* two words: constant, level list *)
  mutable nsubs : int;
  sub_ids : Int_table.t;
  level_memo : Memo_cache.t;
  level_eqs : Int_table.t;
  mutable fv_ty : int array;
  mutable fv_live : Bytes.t;
  mutable nfv : int;
  canon : Int_table.t;
  (* The free variables in scope, innermost last. *)
  mutable live : int array;
  mutable nlive : int;
  (* Steps left to a comparison that is only being tried, or unlimited. *)
  bigs : Z.t Dynarray.t;
  big_ids : (Z.t,int) Hashtbl.t;
  strs : string Dynarray.t;
  str_ids : (string,int) Hashtbl.t;
  evals : Memo_cache.t;
  infers : Memo_cache.t;
  equal : Int_table.t;
  front : Ints.t;               (* three words: closed term, substitution, value *)
  closed : Int_table.t;         (* the value of a closed term, by term and substitution *)
  seen_in : Memo_cache.t;       (* open applications: the environment last checked in *)
  seen_ty : Memo_cache.t;       (* and the type found there *)
  session : int;                (* values held before a new session starts *)
  masks : Int_table.t;          (* by constant and argument count, for every session *)
  wides : Int_table.t;          (* wide supports by store term, two halves, for every session *)
  arena : S.arena;              (* the proofs decoded in this session, see Store.proof *)
  arena_wides : Int_table.t;    (* wide supports of the arena's terms, for this session *)
  mutable stack : Ints.t;       (* argument spines being applied *)
  mutable limit : int;
  mutable mode : int;           (* the safety of the declaration being checked *)
  mutable scope : int;
  mutable params : int array;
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
let[@inline] get_nslots w = Ints.get w.regs 5
let[@inline] set_nslots w v = Ints.set w.regs 5 v
let[@inline] get_nenvs w = Ints.get w.regs 6
let[@inline] set_nenvs w v = Ints.set w.regs 6 v

(* A worker that shares the processor's cache with others keeps less:
   on eight domains the smaller tables cost a few percent more
   operations and save more than that in time. *)
let create ?(crowded=false) store = {
  regs = (let r = Ints.make 32 0 in Ints.set r 6 1; Ints.set r 2 unlimited; r);
  store; nodes = store.S.nodes;
  vals = Ints.make (val_width * 4096) 0;
  vtab = Ints.make 8192 0; spine = Ints.make 8192 0;
  envs = Ints.make (env_width * 1024) 0; slots = Ints.make 4096 0; trims = Memo_cache.create 13; etab = Ints.make 2048 0;
  lvls = Array.make (3 * 256) 0; nlvls = 1; lvl_ids = Int_table.create 8;
  lists = Array.make (2 * 256) 0; nlists = 1; list_ids = Int_table.create 8;
  subs = Array.make (2 * 256) 0; nsubs = 1; sub_ids = Int_table.create 8;
  level_memo = Memo_cache.create 13; level_eqs = Int_table.create 6;
  fv_ty = Array.make 256 0; fv_live = Bytes.make 256 '\000'; nfv = 0;
  canon = Int_table.create 8; live = Array.make 64 0; nlive = 0;
  bigs = Dynarray.create (); big_ids = Hashtbl.create 16;
  strs = Dynarray.create (); str_ids = Hashtbl.create 16;
  evals = Memo_cache.create (if crowded then 14 else 16);
  infers = Memo_cache.create (if crowded then 13 else 15);
  session = (if crowded then 1 lsl 16 else 1 lsl 17);
  seen_in = Memo_cache.create 13; seen_ty = Memo_cache.create 13; equal = Int_table.create 11; closed = Int_table.create 12; front = Ints.make (3 * (front_mask + 1)) (-1);
  masks = Int_table.create 10; wides = Int_table.create 8;
  arena = S.arena (); arena_wides = Int_table.create 4;
  stack = Ints.make 1024 0;
  limit = 0; mode = S.safe; scope = 0; params = [||];
}

(* Start a new session: forget every value and every fact about one. *)
let reset w =
  Ints.set w.regs 18 (Ints.get w.regs 18 + 1);
  Ints.set w.regs 30 0;   (* the placeholder value, made again on demand *)
  set_nvals w (0); set_nspine w (0); set_nslots w (0); set_nenvs w (1); w.nlvls <- 1; w.nlists <- 1; w.nsubs <- 1; w.nfv <- 0;
  List.iter Int_table.clear
    [w.lvl_ids; w.list_ids; w.sub_ids; w.level_eqs; w.canon; w.equal; w.closed; w.arena_wides];
  S.clear w.store w.arena;
  Memo_cache.clear w.level_memo;
  Memo_cache.clear w.evals; Memo_cache.clear w.infers; Memo_cache.clear w.trims;
  Memo_cache.clear w.seen_in; Memo_cache.clear w.seen_ty;
  Ints.fill w.vtab 0; Ints.fill w.etab 0; Ints.fill w.front (-1);
  Dynarray.clear w.bigs; Hashtbl.reset w.big_ids;
  Dynarray.clear w.strs; Hashtbl.reset w.str_ids

(* What a worker counts. Each belongs to one domain, so counting costs
   an increment and nothing is shared. *)
let evals = 0 and eval_misses = 1 and values = 2 and frames = 3 and infers = 4
and infer_misses = 5 and comparisons = 6 and comparison_misses = 7 and unfoldings = 8
and reductions = 9 and sessions = 10
let count_names = [|"evaluations";"evaluation misses";"values";"environments";"inferences";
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

let level_eq w a b =
  a = b || begin
    let lo = min a b and hi = max a b in
    let m = Int_table.find w.level_eqs lo hi 0 in
    if m >= 0 then m = 1 else begin
      let r = Level.equal (to_level w a) (to_level w b) in
      Int_table.add w.level_eqs lo hi 0 (if r then 1 else 0); r
    end
  end
let level_is_zero w l = level_eq w l 0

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
   own parameters also gets the identity, so more closures coincide. *)
let sub_of w n ls =
  let params = w.store.decls.(n).params in
  if list_length w ls <> Array.length params then
    fail "wrong universe arity for %s" w.store.decls.(n).name;
  let rec same i l =
    l = 0 || (lkind w w.lists.(2*l) = S.param && w.lvls.(3*w.lists.(2*l)+1) = params.(i)
              && same (i+1) w.lists.(2*l+1)) in
  if same 0 ls then 0 else
  let r = Int_table.find w.sub_ids n ls 0 in
  if r >= 0 then r else begin
    let id = w.nsubs in
    if 2 * id + 2 > Array.length w.subs then w.subs <- grow w.subs 2 0;
    w.subs.(2*id) <- n; w.subs.(2*id+1) <- ls;
    w.nsubs <- id + 1; Int_table.add w.sub_ids n ls 0 id; id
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
  let h = (a * 0x9E3779B97F4A7C1) lxor (b * 0xC2B2AE3D27D4EB5) lxor (c * 0x165667B19E3779F) in
  h lxor (h lsr 29)

let[@inline] roll h x = (h lxor x) * 0x9E3779B97F4A7C1

let hash_value w id =
  let p = val_width * id in
  let t = Ints.get w.vals p land 15 and a = Ints.get w.vals (p+1) in
  if t <> 10 then mix (t lor (a lsl 4)) (Ints.get w.vals (p+2)) (Ints.get w.vals (p+3))
  else begin
    let start = Ints.get w.vals (p+2) and n = Ints.get w.vals (p+3) in
    let h = ref 0 in
    for i = start to start + n - 1 do h := roll !h (Ints.get w.spine i) done;
    mix (t lor (a lsl 4)) n !h
  end

let add_value w slot t a b c opened =
  let id = (get_nvals w) in
  if val_width * id + val_width > Ints.length w.vals then w.vals <- Ints.grow w.vals val_width 0;
  let p = val_width * id in
  Ints.set w.vals p (t lor (if opened then 16 else 0));
  Ints.set w.vals (p+1) a; Ints.set w.vals (p+2) b; Ints.set w.vals (p+3) c;
  for k = 4 to val_width - 1 do Ints.set w.vals (p+k) (-1) done;
  set_nvals w (id + 1); count w values;
  Ints.set w.vtab slot (id + 1);
  if 2 * (get_nvals w) > Ints.length w.vtab - 1 then begin
    let size = 2 * Ints.length w.vtab in
    let tab = Ints.make size 0 and mask = size - 1 in
    for id = 0 to (get_nvals w) - 1 do
      let i = ref (hash_value w id land mask) in
      while Ints.get tab !i <> 0 do i := (!i + 1) land mask done;
      Ints.set tab !i (id + 1)
    done;
    w.vtab <- tab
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
          let i = Dynarray.length w.bigs in
          Dynarray.add_last w.bigs n; Hashtbl.add w.big_ids n i; i in
    intern w vbig i 0 0 false
  end
let to_z w v = if tag w v = vnat then Z.of_int (va w v) else Dynarray.get w.bigs (va w v)
let is_lit w v = let t = tag w v in t = vnat || t = vbig
let of_string w s =
  let i = match Hashtbl.find_opt w.str_ids s with
    | Some i -> i
    | None ->
        let i = Dynarray.length w.strs in
        Dynarray.add_last w.strs s; Hashtbl.add w.str_ids s i; i in
  intern w vstr i 0 0 false

let head w v = if tag w v = vapp then va w v else v
let nargs w v = if tag w v = vapp then vc w v else 0
let[@inline] arg w v i = Ints.get w.spine (vb w v + i)

(* The application of a head that is not itself an application to the
   arguments in stack slots first to stop-1. *)
(* The application of a head that is not itself an application to the
   arguments spine[lo..lo+m-1] then stack slots first to stop-1: an
   application of an application is hashed and compared where its two
   runs are, and copied into the spine arena only when it is new. *)
let intern_join w f lo m first stop =
  let k = stop - first in
  let n = m + k in
  let spine = w.spine and stack = w.stack in
  let h = ref 0 in
  for i = lo to lo + m - 1 do h := roll !h (Ints.get spine i) done;
  for i = first to stop - 1 do h := roll !h (Ints.get stack i) done;
  let tab = w.vtab and vals = w.vals in
  let mask = Ints.length tab - 1 in
  let i = ref (mix (vapp lor (f lsl 4)) n !h land mask) and found = ref (-1) in
  while
    let id = Ints.get tab !i - 1 in
    if id < 0 then false
    else begin
      let p = val_width * id in
      if Ints.get vals p land 15 = vapp && Ints.get vals (p+1) = f && Ints.get vals (p+3) = n
         && begin
           let start = Ints.get vals (p+2) and same = ref true and j = ref 0 in
           while !same && !j < m do
             if Ints.get spine (start + !j) <> Ints.get spine (lo + !j) then same := false;
             incr j
           done;
           let j = ref 0 in
           while !same && !j < k do
             if Ints.get spine (start + m + !j) <> Ints.get stack (first + !j) then same := false;
             incr j
           done;
           !same
         end
      then (found := id; false)
      else (i := (!i + 1) land mask; true)
    end
  do () done;
  if !found >= 0 then !found else begin
    let opened = ref (is_open w f) in
    for j = lo to lo + m - 1 do if is_open w (Ints.get spine j) then opened := true done;
    for j = first to stop - 1 do if is_open w (Ints.get stack j) then opened := true done;
    let start = (get_nspine w) in
    if start + n > Ints.length w.spine then w.spine <- Ints.grow w.spine n 0;
    let spine = w.spine in
    for j = 0 to m - 1 do Ints.set spine (start + j) (Ints.get spine (lo + j)) done;
    for j = 0 to k - 1 do Ints.set spine (start + m + j) w.stack.%(first + j) done;
    set_nspine w (start + n);
    add_value w !i vapp f start n !opened
  end

let intern_app w f first stop = intern_join w f 0 0 first stop

let reserve w n =
  let base = (get_sp w) in
  if base + n > Ints.length w.stack then w.stack <- Ints.grow w.stack n 0;
  set_sp w (base + n);
  base

(* Copy the arguments of an application onto the worker's stack and
   return where they start. The caller restores the stack pointer. *)
let spread w v =
  let n = nargs w v in
  let base = reserve w n in
  let start = vb w v in
  for i = 0 to n - 1 do w.stack.%(base+i) <- Ints.get w.spine (start+i) done;
  base

(* Apply a value that will not reduce to stack slots first to stop-1. *)
let mk_apps w f first stop =
  if first >= stop then f
  else if tag w f <> vapp then intern_app w f first stop
  else intern_join w (va w f) (vb w f) (vc w f) first stop

let mk_app w f x =
  let base = reserve w 1 in
  w.stack.%(base) <- x;
  let r = mk_apps w f base (base+1) in
  set_sp w (base); r

(* Environment 0 is empty. Every environment holds all of its values
   side by side in the slot pool, outermost first, so variable i is one
   read. It is made in one of two ways, each hash-consed: one value
   pushed on another environment (by the value and that environment),
   or a frame built whole by trimming (by its values). A push whose
   environment's values end at the top of the pool writes only the new
   value there, so a chain of pushes, the usual way an environment
   grows, copies nothing; a push on an environment that has been pushed
   on before copies its values first. Record words: the environment
   pushed on, the value pushed, the number of variables, marks (bit 0 a
   free variable inside, bit 1 a frame), the hash of a frame's values,
   and where the values start. *)
let[@inline] roll30 h x = roll h x land 0x3FFFFFFF

let env_hash w id =
  let q = env_width * id in
  if Ints.get w.envs (q+3) land 2 <> 0 then mix (Ints.get w.envs (q+4)) (Ints.get w.envs (q+2)) 2
  else mix (Ints.get w.envs (q+1)) (Ints.get w.envs q) 1

let add_env w slot tail head len marks hash start =
  let id = (get_nenvs w) in
  if env_width * id + env_width > Ints.length w.envs then w.envs <- Ints.grow w.envs env_width 0;
  let envs = w.envs in
  let p = env_width * id in
  Ints.set envs p tail; Ints.set envs (p+1) head; Ints.set envs (p+2) len;
  Ints.set envs (p+3) marks; Ints.set envs (p+4) hash; Ints.set envs (p+5) start;
  set_nenvs w (id + 1); count w frames;
  Ints.set w.etab slot (id + 1);
  if 2 * (get_nenvs w) > Ints.length w.etab - 1 then begin
    let size = 2 * Ints.length w.etab in
    let tab = Ints.make size 0 and mask = size - 1 in
    for id = 1 to (get_nenvs w) - 1 do
      let i = ref (env_hash w id land mask) in
      while Ints.get tab !i <> 0 do i := (!i + 1) land mask done;
      Ints.set tab !i (id + 1)
    done;
    w.etab <- tab
  end;
  id

let[@inline] env_len w env = Ints.get w.envs (env_width*env+2)

let[@inline] lookup w env i =
  let envs = w.envs in
  let q = env_width * env in
  let len = Ints.get envs (q+2) in
  if i < len then Ints.get w.slots (Ints.get envs (q+5) + len - 1 - i)
  else fail "loose bound variable"

(* The frame of the n values at the end of the slot pool, outermost
   first. If there is one already, the values are dropped. *)
let frame_at w n =
  if n = 0 then 0 else begin
    let start = (get_nslots w) - n in
    let slots = w.slots in
    let h = ref 0 in
    for j = start to start + n - 1 do h := roll30 !h (Ints.get slots j) done;
    let h = !h in
    let tab = w.etab and envs = w.envs in
    let mask = Ints.length tab - 1 in
    let i = ref (mix h n 2 land mask) and found = ref (-1) in
    while
      let id = Ints.get tab !i - 1 in
      if id < 0 then false
      else begin
        let q = env_width * id in
        if Ints.get envs (q+3) land 2 <> 0 && Ints.get envs (q+4) = h && Ints.get envs (q+2) = n
           && begin
             let at = Ints.get envs (q+5) and same = ref true and j = ref 0 in
             while !same && !j < n do
               if Ints.get slots (at + !j) <> Ints.get slots (start + !j) then same := false;
               incr j
             done;
             !same
           end
        then (found := id; false)
        else (i := (!i + 1) land mask; true)
      end
    do () done;
    if !found >= 0 then begin set_nslots w (start); !found end
    else begin
      let opened = ref false in
      for j = start to start + n - 1 do if is_open w (Ints.get slots j) then opened := true done;
      add_env w !i 0 0 n (2 lor (if !opened then 1 else 0)) h start
    end
  end

let[@inline] slot_room w n =
  if (get_nslots w) + n > Ints.length w.slots then w.slots <- Ints.grow w.slots n 0

(* One more variable. *)
let[@inline] push w env v =
  let tab = w.etab and envs = w.envs in
  let mask = Ints.length tab - 1 in
  let i = ref (mix v env 1 land mask) and found = ref (-1) in
  while
    let id = Ints.get tab !i - 1 in
    if id < 0 then false
    else begin
      let q = env_width * id in
      if Ints.get envs (q+1) = v && Ints.get envs q = env && Ints.get envs (q+3) land 2 = 0
      then (found := id; false)
      else (i := (!i + 1) land mask; true)
    end
  do () done;
  if !found >= 0 then !found else begin
    let q = env_width * env in
    let len = Ints.get envs (q+2) and start = Ints.get envs (q+5) in
    let opened = Ints.get envs (q+3) land 1 <> 0 || is_open w v in
    let top = get_nslots w in
    if start + len = top then begin
      slot_room w 1;
      Ints.set w.slots top v; set_nslots w (top + 1);
      add_env w !i env v (len + 1) (if opened then 1 else 0) 0 start
    end else begin
      slot_room w (len + 1);
      let slots = w.slots in
      Ints.blit slots start slots top len;
      Ints.set slots (top + len) v; set_nslots w (top + len + 1);
      add_env w !i env v (len + 1) (if opened then 1 else 0) 0 top
    end
  end

(* The key inference results are kept under: the universe scope, for a
   term that mentions universe parameters, and the mode, since what is
   allowed differs between safe, partial and unsafe declarations. *)
let[@inline] ikey w h = ((if h land 16 <> 0 then w.scope else 0) lsl 2) lor w.mode

(* A placeholder for a variable its scope never mentions. *)
let dummy w =
  let d = Ints.get w.regs 30 in
  if d > 0 then d - 1 else begin
    let d = intern w vdummy 0 0 0 false in
    Ints.set w.regs 30 (d + 1); d
  end

(* The environment binder body [body] is evaluated in, with the values
   in stack slots first to stop-1 bound to its innermost variables, the
   last one innermost, over [env]. Only what the body reads is bound: a
   variable it never reads gets the placeholder, so environments that
   differ only there are one, and a body that reads nothing of [env]
   starts from the empty environment with only the variables it can
   read (none at all for a closed body). *)
let bind w env body first stop =
  let range = Ints.get w.nodes (5*body) lsr S.range_shift
  and support = Ints.get w.nodes (5*body+4) in
  let n = stop - first in
  let e = ref (if range <= n then 0 else env) in
  for i = (if range <= n then stop - range else first) to stop - 1 do
    let ix = stop - 1 - i in
    e := push w !e (if ix < 30 && support land (1 lsl ix) = 0 then dummy w else Ints.get w.stack i)
  done;
  !e

(* The same for one value. *)
let bind1 w env body x =
  let range = Ints.get w.nodes (5*body) lsr S.range_shift in
  if range = 0 then 0
  else push w (if range = 1 then 0 else env)
      (if Ints.get w.nodes (5*body+4) land 1 = 0 then dummy w else x)

(* The environment a term actually reads: one frame as long as its
   loose range, with a placeholder in every slot the support mask leaves
   out. Closures over the same term that agree on what it reads are then
   one value, and a variable lookup in them is one read. *)
(* The support of a term whose loose variables reach past 30, exact for
   the first 60, with wide_beyond set when it reads any further one.
   Kept by term for every session, in two halves. *)
let wide_beyond = 1 lsl 60

let rec wide_support w t =
  let m = Ints.get w.nodes (5*t+4) in
  if m land S.beyond = 0 then m else begin
    (* An arena term's id is another term's in the next session. *)
    let wides = if t < w.store.terms then w.wides else w.arena_wides in
    let lo = Int_table.find wides t 0 0 in
    if lo >= 0 then lo lor (Int_table.find wides t 1 0 lsl 30) else begin
      let node k = Ints.get w.nodes (5*t+k) in
      let k = node 0 land 15 in
      let under x =
        if x land wide_beyond <> 0 then ((x land (wide_beyond - 1)) lsr 1) lor wide_beyond lor (1 lsl 59)
        else x lsr 1 in
      let r =
        if k = S.bound then (let i = node 1 in if i >= 60 then wide_beyond else 1 lsl i)
        else if k = S.app then wide_support w (node 1) lor wide_support w (node 2)
        else if k = S.lam || k = S.pi then wide_support w (node 1) lor under (wide_support w (node 2))
        else if k = S.let_ then
          wide_support w (node 1) lor wide_support w (node 2) lor under (wide_support w (node 3))
        else if k = S.proj then wide_support w (node 3)
        else 0 in
      Int_table.add wides t 0 0 (r land ((1 lsl 30) - 1));
      Int_table.add wides t 1 0 (r lsr 30);
      r
    end
  end

(* The frame of [range] values a term with this support reads, in [env]
   extended by the values in stack slots first to stop-1 (the last one
   innermost), with the placeholder in every slot it does not read. *)
let frame_of w env first stop range support =
  slot_room w range;
  let at = get_nslots w and n = stop - first in
  let hole = dummy w in
  for i = 0 to range - 1 do
    Ints.set w.slots (at + range - 1 - i)
      (if support land (1 lsl i) = 0 then hole
       else if i < n then Ints.get w.stack (stop - 1 - i) else lookup w env (i - n))
  done;
  set_nslots w (at + range);
  frame_at w range

(* Trimming past 30 variables, as below with the wide support; past 60
   the environment is kept whole. *)
let wide_trim w env range t =
  if range > 60 then env else begin
    let support = wide_support w t in
    if support land wide_beyond <> 0 then env else begin
      let m = Memo_cache.find w.trims env (64 + range) t in
      if m >= 0 then m else begin
        let r = frame_of w env 0 0 range support in
        Memo_cache.add w.trims env (64 + range) t r; r
      end
    end
  end

let trim w env t =
  let range = Ints.get w.nodes (5*t) lsr S.range_shift and support = Ints.get w.nodes (5*t+4) in
  if range = 0 then 0
  else if range > 30 then wide_trim w env range t
  else begin
    let full = (1 lsl range) - 1 in
    if env_len w env = range && support land full = full then env
    else begin
      let tp = Memo_cache.slot w.trims env range support in
      let m = Memo_cache.find_at w.trims tp env range support in
      if m >= 0 then m else begin
        let r = frame_of w env 0 0 range support in
        Memo_cache.add_at w.trims tp env range support r; r
      end
    end
  end


(* Whether two environments hold the same value for every variable a
   term reads. The support mask says which of the first thirty it reads;
   past them, when it reads any, every variable below its loose range
   is taken to be read. *)
let agree w a b support range =
  a = b || begin
    let ok = ref true and m = ref (support land (S.beyond - 1)) and i = ref 0 in
    (* Past a wide term's range the mask is only an upper bound. *)
    while !ok && !m <> 0 && !i < range do
      if !m land 1 <> 0 && lookup w a !i <> lookup w b !i then ok := false;
      m := !m lsr 1; incr i
    done;
    if support land S.beyond <> 0 then begin
      let i = ref 30 in
      while !ok && !i < range do
        if lookup w a !i <> lookup w b !i then ok := false;
        incr i
      done
    end;
    !ok
  end

let closure w t term env sub = intern w t term env sub (Ints.get w.envs (env_width*env+3) land 1 <> 0)

(* Free variables are reused: going under a binder of the same type
   again yields the same variable unless that one is still in scope,
   so everything learnt about the body the first time still applies. *)
let open_local w ty =
  let rec pick k =
    let v = Int_table.find w.canon ty k 0 in
    if v < 0 then begin
      let serial = w.nfv in
      if serial = Array.length w.fv_ty then begin
        w.fv_ty <- grow w.fv_ty 1 0;
        let live = Bytes.make (Array.length w.fv_ty) '\000' in
        Bytes.blit w.fv_live 0 live 0 serial; w.fv_live <- live
      end;
      w.nfv <- serial + 1;
      w.fv_ty.(serial) <- ty;
      let v = intern w vfvar serial 0 0 true in
      Int_table.add w.canon ty k 0 v; v
    end else if Bytes.get w.fv_live (va w v) <> '\000' then pick (k+1) else v in
  let v = pick 0 in
  Bytes.set w.fv_live (va w v) '\001';
  if w.nlive = Array.length w.live then w.live <- grow w.live 1 0;
  w.live.(w.nlive) <- v; w.nlive <- w.nlive + 1;
  v

(* Scopes nest, so the variable is the innermost one. *)
let close_local w v =
  Bytes.set w.fv_live (va w v) '\000';
  if w.nlive > 0 && w.live.(w.nlive - 1) = v then w.nlive <- w.nlive - 1
  else fail "free variable closed out of order"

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
      while w.nlive > depth do
        w.nlive <- w.nlive - 1;
        Bytes.set w.fv_live (va w w.live.(w.nlive)) '\000'
      done;
      set_sp w (sp);
      if outer = unlimited then (set_budget w (unlimited); -1)
      else begin
        set_budget w (outer - mine);
        if (get_budget w) <= 0 then raise_notrace Out_of_budget else -1
      end

let[@inline] node w t k = Ints.get w.nodes (5*t+k)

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
  let r = field w s i v in
  if r >= 0 then r else intern w vproj s i v (is_open w v)

(* Two terms, each in its environment, that are the same term once
   every free variable is replaced by its value. Nothing is evaluated.
   The same type written at two binder depths is such a pair: its
   indices are shifted and its environments are laid out differently,
   so the two closures are different values that only a comparison
   level by level, under a fresh variable each, would find equal.
   False says nothing; `room` bounds the walk. *)
let rec alike w room t e ts s f ss depth =
  decr room;
  !room >= 0 && begin
    let h = node w t 0 and g = node w s 0 in
    let k = h land 15 in
    k = g land 15 && begin
      if k = S.bound then begin
        let i = node w t 1 and j = node w s 1 in
        if i < depth || j < depth then i = j
        else begin
          let x = lookup w e (i - depth) in
          x = lookup w f (j - depth) && tag w x <> vdummy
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

let rec eval w t env sub =
  let h = node w t 0 in
  let k = h land 15 in
  if k = S.bound then lookup w env (node w t 1) else begin
    count w evals;
    (* Without universe parameters the substitution is irrelevant: drop
       it with a mask, not a branch, which mispredicted on a twelfth of
       all evaluations' mispredictions. *)
    let sub = sub land (- ((h lsr 4) land 1)) in
    if h lsr S.range_shift = 0 then begin
      (* A closed term has one value in a session. A table indexed by
         the term's low bits answers for the ones met lately, constants
         and closures included, without hashing. *)
      let front = w.front and p = 3 * (t land front_mask) in
      if Ints.get front p = t && Ints.get front (p+1) = sub then Ints.get front (p+2)
      else begin
        let r =
          if k = S.app || k = S.let_ || k = S.proj then begin
            (* Applications are kept exactly behind it. *)
            let r = Int_table.find w.closed t sub 0 in
            if r >= 0 then r else begin
              let r = eval_node w t h k 0 sub in
              Int_table.add w.closed t sub 0 r; r
            end
          end else eval_node w t h k 0 sub in
        Ints.set front p t; Ints.set front (p+1) sub; Ints.set front (p+2) r; r
      end
    end
    else begin
      (* An open term has the lossy cache alone: closures included, so
         a lambda met again is one probe, not a trim and a lookup. *)
      let p = Memo_cache.slot w.evals t env sub in
      let r = Memo_cache.find_at w.evals p t env sub in
      if r >= 0 then r else begin
        let r = eval_node w t h k env sub in
        Memo_cache.add_at w.evals p t env sub r; r
      end
    end
  end

and eval_node w t h k env sub =
  if k = S.lam then closure w vlam t (trim w env t) sub
  else if k = S.pi then closure w vpi t (trim w env t) sub
  else if k = S.const then mk_const w (node w t 1) (sub_list w (node w t 2) sub)
  else if k = S.sort then mk_sort w (sub_level w (node w t 1) sub)
  else if k = S.nat then of_z w (S.nat_at w.store w.arena (node w t 1))
  else if k = S.str then of_string w (S.str_at w.store w.arena (node w t 1))
  else begin
    count w eval_misses;
    if k = S.app then begin
      (* Evaluate the whole spine at once. *)
      (* The store keeps the spine length, so one walk evaluates the
         arguments and ends at the head. *)
      let n = node w t 3 in
      let base = reserve w n in
      let u = ref t in
      for i = n - 1 downto 0 do
        (* A bound variable, the commonest argument, is looked up here
           rather than through a call. *)
        let a = node w !u 2 in
        let x = if node w a 0 land 15 = S.bound then lookup w env (node w a 1) else eval w a env sub in
        w.stack.%(base+i) <- x; u := node w !u 1
      done;
      let r = apply_from w (eval w !u env sub) base (base + n) in
      set_sp w (base); r
    end else if k = S.let_ then begin
      let v = eval w (node w t 2) env sub in
      eval w (node w t 3) (bind1 w env (node w t 3) v) sub
    end else proj w (node w t 1) (node w t 2) (eval w (node w t 3) env sub)
  end

and apply w f x =
  let base = reserve w 1 in
  w.stack.%(base) <- x;
  let r = apply_from w f base (base+1) in
  set_sp w (base); r

(* Apply to the arguments in stack slots first to stop-1. A run of
   lambdas takes its arguments with no closure in between, and its body
   reads them from the slots (eval_at): beta makes no environment. A
   recursor rule's right side, a definition's body and a matcher's
   minor premise are all applied this way. *)
and apply_from w f first stop =
  if first >= stop then f
  else if tag w f <> vlam then mk_apps w f first stop
  else begin
    tick w;
    let sub = vc w f in
    let body = ref (node w (va w f) 2) and i = ref (first + 1) in
    while !i < stop && node w !body 0 land 15 = S.lam do body := node w !body 2; incr i done;
    apply_from w (eval_at w !body (vb w f) first !i sub) !i stop
  end

(* A term in [env] extended by the values in stack slots first to
   stop-1, the last one innermost, evaluated without making that
   environment where it is not needed: a variable is one read of the
   slots or of env, a closed term needs no environment, an application
   evaluates its spine the same way, and a binder's closure gets its
   frame straight from the slots. Only a let or a binder over more than
   thirty variables is evaluated in the environment, made by bind. *)
and eval_at w t env first stop sub =
  let h = node w t 0 in
  let k = h land 15 in
  if k = S.bound then begin
    let i = node w t 1 and n = stop - first in
    if i < n then w.stack.%(stop - 1 - i) else lookup w env (i - n)
  end
  else if h lsr S.range_shift = 0 then eval w t 0 sub
  else if k = S.app then begin
    count w evals; count w eval_misses;
    let n = node w t 3 in
    let base = reserve w n in
    let u = ref t in
    for i = n - 1 downto 0 do
      let x = eval_at w (node w !u 2) env first stop sub in
      w.stack.%(base+i) <- x; u := node w !u 1
    done;
    let r = apply_from w (eval_at w !u env first stop sub) base (base + n) in
    set_sp w (base); r
  end
  else if (k = S.lam || k = S.pi) && h lsr S.range_shift <= 30 then begin
    count w evals;
    let frame = frame_of w env first stop (h lsr S.range_shift) (node w t 4) in
    closure w (if k = S.lam then vlam else vpi) t frame (sub land (- ((h lsr 4) land 1)))
  end
  else if k = S.proj then proj w (node w t 1) (node w t 2) (eval_at w (node w t 3) env first stop sub)
  else eval w t (bind w env t first stop) sub

(* Apply a function to the arguments of an application. *)
let apply_spine w f v =
  let base = spread w v in
  let r = apply_from w f base (get_sp w) in
  set_sp w (base); r

let const_type w n ls = eval w w.store.decls.(n).ty 0 (sub_of w n ls)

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

let structure_like w n =
  n >= 0 && match w.store.decls.(n).kind with
  | S.Induct { ctors = [|_|]; recursive = false; indices = 0; _ } -> true
  | _ -> false

let pi_dom w p = eval w (node w (va w p) 1) (vb w p) (vc w p)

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

and reduce_proj w p =
  let s = va w p and i = vb w p in
  let x = whnf w (vc w p) in
  let x = if tag w x = vstr then whnf w (str_ctor w x) else x in
  field w s i x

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

and reduce_rec w v h params indices prefix k rules major_ind =
  let pos = prefix + indices in
  if vc w v <= pos then -1 else begin
    tick w;
    let base = spread w v in
    let stop = (get_sp w) in
    (* The rule's right-hand side takes the parameters, motives and
       minor premises, then the fields, then what follows the major. *)
    let fire i field =
      let r = rules.(i) in
      let rhs = eval w r.S.rhs 0 (sub_of w (va w h) (vb w h)) in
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
    let m = whnf w major in
    let m = match tag w m with
      | t when t = vnat || t = vbig -> nat_ctor w m
      | t when t = vstr -> whnf w (str_ctor w m)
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
          let at t = eval_at w t 0 base (base + m.arity) sub in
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
        let r = reduce_nat w c in
        let r = if r >= 0 then r else unfold w c in
        if r < 0 then begin v := c; more := false end else v := r
      end
    done;
    Ints.set w.vals (val_width*v0+whnf_memo) !v; !v
  end

(* Native arithmetic on literals. Primitive.check has compared the
   definitions with the pinned ones before any of this is trusted. *)
and reduce_nat w v =
  if tag w v <> vapp then -1 else
  let h = va w v in
  if tag w h <> vconst then -1 else
  let n = va w h in
  if vc w v = 1 && n = w.store.known.nat_succ then begin
    let x = whnf w (arg w v 0) in
    if is_lit w x then of_z w (Natural.succ (to_z w x)) else -1
  end else if vc w v = 2 then begin
    match Array.unsafe_get w.store.ops n with
    | None -> -1
    | Some op ->
        let x = whnf w (arg w v 0) in
        if not (is_lit w x) then -1 else
        let y = whnf w (arg w v 1) in
        if not (is_lit w y) then -1 else
        match op with
        | Primitive.Number f -> of_z w (f (to_z w x) (to_z w y))
        | Predicate f ->
            let k = w.store.known in
            if f (to_z w x) (to_z w y) then known w k.bool_true "Bool.true"
            else known w k.bool_false "Bool.false"
  end else -1

(* The definition a value's head would unfold to, or -1 with no rank. *)
and rank w v =
  let h = head w v in
  if tag w h <> vconst then -1 else
  match w.store.decls.(va w h).kind with
  | S.Defn d -> d.rank
  | S.Thm _ -> 0
  | _ -> -1

and unfold w v =
  let h = head w v in
  if tag w h <> vconst then -1 else
  let n = va w h in
  let kind = w.store.decls.(n).kind in
  match kind with
  | S.Defn _ | S.Thm _ -> begin
    let m = Ints.get w.vals (val_width*v+unfold_memo) in
    if m >= 0 then m else begin
      tick w; count w unfoldings;
      let r = if tag w v <> vapp then -1 else match w.store.cases.(n) with
        | Some c -> cases w v c
        | None -> match w.store.matchers.(n) with Some m -> matcher w v n m | None -> -1 in
      let r = if r >= 0 then r else begin
        let body = match kind with S.Defn d -> d.value | S.Thm p -> proof w p | _ -> assert false in
        let f = eval w body 0 (sub_of w n (vb w h)) in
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
  let t = va w p in
  let env = bind1 w (vb w p) (node w t 2) x in
  if tag w p = vpi then eval w (node w t 2) env (vc w p)
  else begin
    let body = node w t 2 in
    let h = node w body 0 in
    let cached =
      if vc w p <> 0 then -1
      else Memo_cache.find w.infers body (if h lsr S.range_shift = 0 then 0 else env)
          (ikey w h) in
    if cached >= 0 then cached else type_of w (eval w body env (vc w p))
  end

(* The type of a value that is already known to be well typed. *)
and type_of w v =
  let m = Ints.get w.vals (val_width*v+type_memo) in
  if m >= 0 then m else begin
    let t = tag w v in
    let r =
      if t = vapp then apply_type w (type_of w (va w v)) v 0
      else if t = vfvar then w.fv_ty.(va w v)
      else if t = vconst then const_type w (va w v) (vb w v)
      else if t = vlam then intern w vpit (va w v) (vb w v) (vc w v) (is_open w v)
      else if t = vsort then mk_sort w (lsucc w (va w v))
      else if t = vnat || t = vbig then known w w.store.known.nat "Nat"
      else if t = vstr then known w w.store.known.string "String"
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
   function type's Pi chain with one environment push per argument,
   evaluating only the final codomain. An argument its codomain does
   not mention is replaced by the placeholder. *)
and apply_type w ty v i =
  if i = vc w v then ty else begin
    let p = ensure_pi w ty in
    if tag w p = vpit then apply_type w (pi_apply w p (arg w v i)) v (i+1)
    else begin
      let body = node w (va w p) 2 in
      apply_chain w body (bind1 w (vb w p) body (arg w v i)) (vc w p) v (i+1)
    end
  end

and apply_chain w t env sub v i =
  if i = vc w v then eval w t env sub
  else if node w t 0 land 15 = S.pi then begin
    let body = node w t 2 in
    apply_chain w body (bind1 w env body (arg w v i)) sub v (i+1)
  end else apply_type w (eval w t env sub) v i

and proj_type w s i x tx check =
  let ty = whnf w tx in
  let h = head w ty in
  let bad () = fail "invalid projection %s.%d" (if s < 0 then "?" else w.store.decls.(s).name) i in
  if s < 0 || tag w h <> vconst || va w h <> s then bad ();
  match w.store.decls.(s).kind with
  | S.Induct { ctors = [|c|]; params; indices; _ } when nargs w ty = params + indices ->
      (match w.store.decls.(c).kind with
       | S.Ctor k when i >= 0 && i < k.fields -> ()
       | _ -> bad ());
      let prop = check && is_prop w ty in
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
    let m = Int_table.find w.equal lo hi 0 in
    if m >= 0 then m = 1 else begin
      tick w; count w comparison_misses;
      if tracing then begin
        let d v =
          let h = head w v and n = if tag w v = vapp then vc w v else 0 in
          if tag w h = vconst then Printf.sprintf "%s/%d" w.store.decls.(va w h).name n
          else [|"Sort";"Nat";"NatBig";"Str";"Lam";"Pi";"PiTyped";"Const";"FVar";"Proj";"App";"Dummy"|].(tag w v) in
        let x = d a and y = d b in
        let x,y = if x <= y then x,y else y,x in
        Printf.eprintf "DQ %s = %s %d %d\n" x y (min a b) (max a b)
      end;
      let r = defeq_core w a b in
      Int_table.add w.equal lo hi 0 (if r then 1 else 0);
      r
    end
  end

(* 1 yes, 0 no, -1 undecided. *)
and quick w a b =
  let s = tag w a and t = tag w b in
  if s = t && (s = vlam || s = vpi)
     && alike w (ref 256) (va w a) (vb w a) (vc w a) (va w b) (vb w b) (vc w b) 0 then 1
  else if s = vlam && t = vlam then (if binding w a b then 1 else 0)
  else if (s = vpi || s = vpit) && (t = vpi || t = vpit) then (if binding w a b then 1 else 0)
  else if s = vsort && t = vsort then (if level_eq w (va w a) (va w b) then 1 else 0)
  else if (s = vnat || s = vbig || s = vstr) && (t = vnat || t = vbig || t = vstr) then 0
  else -1

and instantiate w f x = if tag w f = vlam then apply w f x else pi_apply w f x

(* Two lambdas, or two function types: domains, then bodies at a shared
   free variable. While both bodies are binders of the same kind the two
   closures are walked as terms and environments, and a value is made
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
      let tt = ref (va w !t) and te = ref (vb w !t) and tsub = vc w !t in
      let st = ref (va w !s) and se = ref (vb w !s) and ssub = vc w !s in
      let walking = ref true in
      while !result < 0 && !walking do
        let dt = eval w (node w !tt 1) !te tsub and ds = eval w (node w !st 1) !se ssub in
        if dt <> ds && not (defeq w dt ds) then result := 0
        else begin
          let tb = node w !tt 2 and sb = node w !st 2 in
          let tr = node w tb 4 land 1 <> 0 and sr = node w sb 4 land 1 <> 0 in
          let x = if tr || sr then open_local w ds else dummy w in
          te := bind1 w !te tb x;
          se := bind1 w !se sb x;
          if node w tb 0 land 15 = kind && node w sb 0 land 15 = kind then begin tt := tb; st := sb end
          else begin
            t := eval w tb !te tsub; s := eval w sb !se ssub; walking := false
          end
        end
      done
    end;
    if !result < 0 then begin
      let binder v = let g = tag w v in g = vpi || g = vpit in
      let same = if lam then tag w !t = vlam && tag w !s = vlam else binder !t && binder !s in
      if not same then result := (if defeq w !t !s then 1 else 0)
    end
  done;
  while w.nlive > depth do close_local w w.live.(w.nlive - 1) done;
  !result = 1

and defeq_core w a b =
  let q = quick w a b in
  if q >= 0 then q = 1 else
  let k = w.store.known in
  if k.bool_true >= 0 && tag w b = vconst && va w b = k.bool_true && not (is_open w a)
     && whnf w a = b then true else
  (* Two applications of one definition to arguments that agree are
     equal whatever it unfolds to. Try that first, within a budget. *)
  if same_head w a b && probe_args w a b then true else
  let a' = whnf_core w a and b' = whnf_core w b in
  if a' <> a || b' <> b then defeq w a' b' else
  if not (surely_data w a) && is_prop w (type_of w a) then defeq w (type_of w a) (type_of w b) else
  lazy_delta w a b

and same_head w a b =
  tag w a = vapp && tag w b = vapp && vc w a = vc w b && begin
    let f = va w a and g = va w b in
    tag w f = vconst && tag w g = vconst && va w f = va w g
    && (match w.store.decls.(va w f).kind with S.Defn _ -> true | _ -> false)
    && list_eq w (vb w f) (vb w g)
  end

(* The pair is remembered when the arguments are not found equal. *)
and probe_args w a b =
  let lo = min a b and hi = max a b in
  Int_table.find w.equal lo hi 1 < 0 && begin
    let steps = match w.store.decls.(va w (va w a)).kind with
      | S.Defn { rank; _ } when rank < max_int -> 16384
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
  t = vsort || t = vpi || t = vpit || t = vnat || t = vbig || t = vstr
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
  let mask = if tag w h = vconst then relevant w (va w h) n else -1 in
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
      | S.Defn { value; _ } when w.store.ops.(c) = None -> value
      | S.Thm p -> proof w p
      | _ -> -1 in
    if value >= 0 then begin
      let body = ref value and taken = ref 0 in
      while !taken < k && node w !body 0 land 15 = S.lam do body := node w !body 2; incr taken done;
      let support = node w !body 4 in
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
        let support = node w dom 4 in
        let compared = ref (support land S.beyond = 0) in
        for j = 0 to 29 do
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

(* While one side is unfolded through regular definitions, up to four
   of its earlier forms are kept, each with the side it came from. When
   the other side lands on the head of one of them, that form reduces
   to the side it came from, so equal arguments settle the comparison
   (nano-lean's met_past, as slean has it). *)
and delta_loop w t s past =
  let o = nat_offset w t s in
  if o >= 0 then o = 1 else
  let rt = if is_open w t then -1 else reduce_nat w t in
  if rt >= 0 then defeq w rt s else
  let rs = if is_open w s then -1 else reduce_nat w s in
  if rs >= 0 then defeq w t rs else
  if past <> [] && met_past w t s past then true else
  let dt = rank w t and ds = rank w s in
  if dt < 0 && ds < 0 then finish w t s else begin
    let next t s past =
      t = s || (match quick w t s with
        | 1 -> true | 0 -> false | _ -> delta_loop w t s past) in
    let keep right v d past =
      if d > 0 && d < max_int && tag w v = vapp && List.length past < 4 then (right,v) :: past else past in
    if ds < 0 then next (whnf_core w (unfold w t)) s past
    else if dt < 0 then next t (whnf_core w (unfold w s)) past
    else if dt > ds then next (whnf_core w (unfold w t)) s (keep false t dt past)
    else if ds > dt then next t (whnf_core w (unfold w s)) (keep true s ds past)
    else if same_head w t s
            && (if dt > 0 && dt < max_int then untried w t s && (same_args w t s || (tried w t s; false))
                else probe_args w t s)
    then true
    else next (whnf_core w (unfold w t)) (whnf_core w (unfold w s)) past
  end

and met_past w t s past =
  List.exists (fun (right,p) ->
    let cur = if right then t else s in
    tag w cur = vapp && vc w cur = vc w p
    && (let f = va w cur and g = va w p in
        tag w f = vconst && tag w g = vconst && va w f = va w g && list_eq w (vb w f) (vb w g))
    && untried w cur p
    && (attempt w 1024 (fun () -> same_args w cur p) = 1 || (tried w cur p; false))) past

and untried w t s = Int_table.find w.equal (min t s) (max t s) 1 < 0
and tried w t s = Int_table.add w.equal (min t s) (max t s) 1 0

and finish w t s =
  let a = tag w t and b = tag w s in
  (a = vconst && b = vconst && va w t = va w s && list_eq w (vb w t) (vb w s))
  || (a = vproj && b = vproj && va w t = va w s && vb w t = vb w s && defeq w (vc w t) (vc w s))
  || (a = vapp && b = vapp && vc w t = vc w s && defeq w (va w t) (va w s) && same_args w t s)
  || eta w t s || eta w s t
  || eta_struct w t s || eta_struct w s t
  || (a = vstr && b <> vstr && defeq w (str_ctor w t) s)
  || (b = vstr && a <> vstr && defeq w t (str_ctor w s))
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
  | S.Ctor k when nargs w s = k.params + k.fields && structure_like w k.parent ->
      defeq w (type_of w t) (type_of w s) && begin
        let ok = ref true and i = ref 0 in
        while !ok && !i < k.fields do
          ok := defeq w (proj w k.parent !i t) (arg w s (k.params + !i)); incr i
        done;
        !ok
      end
  | _ -> false

and unit_like w t s =
  let ty = type_of w t in
  let h = head w (whnf w ty) in
  tag w h = vconst && match w.store.decls.(va w h).kind with
  | S.Induct { ctors = [|c|]; recursive = false; indices = 0; _ } ->
      (match w.store.decls.(c).kind with
       | S.Ctor { fields = 0; _ } -> defeq w ty (type_of w s)
       | _ -> false)
  | _ -> false

(* Check a term of the declaration being added in an environment of
   values for its bound variables, and return its type. *)
let rec infer w t env =
  let h = node w t 0 in
  let env = if h lsr S.range_shift = 0 then 0 else env in
  let k = h land 15 in
  if k = S.bound then type_of w (lookup w env (node w t 1)) else
  let key = ikey w h in
  count w infers;
  let ip = Memo_cache.slot w.infers t env key in
  let m = Memo_cache.find_at w.infers ip t env key in
  if m >= 0 then m else
  (* Behind the lossy cache, everything checked in this session. A
     large declaration checks the same subterms many times over, and
     far more of them than the cache holds. *)
  (* An open application checked before in an environment that agrees
     with this one on every variable it reads has the same type. *)
  (* seen_in and seen_ty are the same size, so one slot serves both. *)
  let sp = Memo_cache.slot w.seen_in t key 0 in
  let before = if env <> 0 then Memo_cache.find_at w.seen_in sp t key 0 else -1 in
  let known =
    if before >= 0 && agree w before env (node w t 4) (h lsr S.range_shift)
    then Memo_cache.find_at w.seen_ty sp t key 0 else -1 in
  if known >= 0 then begin Memo_cache.add_at w.infers ip t env key known; known end
  else begin
    tick w; count w infer_misses;
    let r =
      if k = S.app then begin
        (* Check the whole spine against the Pi chain of the head's type;
           the store keeps the spine's length. *)
        let n = node w t 3 in
        let base = reserve w n in
        let u = ref t in
        for i = n - 1 downto 0 do w.stack.%(base+i) <- node w !u 2; u := node w !u 1 done;
        let r = check_args w (infer w !u env) env base (base + n) in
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
        let env = trim w env t in
        ignore (ensure_sort w (infer w (node w t 1) env));
        let x = open_local w (eval w (node w t 1) env 0) in
        ignore (infer w (node w t 2) (bind1 w env (node w t 2) x));
        close_local w x;
        closure w vpit t env 0
      end else if k = S.pi then begin
        let u = ensure_sort w (infer w (node w t 1) env) in
        let x = open_local w (eval w (node w t 1) env 0) in
        let v = ensure_sort w (infer w (node w t 2) (bind1 w env (node w t 2) x)) in
        close_local w x;
        mk_sort w (limax w u v)
      end else if k = S.let_ then begin
        ignore (ensure_sort w (infer w (node w t 1) env));
        let tv = infer w (node w t 2) env in
        if not (defeq w tv (eval w (node w t 1) env 0)) then fail "type mismatch in a let";
        infer w (node w t 3) (bind1 w env (node w t 3) (eval w (node w t 2) env 0))
      end else if k = S.sort then begin
        validate w (node w t 1);
        mk_sort w (lsucc w (sub_level w (node w t 1) 0))
      end else if k = S.proj then begin
        let tx = infer w (node w t 3) env in
        proj_type w (node w t 1) (node w t 2) (eval w (node w t 3) env 0) tx true
      end else begin
        let n,what = if k = S.nat then w.store.known.nat,"Nat" else w.store.known.string,"String" in
        if n < 0 || w.store.decls.(n).line >= w.limit then fail "%s is not declared" what;
        if k = S.nat then ignore (Natural.bounded (S.nat_at w.store w.arena (node w t 1)))
        else if not (String.is_valid_utf_8 (S.str_at w.store w.arena (node w t 1))) then
          fail "invalid UTF-8 in string literal";
        mk_const w n 0
      end in
    Memo_cache.add_at w.infers ip t env key r;
    if env <> 0 then begin
      Memo_cache.add_at w.seen_in sp t key 0 env; Memo_cache.add_at w.seen_ty sp t key 0 r
    end;
    r
  end

(* Whether a term has the given type. *)
and check_arg w x env ty =
  if node w x 0 land 15 = S.lam && tag w ty = vpi then check_lam w x env ty
  else defeq w (infer w x env) ty

(* A lambda against a function type, binder by binder: each binder's
   type must be a type equal to the expected domain, and the body must
   have the codomain at the same variable. This decides what inferring
   the lambda's type and comparing it would, without making that type.
   The expected type's Pi chain is walked as a term and an environment. *)
and check_lam w t env want =
  let depth = w.nlive in
  let t = ref t and env = ref (trim w env t) in
  let want = ref want and ok = ref true in
  while !ok && node w !t 0 land 15 = S.lam && tag w !want = vpi do
    let p = !want in
    let wt = ref (va w p) and wenv = ref (vb w p) and ws = vc w p in
    let wd = ref (pi_dom w p) and walking = ref true in
    while !ok && !walking do
      let dom = node w !t 1 in
      ignore (ensure_sort w (infer w dom !env));
      let d = eval w dom !env 0 in
      if not (defeq w d !wd) then ok := false
      else begin
        let x = open_local w d in
        env := bind1 w !env (node w !t 2) x;
        let wbody = node w !wt 2 in
        wenv := bind1 w !wenv wbody x;
        t := node w !t 2;
        if node w wbody 0 land 15 = S.pi && node w !t 0 land 15 = S.lam then begin
          wt := wbody; wd := eval w (node w wbody 1) !wenv ws
        end else begin
          want := eval w wbody !wenv ws; walking := false
        end
      end
    done
  done;
  let r = !ok && check_arg w !t !env !want in
  while w.nlive > depth do close_local w w.live.(w.nlive - 1) done;
  r

(* The type on record for an application node, or -1. *)
(* The argument terms are in stack slots i to stop-1. *)
and check_args w ty env i stop =
  if i = stop then ty else begin
    let p = ensure_pi w ty in
    let x = w.stack.%(i) in
    if not (check_arg w x env (pi_dom w p)) then fail "type mismatch in an application";
    if tag w p = vpit then begin
      check_args w (pi_apply w p (eval w x env 0)) env (i+1) stop
    end else begin
      let body = node w (va w p) 2 in
      let vals = reserve w (stop - i) in
      w.stack.%(vals) <- (if node w body 4 land 1 <> 0 then eval w x env 0 else dummy w);
      let r = check_chain w body (vb w p) (vc w p) env vals (vals + 1) (i+1) stop in
      set_sp w vals; r
    end
  end

(* The rest of a Pi chain, the term [t] in [tenv] extended by the
   arguments' values in stack slots vals to top-1, against the argument
   terms in slots i to stop-1. Its domains and codomain are evaluated by
   eval_at, so no environment is made an argument. *)
and check_chain w t tenv sub env vals top i stop =
  if i = stop then eval_at w t tenv vals top sub
  else if node w t 0 land 15 = S.pi then begin
    let x = w.stack.%(i) in
    if not (check_arg w x env (eval_at w (node w t 1) tenv vals top sub)) then
      fail "type mismatch in an application";
    let body = node w t 2 in
    w.stack.%(top) <- (if node w body 4 land 1 <> 0 then eval w x env 0 else dummy w);
    check_chain w body tenv sub env vals (top + 1) (i+1) stop
  end else check_args w (eval_at w t tenv vals top sub) env i stop

and validate w l =
  if l <> 0 then begin
    let level = S.level_at w.store w.arena l in
    let k = level 0 in
    if k = S.param then begin
      if not (Array.mem (level 1) w.params) then
        fail "undeclared universe %s" (S.param_at w.store w.arena (level 1))
    end else begin
      validate w (level 1);
      if k <> S.succ then validate w (level 2)
    end
  end


(* Start on a declaration: no locals in scope, and only what was
   declared before it visible. Its type must be a type. *)
let start w ~fuel (d : S.decl) =
  if (get_nvals w) > w.session then reset w;
  while w.nlive > 0 do
    w.nlive <- w.nlive - 1;
    Bytes.set w.fv_live (va w w.live.(w.nlive)) '\000'
  done;
  set_budget w (unlimited);
  w.mode <- d.safety;
  set_sp w (0); set_fuel w (min fuel unlimited); w.limit <- d.line; w.scope <- d.scope; w.params <- d.params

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
    if not (check_arg w v 0 (eval w d.ty 0 0)) then fail "type mismatch for %s" d.name in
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
      let prefix,rest = binders w (eval w d.ty 0 0) r.prefix in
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
   closure's term and the values its environment gives that term. *)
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
            let body = va w v and env = vb w v in
            term body || begin
              let range = node w body 0 lsr S.range_shift in
              let found = ref false and i = ref 0 in
              while not !found && !i < range do
                let x = lookup w env !i in
                if tag w x <> vdummy && value x then found := true;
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
      let ps,rest = binders w (eval w d.ty 0 0) k.params in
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
           let ps,rest = binders w (eval w d.ty 0 0) k.params in
           (* The parameters have the types the inductive type gives them. *)
           let pty = ref (eval w parent.ty 0 0) in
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

(* A block's recursors, without generating them. Lean
   src/kernel/inductive.cpp builds each recursor's type and rules from
   the inductive types and their constructors; here each declared
   recursor's type is walked binder by binder and each rule applied to
   variables, and every part is compared with what the block gives.
   Parts are compared up to definitional equality, which is what makes
   a declared recursor as good as the generated one. *)

type rfield = { field : int; hyps : int array; target : int; rindices : int array }
type rcase = { family : int; ctor : int; fields : int array; result : int array;
               recursive : rfield list }

let apps w f args =
  let base = reserve w (Array.length args) in
  Array.iteri (fun j x -> w.stack.%(base + j) <- x) args;
  let r = mk_apps w f base (base + Array.length args) in
  set_sp w base; r

let elim_name params =
  let rec choose i =
    let p = if i = 0 then "u" else "u_" ^ string_of_int i in
    if List.mem p params then choose (i+1) else p in
  choose 0

(* Whether a value mentions a free variable outside [allowed], looking
   through applications, projections and closures' environments. *)
let foreign_locals w allowed v =
  let seen = Hashtbl.create 16 in
  let rec value v =
    is_open w v && not (Hashtbl.mem seen v) && begin
      Hashtbl.add seen v ();
      let t = tag w v in
      if t = vfvar then not (Array.exists (( = ) v) allowed)
      else if t = vapp then begin
        value (va w v) || begin
          let found = ref false and i = ref 0 in
          while not !found && !i < vc w v do found := value (arg w v !i); incr i done;
          !found
        end
      end
      else if t = vproj then value (vc w v)
      else if t = vlam || t = vpi || t = vpit then begin
        let range = node w (va w v) 0 lsr S.range_shift and env = vb w v in
        let found = ref false and i = ref 0 in
        while not !found && !i < range do
          let x = lookup w env !i in
          if tag w x <> vdummy && value x then found := true;
          incr i
        done;
        !found
      end
      else false
    end in
  value v

type family = { owner : int; levels : int; arguments : int array; findices : int array;
                universe : int; rec_name : string }

let check_recursors w ~fuel i =
  let decls = w.store.decls in
  let d = decls.(i) in
  let all = match d.kind with S.Rec r -> r.all | _ -> invalid_arg "Nbe.check_recursors" in
  start w ~fuel d;
  w.limit <- d.line + 1;
  let members = Array.length all in
  if members = 0 then fail "recursor of no inductive type";
  let main = decls.(all.(0)) in
  let np = match main.kind with S.Induct k -> k.params | _ -> fail "expected an inductive type" in
  let opened = Dynarray.create () in
  let keep xs = Array.iter (Dynarray.add_last opened) xs in
  let own = own_levels w main in
  let mentions v = mentions_block w d.line v in
  let ps,_ = binders w (eval w main.ty 0 0) np in
  keep ps;
  let member c = Array.exists (( = ) c) all in
  let families = Dynarray.create () in
  (* A family: an inductive type at levels, applied to arguments for its
     parameters. Its indices are opened and its sort is read. *)
  let add owner levels arguments rec_name =
    let od = decls.(owner) in
    let nidx,npar = match od.kind with
      | S.Induct k -> k.indices,k.params
      | _ -> fail "expected an inductive type" in
    if npar <> Array.length arguments then fail "bad inductive arity: %s" od.name;
    let ty = ref (const_type w owner levels) in
    Array.iter (fun x -> ty := applied w !ty x) arguments;
    let is,rest = binders w !ty nidx in
    keep is;
    Dynarray.add_last families
      { owner; levels; arguments; findices = is; universe = ensure_sort w rest; rec_name } in
  Array.iter (fun c ->
    let dc = decls.(c) in
    (match dc.kind with
     | S.Induct k when dc.line = d.line && k.params = np && k.all = all && dc.params = main.params -> ()
     | _ -> fail "incorrect inductive metadata for %s" dc.name);
    add c own ps (dc.name ^ ".rec")) all;
  let universe = (Dynarray.get families 0).universe in
  (* Member occurrences take the block's own levels and parameters. *)
  let rec uniform v =
    if mentions v then begin
      let t = tag w v in
      if t = vapp then begin
        let head = va w v in
        if tag w head = vconst && member (va w head) then begin
          if not (list_eq w (vb w head) own) then fail "nonuniform universe levels";
          if vc w v < np then fail "nonuniform parameters";
          for j = 0 to np - 1 do if arg w v j <> ps.(j) then fail "nonuniform parameters" done;
          for j = np to vc w v - 1 do uniform (arg w v j) done
        end else begin
          uniform head;
          for j = 0 to vc w v - 1 do uniform (arg w v j) done
        end
      end
      (* Under a binder: the domain, and the body applied to a variable. *)
      else if t = vlam || t = vpi || t = vpit then begin
        let dom = pi_dom w v in
        uniform dom;
        let x = open_local w dom in
        uniform (if t = vlam then apply w v x else pi_apply w v x);
        close_local w x
      end
      else if t = vproj then uniform (vc w v)
    end in
  (* An occurrence of the block: its family, created for a nested
     occurrence the first time it is met, and its indices. *)
  let resolve v =
    let head = if tag w v = vapp then va w v else v in
    let n = if tag w v = vapp then vc w v else 0 in
    if tag w head <> vconst then fail "invalid recursive occurrence";
    let owner = va w head and levels = vb w head in
    let od = decls.(owner) in
    let npar,nidx,block = match od.kind with
      | S.Induct k -> k.params,k.indices,k.all
      | _ -> fail "invalid recursive occurrence" in
    if n <> npar + nidx then fail "invalid recursive occurrence";
    let arguments = Array.init npar (fun j -> arg w v j) in
    let idx = Array.init nidx (fun j -> arg w v (npar + j)) in
    if Array.exists mentions idx then fail "recursive occurrence in an index";
    let find () =
      let r = ref (-1) in
      Dynarray.iteri (fun j (f : family) ->
        if !r < 0 && f.owner = owner && list_eq w f.levels levels
           && Array.length f.arguments = npar
           && Array.for_all2 (fun a b -> a = b) f.arguments arguments then r := j) families;
      !r in
    let t = find () in
    let t =
      if t >= 0 then t
      else begin
        if member owner then fail "nonuniform parameters";
        if od.line >= d.line || not (Array.exists mentions arguments) then
          fail "invalid recursive application of %s" od.name;
        if Array.exists (foreign_locals w ps) arguments then
          fail "nested parameters depend on local fields of %s" main.name;
        Array.iter uniform arguments;
        Array.iter (fun nested ->
          let k = Dynarray.length families - members + 1 in
          add nested levels arguments (Printf.sprintf "%s.rec_%d" main.name k)) block;
        let t = find () in
        if t < 0 then fail "missing family %s" od.name;
        t
      end in
    t,idx in
  let recursive = ref false and reflexive = ref false in
  let cases = Dynarray.create () in
  let j = ref 0 in
  while !j < Dynarray.length families do
    let f = Dynarray.get families !j in
    if not (level_eq w f.universe universe) then
      fail "mutual universe mismatch for %s" decls.(f.owner).name;
    let ctors = match decls.(f.owner).kind with S.Induct k -> k.ctors | _ -> [||] in
    Array.iteri (fun index ctor ->
      let dc = decls.(ctor) in
      let nf = match dc.kind with
        | S.Ctor k when k.index = index && k.parent = f.owner -> k.fields
        | _ -> fail "wrong constructor metadata for %s" dc.name in
      let ty = ref (const_type w ctor f.levels) in
      Array.iter (fun x -> ty := applied w !ty x) f.arguments;
      let fs,res = binders w !ty nf in
      keep fs;
      let recs = List.filter_map (fun x ->
        let fty = type_of w x in
        let u = ensure_sort w (type_of w fty) in
        if not (level_is_zero w universe || Level.geq (to_level w universe) (to_level w u)) then
          fail "field universe exceeds the inductive's in %s" dc.name;
        if not (mentions fty) then None else begin
          recursive := true;
          if tag w fty = vpi then reflexive := true;
          let hyps = Dynarray.create () in
          let rec open_all v =
            let v = whnf w v in
            if tag w v = vpi || tag w v = vpit then begin
              let h = open_local w (pi_dom w v) in
              Dynarray.add_last hyps h; Dynarray.add_last opened h;
              open_all (pi_apply w v h)
            end else v in
          let res = open_all fty in
          let hyps = Dynarray.to_array hyps in
          if Array.exists (fun h -> mentions (type_of w h)) hyps then
            fail "negative occurrence in %s" dc.name;
          if not (mentions res) then None else begin
            uniform res;
            let target,rindices = resolve res in
            Some { field = x; hyps; target; rindices }
          end
        end) (Array.to_list fs) in
      let res = whnf w res in
      uniform res;
      let t,result = resolve res in
      if t <> !j then fail "bad result for %s" dc.name;
      Dynarray.add_last cases { family = !j; ctor; fields = fs; result; recursive = recs }) ctors;
    incr j
  done;
  let fams = Dynarray.to_array families in
  let m = Array.length fams in
  let nested = m - members in
  let cases = Dynarray.to_array cases in
  Array.iter (fun c -> match decls.(c).kind with
    | S.Induct k when k.recursive = !recursive && k.reflexive = !reflexive && k.nested = nested -> ()
    | _ -> fail "incorrect inductive metadata for %s" decls.(c).name) all;
  let large =
    positive w universe
    || (m = 1 && match cases with
        | [||] -> true
        | [|k|] ->
            Array.for_all (fun x ->
              level_is_zero w (ensure_sort w (type_of w (type_of w x)))
              || Array.exists (( = ) x) k.result) k.fields
        | _ -> false) in
  let kflag = m = 1 && level_is_zero w universe && Array.length cases = 1
              && Array.length cases.(0).fields = 0 in
  let param_names = Array.to_list (Array.map (fun p -> w.store.params.(p)) main.params) in
  let expected_params =
    if large then elim_name param_names :: param_names else param_names in
  let nminors = Array.length cases in
  let motives = Array.make m 0 and minors = Array.make nminors 0 in
  let elim = ref 0 in
  let major_type j =
    let f = fams.(j) in
    apps w (mk_const w f.owner f.levels) (Array.append f.arguments f.findices) in
  let recursor j =
    match Hashtbl.find_opt w.store.ids fams.(j).rec_name with
    | Some x -> x | None -> fail "missing recursor %s" fams.(j).rec_name in
  (* One recursor of the block: type, metadata and rules. *)
  let check_one first j =
    let f = fams.(j) in
    let name = f.rec_name in
    let ri = recursor j in
    let rd = decls.(ri) in
    let rules = match rd.kind with
      | S.Rec rr ->
          if rr.params <> np || rr.indices <> Array.length f.findices || rr.k <> kflag
             || rr.motives <> m || rr.minors <> nminors || rr.prefix <> np + m + nminors
             || rr.all <> all then fail "incorrect recursor metadata for %s" name;
          rr.rules
      | _ -> fail "incorrect recursor kind for %s" name in
    if rd.line <> d.line
       || Array.to_list (Array.map (fun p -> w.store.params.(p)) rd.params) <> expected_params then
      fail "incorrect recursor parameters for %s" name;
    if first then elim := (if large then lvl w S.param rd.params.(0) 0 else 0);
    let rec_levels = own_levels w rd in
    let t = ref (eval w rd.ty 0 0) in
    Array.iter (fun x -> t := applied w !t x) ps;
    (* Motives: a function of a family's indices and an element to a sort. *)
    for g = 0 to m - 1 do
      if first then begin
        let p = ensure_pi w !t in
        let dom = pi_dom w p in
        let v = ref dom in
        Array.iter (fun x -> v := applied w !v x) fams.(g).findices;
        let q = ensure_pi w !v in
        if not (defeq w (pi_dom w q) (major_type g)) then fail "incorrect motive in %s" name;
        let x = open_local w (pi_dom w q) in
        let s = whnf w (pi_apply w q x) in
        close_local w x;
        if tag w s <> vsort || not (level_eq w (va w s) !elim) then fail "incorrect motive in %s" name;
        let mv = open_local w dom in
        Dynarray.add_last opened mv; motives.(g) <- mv;
        t := pi_apply w p mv
      end else t := applied w !t motives.(g)
    done;
    (* Minor premises: one per constructor, over its fields and an
       induction hypothesis per recursive field. *)
    Array.iteri (fun ci (c : rcase) ->
      if first then begin
        let p = ensure_pi w !t in
        let dom = pi_dom w p in
        let v = ref dom in
        Array.iter (fun x -> v := applied w !v x) c.fields;
        let ihs = List.map (fun (rf : rfield) ->
          let q = ensure_pi w !v in
          let e = pi_dom w q in
          let u = ref e in
          Array.iter (fun h -> u := applied w !u h) rf.hyps;
          let expected = apps w motives.(rf.target)
              (Array.append rf.rindices [| apps w rf.field rf.hyps |]) in
          if not (defeq w !u expected) then fail "incorrect minor premise in %s" name;
          let ih = open_local w e in
          v := pi_apply w q ih; ih) c.recursive in
        let cf = fams.(c.family) in
        let intro = apps w (mk_const w c.ctor cf.levels) (Array.append cf.arguments c.fields) in
        let goal = apps w motives.(c.family) (Array.append c.result [| intro |]) in
        if not (defeq w !v goal) then fail "incorrect minor premise in %s" name;
        List.iter (close_local w) (List.rev ihs);
        let nv = open_local w dom in
        Dynarray.add_last opened nv; minors.(ci) <- nv;
        t := pi_apply w p nv
      end else t := applied w !t minors.(ci)) cases;
    (* Indices and the major premise, then the motive applied to them. *)
    Array.iter (fun x -> t := applied w !t x) f.findices;
    let p = ensure_pi w !t in
    if not (defeq w (pi_dom w p) (major_type j)) then fail "incorrect major premise in %s" name;
    let x = open_local w (major_type j) in
    let goal = apps w motives.(j) (Array.append f.findices [| x |]) in
    if not (defeq w (pi_apply w p x) goal) then fail "incorrect recursor type for %s" name;
    close_local w x;
    (* Rules: the minor premise applied to the fields and to the
       recursor at each recursive field. *)
    let own_cases = List.filter (fun (c : rcase) -> c.family = j) (Array.to_list cases) in
    if List.length own_cases <> Array.length rules then fail "incorrect recursor rules for %s" name;
    let prefix = Array.concat [ps; motives; minors] in
    List.iteri (fun k (c : rcase) ->
      let rule = rules.(k) in
      if rule.ctor <> c.ctor || rule.fields <> Array.length c.fields then
        fail "incorrect recursor rules for %s" name;
      closed w rule.rhs;
      let v = ref (eval w rule.rhs 0 0) in
      Array.iter (fun x -> v := apply w !v x) prefix;
      Array.iter (fun x -> v := apply w !v x) c.fields;
      let v = !v in
      let ci = let rec find q = if cases.(q) == c then q else find (q+1) in find 0 in
      let nf = Array.length c.fields and nr = List.length c.recursive in
      let head = if tag w v = vapp then va w v else v in
      let n = if tag w v = vapp then vc w v else 0 in
      if head <> minors.(ci) || n <> nf + nr then
        fail "incorrect recursor rules for %s" name;
      Array.iteri (fun q x -> if not (defeq w (arg w v q) x) then fail "incorrect recursor rules for %s" name) c.fields;
      List.iteri (fun q (rf : rfield) ->
        let b = ref (arg w v (nf + q)) in
        Array.iter (fun h -> b := apply w !b h) rf.hyps;
        let expected = apps w (mk_const w (recursor rf.target) rec_levels)
            (Array.concat [prefix; rf.rindices; [| apps w rf.field rf.hyps |]]) in
        if not (defeq w !b expected) then fail "incorrect recursor rules for %s" name) c.recursive)
      own_cases in
  for j = 0 to m - 1 do check_one (j = 0) j done;
  for k = Dynarray.length opened - 1 downto 0 do close_local w (Dynarray.get opened k) done
