(* Lean_obj: constructors built at run time have the layout compiled code
   gives them, survive collections, and are told apart from host values. *)
open Leanox
module L = Lean_obj

(* As tools/ir_aot declares a constructor with two objects and one word. *)
type s_2_1 = Host_tag of { host : Obj.t } | S0 of { o0 : L.t; o1 : L.t; mutable w0 : int64_u } | S1 of { o0 : L.t; o1 : L.t; mutable w0 : int64_u }
external box64 : int64_u -> int64 = "%box_int64"
external unbox64 : int64 -> int64_u = "%unbox_int64"
type L.host += Cell of L.t ref

let check what b = if not b then (prerr_endline ("FAIL: " ^ what); exit 1)

(* Lean permits one more object than fits in a mixed block's prefix.
   Every pointer must survive promotion and the collector must skip
   the raw words, even when a word resembles a pointer. *)
let check_wide n =
  let v = L.map_ctor 0 (Array.init n Fun.id) ~words:2
      (fun i -> L.repr (string_of_int i)) in
  check "wide shape" (L.objects v = n && L.words v = 2 && L.kind v = L.Ctor);
  check "initially zero" (L.word v 0 = 0L && L.word v 1 = 0L && L.id v = 0);
  L.set_word_at v 0 0x1234_5678_9abc_def0L;
  L.set_scalar v 10 2 0xabcdL;
  check "claim wide" (L.claim v 42 = 42);
  Gc.full_major ();
  L.set_field v (n-1) (L.repr (string_of_int n));
  Gc.compact ();
  for i = 0 to n - 1 do
    check "wide field" ((L.obj (L.field v i) : string) = string_of_int (if i = n-1 then n else i))
  done;
  check "wide word" (L.word v 0 = 0x1234_5678_9abc_def0L);
  check "wide scalar" (L.get_scalar v 10 2 = 0xabcdL);
  check "wide identity" (L.id v = 42 && L.claim v 77 = 42)

type Ir_value.foreign += Token

(* Host payloads occupy an ordinary scanned block, even for floats.
   The IR differential suite also exercises mapped region objects. *)
let check_hosts () =
  let open Ir_value in
  let cases = [
    "float", of_float 1.25;
    "integer", Integer.of_z (Z.shift_left Z.one 32);
    "array", of_array [|unit|];
    "byte array", of_bytes "bytes";
    "closure", closure (Host (fun _ -> unit)) 1 [];
    "reference", of_ref unit;
    "thunk", of_thunk (lazy unit);
    "host object", of_foreign Token
  ] in
  let verify (name,v) =
    check name (kind v = name && not (is_ctor v));
    let wrapped = map_ctor 0 [|v|] ~words:0 Fun.id in
    check "wrapped host" (is_ctor wrapped && kind wrapped = "constructor") in
  List.iter verify cases;
  Gc.compact ();
  List.iter verify cases

(* All contenders reach the same suspended computation before it
   finishes. A plain Lazy.force raises Undefined for the other domains. *)
let check_shared_thunk () =
  let open Ir_value in
  let count = 4 in
  let calls = Atomic.make 0 and entered = Atomic.make 0 in
  let thunk = of_thunk (lazy (
    Atomic.incr calls;
    while Atomic.get entered<count do Domain.cpu_relax () done;
    unit)) in
  let spawn = (Domain.spawn [@alert "-do_not_spawn_domains-unsafe_multidomain"]) in
  let jobs = Array.init count (fun _ -> spawn (fun () ->
    Atomic.incr entered;
    force thunk)) in
  Array.iter (fun job -> check "shared thunk value" (Domain.join job == unit)) jobs;
  check "thunk evaluated once" (force thunk == unit && Atomic.get calls=1)

let () =
  check_shared_thunk ();
  check_hosts ();
  List.iter check_wide [254;255];
  let name = L.repr "part" in
  let built = L.ctor 1 [|L.box0; name|] 1 in
  L.set_word_at built 0 0x1234_5678_9abc_def0L;
  let compiled = L.repr (S1 { o0 = L.box0; o1 = name; w0 = unbox64 0x1234_5678_9abc_def0L }) in
  let garbage = ref [] in
  for i = 1 to 100_000 do garbage := L.repr (i, [i]) :: !garbage; if i mod 20_000 = 0 then Gc.full_major () done;
  Gc.compact ();
  List.iter (fun v ->
    check "tag" (L.tag v = 1);
    check "objects" (L.objects v = 2);
    check "field" ((L.obj (L.field v 1) : string) = "part");
    check "word" (L.word v 0 = 0x1234_5678_9abc_def0L);
    check "kind" (L.kind v = L.Ctor)) [built; compiled];
  (match (L.obj built : s_2_1) with
   | S1 r -> check "read as compiled" (box64 r.w0 = 0x1234_5678_9abc_def0L)
   | S0 _ | Host_tag _ -> check "compiled tag" false);
  check "boxed word" (L.unbox_word (L.box_word (-1L)) = -1L);
  check "host" (L.kind (L.repr (Cell (ref L.box0))) = L.Host);
  check "ctor not host" (L.kind (L.ctor 0 [|L.box0|] 0) = L.Ctor);
  (* Indices 0 and 242 come from Ctor_shapes, 243 from the C stub; each
     is its index plus one as a block tag, never a host's 0. *)
  List.iter (fun i ->
    let v = L.ctor i [|L.box0|] 1 in
    check "index round trip" (L.tag v = i && L.kind v = L.Ctor && not (L.is_host v)
                              && L.block_tag v = i + 1 && L.objects v = 1 && L.words v = 1))
    [0; 1; 242; 243];
  check "ctor of a host not host" (L.kind (L.ctor 0 [|L.repr (Cell (ref L.box0))|] 0) = L.Ctor);
  check "nat" (L.kind (L.repr (Z.pow (Z.of_int 2) 100)) = L.Nat);
  check "scalar" (L.kind (L.ctor 3 [||] 0) = L.Scalar);
  check "string" (L.kind name = L.String);
  (* Scalars packed by byte offset, and the identity word after them. *)
  let v = L.ctor 2 [|name|] 2 in
  L.set_scalar v 0 8 (-1L); L.set_scalar v 8 4 0xdead_beefL; L.set_scalar v 12 2 0x1234L; L.set_scalar v 14 1 0xffL;
  check "words" (L.words v = 2);
  check "scalar widths" (L.get_scalar v 8 4 = 0xdead_beefL && L.get_scalar v 12 2 = 0x1234L
                         && L.get_scalar v 14 1 = 0xffL && L.get_scalar v 0 8 = -1L);
  check "packed word" (L.word v 1 = 0xff12_34de_adbe_efL);
  check "identity unclaimed" (L.id v = 0);
  check "identity claimed" (L.claim v 44 = 44 && L.claim v 52 = 44 && L.id v = 44);
  check "identity apart from scalars" (L.word v 1 = 0xff12_34de_adbe_efL);
  Gc.compact ();
  check "identity survives" (L.id v = 44 && (L.obj (L.field v 0) : string) = "part");
  ignore (Sys.opaque_identity !garbage);
  print_endline "lean_obj: ok"
