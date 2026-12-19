(* Nonconsecutive variable IDs and overlapping source and destination
   slots. A compiler may optimize these examples away in a Lean probe. *)
open Leanox
open Ir

let param x = {x;borrow=false;ty=Object}

let fixture () =
  let program = Ir_eval.link ~jobs:1 [] in
  let machine = Ir_eval.machine ~fuel:100 program in
  let define id params body =
    Ir_eval.define program {id;params;result=Object;code=Some body;symbol=None} in
  machine,define

(* A tail call rotates two parameters and reads the new flag from a
   local slot. The fused call costs one step, just like any Tail. *)
let () =
  let machine,define = fixture () in
  let loop id args =
    let stop = {name="Stop";cidx=0;size=0;usize=0;ssize=0} in
    let again = Let (9,Object,Num Z.zero,Let (10,Object,Fap (id,args),Ret (Var 10))) in
    define id [:param 1;param 4;param 7:]
      (Case ("Flag",1,Object,[:Alt (stop,Ret (Var 7));Default again:]));
    fun fuel ->
      machine.fuel <- fuel;
      Ir_eval.call machine id (List.map Ir_value.of_int [1;17;42]) in
  let rotate = loop "rotate" [:Var 9;Var 7;Var 4:] in
  assert (Ir_value.to_int (rotate 5) = 17 && machine.fuel = 0);
  let reject f message =
    match f () with
    | exception Failure msg -> assert (msg = message)
    | _ -> failwith ("expected " ^ message) in
  reject (fun () -> rotate 4) "IR step budget exhausted";
  let bad = loop "badRecursion" [:Var 9;Var 4:] in
  reject (fun () -> bad 5) "IR arity mismatch for badRecursion"

(* A local created on the first iteration must be collectible on entry
   to the second, before that iteration overwrites any local slot. *)
let () =
  let machine,define = fixture () in
  let weak = Weak.create 1 in
  let allocated = ref false in
  let primitive name run =
    Ir_eval.register machine.program name (fun _ _ -> run ());
    define name [:param 1:] Unreachable in
  primitive "allocate" (fun () ->
    let cell = Ir_value.of_ref Ir_value.unit in
    allocated := true;
    Weak.set weak 0 (Some cell);
    cell);
  primitive "released" (fun () ->
    Gc.full_major ();
    Ir_value.of_bool (!allocated && not (Weak.check weak 0)));
  let stop = {name="Stop";cidx=0;size=0;usize=0;ssize=0} in
  let recur = Let (4,Object,Fap ("repeat",[:Irrelevant:]),Ret (Var 4)) in
  let first = Let (2,Object,Fap ("allocate",[:Var 1:]),recur) in
  (* Keep this call non-tail so the frame is live during collection. *)
  let check = Let (3,Object,Fap ("released",[:Irrelevant:]),Del (1,Ret (Var 3))) in
  define "repeat" [:param 1:] (Case ("Flag",1,Object,[:Alt (stop,check);Default first:]));
  assert (Ir_value.to_bool (Ir_eval.call machine "repeat" [Ir_value.of_int 1]))

let () =
  let machine,define = fixture () in
  let join args =
    Join (19,[:param 101;param 102:],Ret (Var 102),
      Let (40,Object,Num (Z.of_int 3),
      Let (90,Object,Num (Z.of_int 7),Jump (19,args)))) in
  let call name = Ir_eval.call machine name [Ir_value.unit] in
  let reject name message =
    match call name with
    | exception Failure text when text = message -> ()
    | _ -> failwith ("expected " ^ message) in
  define "swap" [:param 5:] (join [:Var 90;Var 40:]);
  assert (Ir_value.to_int (call "swap") = 3);
  define "badJump" [:param 5:] (join [:Var 90:]);
  reject "badJump" "badJump: jump to join point 19 has wrong arity";
  (* The callee is already resolved, so this uses direct transfer. *)
  define "badCall" [:param 3:]
    (Let (4,Object,Fap ("swap",[:Var 3;Irrelevant:]),Ret (Var 4)));
  reject "badCall" "IR arity mismatch for swap";
  let overflow = max_int / 8 + 1 in
  List.iter (fun (name,body) ->
    define name [:param 1:] body;
    reject name "invalid scalar offset")
    ["badUProj", Let (2,USize,UProj (overflow,1),Ret (Var 2));
     "badSProj", Let (2,UInt8,SProj (1,max_int,1),Ret (Var 2));
     "badUSet", USet (1,overflow,1,Ret (Var 1));
     "badSSet", SSet (1,1,max_int,1,UInt8,Ret (Var 1))];
  (* Two pointers, one USize and nine packed bytes. A clear releases
     the argument after construction and consumes no step. *)
  let c = {name="Pair";cidx=1;size=2;usize=1;ssize=9} in
  define "make" [:param 5:]
    (Let (6,Object,Ctor (c,[:Irrelevant;Var 5:]),Del (5,Ret (Var 6))));
  let make () = Ir_eval.call machine "make" [Ir_value.of_int 42] in
  machine.fuel <- 2;
  let v = make () in
  assert (machine.fuel = 0);
  assert (Ir_value.tag v = 1 && Ir_value.nfields v = 2);
  assert (Ir_value.field v 0 == Ir_value.unit && Ir_value.to_int (Ir_value.field v 1) = 42);
  let byte v = Ir_value.to_int (Ir_value.scalar v 32 UInt8) in
  assert (byte v = 0);
  Ir_value.set_scalar v 32 UInt8 (Ir_value.of_int 7);
  machine.fuel <- 2;
  assert (byte (make ()) = 0 && byte v = 7);
  machine.fuel <- 1;
  reject "make" "IR step budget exhausted"

(* A call in the middle of consecutive bindings shares the caller's
   budget. Its write is observable even when the next step fails. *)
let () =
  let machine,define = fixture () in
  define "write" [:param 1;param 2:] (Set (1,0,Var 2,Ret (Var 2)));
  define "caller" [:param 5:]
    (Let (6,Object,Num (Z.of_int 7),
     Let (7,Object,Fap ("write",[:Var 5;Var 6:]),
     Let (8,Object,Proj (0,5),Del (5,Ret (Var 8))))));
  for fuel = 0 to 6 do
    let cell = Ir_value.obj 0 [|Ir_value.unit|] in
    machine.fuel <- fuel;
    (match Ir_eval.call machine "caller" [cell] with
     | v -> assert (fuel = 6 && Ir_value.to_int v = 7)
     | exception Failure msg -> assert (fuel < 6 && msg = "IR step budget exhausted"));
    assert (machine.fuel = 0);
    assert (Ir_value.to_int (Ir_value.field cell 0) = if fuel >= 3 then 7 else 0)
  done

let () =
  let machine,define = fixture () in
  let result n = Let (8,Object,Num (Z.of_int n),Ret (Var 8)) in
  let arm tag n = Alt ({name="C";cidx=tag;size=0;usize=0;ssize=0},result n) in
  let switch id alts =
    define id [:param 5:] (Case ("T",5,Object,alts));
    fun tag ->
      machine.fuel <- 3;
      let v = Ir_eval.call machine id [Ir_value.of_int tag] in
      assert (machine.fuel = 0);
      Ir_value.to_int v in
  let dense = switch "dense" [:arm 4 14;arm 5 15;Default (result 99):] in
  assert (dense 4 = 14 && dense 5 = 15 && dense 3 = 99 && dense 6 = 99);
  let sparse = switch "sparse" [:arm max_int 6;Default (result 7);arm 0 8;arm 0 9:] in
  assert (sparse max_int = 6 && sparse 0 = 8 && sparse 100 = 7);
  let only = switch "only" [:Default (result 10):] in
  assert (only 20 = 10);
  let strict = switch "strict" [:arm 0 2;arm 1 3:] in
  assert (strict 0 = 2 && strict 1 = 3);
  match strict 2 with
  | exception Failure msg when msg = "strict: missing IR branch" -> assert (machine.fuel = 2)
  | _ -> failwith "missing case was accepted"

(* A partial application captures a prefix. The caller supplies the
   remaining slots out of order, including the same argument twice. *)
let () =
  let machine,define = fixture () in
  let tuple = {name="Tuple";cidx=0;size=5;usize=0;ssize=0} in
  define "pack" [:param 1;param 2;param 3;param 4;param 5:]
    (Let (6,Object,Ctor (tuple,[:Var 1;Var 2;Var 3;Var 4;Var 5:]),Ret (Var 6)));
  define "apply" [:param 7;param 8;param 9:]
    (Let (10,Object,Ap (7,[:Var 9;Var 8;Var 9:]),Ret (Var 10)));
  let open Ir_value in
  let call f = Ir_eval.call machine "apply" [f;of_int 4;of_int 3] in
  let check v =
    assert (List.init 5 (fun i -> to_int (field v i)) = [1;2;3;4;3]) in
  let packed = closure (Named (Ir_symbol.intern "pack")) 5 [of_int 1;of_int 2] in
  (* The first call resolves pack. The next one transfers directly. *)
  for _ = 1 to 2 do
    machine.fuel <- 3;
    check (call packed);
    assert (machine.fuel = 0)
  done;
  machine.fuel <- 20;
  let partial = call (closure (Named (Ir_symbol.intern "pack")) 5 []) in
  let _,_,args = to_closure partial in
  assert (List.map to_int args = [3;4;3]);
  (* Extra arguments apply to the result, even across a host function. *)
  let host = closure (Host (function
    | [x] -> closure (Named (Ir_symbol.intern "pack")) 5 [of_int 1;of_int 2;x]
    | _ -> failwith "wrong host arity")) 1 [] in
  check (call host);
  match call (closure (Named (Ir_symbol.intern "pack")) 3 []) with
  | exception Failure msg when msg = "IR arity mismatch for pack" -> ()
  | _ -> failwith "accepted an inconsistent closure"

(* A closure can cross machines. An extern binds its machine at
   resolution, so a shared target cell would return the wrong owner. *)
let () =
  let first,define = fixture () in
  let second = Ir_eval.machine ~fuel:100 first.program in
  Ir_eval.register first.program "owner" (fun m _ -> Ir_value.of_bool (m == first));
  define "owner" [:param 1:] Unreachable;
  define "dispatch" [:param 1:]
    (Let (2,Object,Ap (1,[:Irrelevant:]),Ret (Var 2)));
  let shared = Ir_value.closure (Named (Ir_symbol.intern "owner")) 1 [] in
  let run m = Ir_value.to_bool (Ir_eval.call m "dispatch" [shared]) in
  assert (run first && not (run second) && run first && not (run second))

(* Invalid IR must not wrap an offset into an apparently valid slot. *)
let () =
  assert (scalar_byte_offset (max_int / 8) 7 = max_int);
  List.iter (fun (n,off) ->
    match scalar_byte_offset n off with
    | exception Failure message -> assert (message = "invalid scalar offset")
    | _ -> assert false)
    [(-1,8); (1,-1); (max_int / 8 + 1,0); (1,max_int)]

let with_part root f =
  let path = Filename.temp_file "primitive" ".olean" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    ignore (Ir_region.save ~path ~key:Ir_value.unit root None);
    f path)

let mapped root = with_part root (fun path ->
  let _,v = Ir_region.read path [] in
  Ir_region.release path;
  v)

(* The registry shares a live mapping and retires it on the last free.
   A saved identity must never match a later load at the same path. *)
let () =
  let open Ir_value in
  with_part (obj 0 [|unit|]) (fun path ->
    let read () = address (snd (Ir_region.read path [])) in
    let first = read () in
    let second = read () in
    Ir_region.release path;
    let third = read () in
    assert (first = second && second = third);
    Ir_region.release path;
    Ir_region.release path;
    let reloaded = read () in
    assert (first <> reloaded);
    Ir_region.release path)

(* IR offsets include object fields even when the scalar suffix lives
   in a separate block. Check both coordinate systems at each boundary. *)
let () =
  let open Ir_value in
  let reject f =
    match f () with
    | exception Failure message -> assert (message = "scalar field out of range")
    | _ -> assert false in
  List.iter (fun count ->
    let base = 8 * count in
    let heap = with_scalars 0 (Array.init count of_int) (Bytes.make 8 '\000') in
    let word = 0xfedcba9876543210L in
    set_scalar heap base UInt64 (of_uint64 word);
    List.iter (fun off ->
      reject (fun () -> set_scalar heap off UInt64 unit))
      [min_int; base-1; base+1; max_int];
    let packed = mapped heap in
    List.iter (fun v ->
      assert (Array.map to_int (fields v) = Array.init count Fun.id);
      assert (box64 (u64_of v 0) = word && to_uint64 (scalar v base UInt64) = word);
      assert (u8_of v 7 = 0xfe && to_int (scalar v (base+7) UInt8) = 0xfe);
      assert (to_int (scalar v (base+6) UInt16) = 0xfedc);
      assert (to_int (scalar v (base+4) UInt32) = 0xfedcba98);
      List.iter (fun off -> reject (fun () -> scalar v off UInt64))
        [min_int; base-1; base+1; max_int];
      List.iter (fun off -> reject (fun () -> box64 (u64_of v off)))
        [min_int; -1; 1; max_int])
      [heap; packed; view packed])
    [0; 2; 254; 255]

(* Direct primitives can carry a mapped constructor through an array
   without copying it. The mapped array and string still need decoding. *)
let () =
  let open Ir_value in
  let slice = obj 0 [|of_string "aλ!";of_int 1;of_int 3|] in
  let big = Z.shift_left Z.one 128 in
  let root = obj 0 [|of_array [||];of_string "mapped";slice;of_z big|] in
  let packed = mapped root in
  let machine,define = fixture () in
  let params = [:param 1;param 2:] in
  Ir_eval.define machine.program
    {id="Array.push";params;result=Object;code=None;symbol=None};
  define "push" params
    (Let (3,Object,Fap ("Array.push",[:Var 1;Var 2:]),Ret (Var 3)));
  let push x = to_array (Ir_eval.call machine "push" [field packed 0;x]) in
  assert ((push packed).(0) == packed);
  assert (Z.equal (to_z (push (field packed 3)).(0)) big);
  assert (Z.equal (to_z (field_of packed 3)) big);
  assert (to_string (push (field packed 1)).(0) = "mapped");
  let params = [:param 1:] in
  Ir_eval.define machine.program
    {id="String.Slice.hash";params;result=UInt64;code=None;symbol=None};
  define "sliceHash" params
    (Let (2,UInt64,Fap ("String.Slice.hash",[:Var 1:]),Ret (Var 2)));
  let hash s = to_uint64 (Ir_eval.call machine "sliceHash" [s]) in
  assert (hash slice = Hash64.string "λ");
  assert (hash (field packed 2) = hash slice)

(* The frame is allocated directly on the major heap. Its last slot
   must keep the caller's young reference alive through collection. *)
let () =
  let machine,define = fixture () in
  let open Ir_value in
  let count = 300 in
  let params = Iarray.init count (fun i -> param (i+1)) in
  let args = Iarray.init count (fun i ->
    if i = count-1 then Var 2 else Irrelevant) in
  let primitive name f =
    Ir_eval.register machine.program name (fun _ _ -> f ());
    define name [:param 1:] Unreachable in
  primitive "young" (fun () -> of_ref (of_int 42));
  primitive "collect" (fun () -> Gc.minor (); unit);
  let pair = {name="Pair";cidx=0;size=2;usize=0;ssize=0} in
  define "wide" params
    (Let (301,Object,Fap ("collect",[:Irrelevant:]),
     Let (302,Object,Ctor (pair,[:Var 1;Var count:]),Ret (Var 302))));
  define "send" [:param 1:]
    (Let (2,Object,Fap ("young",[:Irrelevant:]),
     Let (3,Object,Fap ("wide",args),Ret (Var 3))));
  (* Resolve on the first call and exercise direct transfer on the second. *)
  for _ = 1 to 2 do
    let result = Ir_eval.call machine "send" [unit] in
    assert (field result 0 == unit);
    assert (to_int (ref_get (field result 1)) = 42)
  done;
  (* The closure is the sole source of this young reference. The
     captured prefix and erased suffix must survive the same GC. *)
  let rest = Iarray.init (count-1) (fun _ -> Irrelevant) in
  define "sendCaptured" [:param 1:]
    (Let (2,Object,Fap ("young",[:Irrelevant:]),
     Let (3,Object,Pap ("wide",[:Var 2:]),
     Let (4,Object,Ap (3,rest),Ret (Var 4)))));
  let result = Ir_eval.call machine "sendCaptured" [unit] in
  assert (to_int (ref_get (field result 0)) = 42);
  assert (field result 1 == unit)

(* Registration is local to a link, even with identical declarations. *)
let () =
  let first,define_first = fixture () and second,define_second = fixture () in
  List.iter (fun define -> define "identity" [:param 1:] (Ret (Var 1)))
    [define_first;define_second];
  Ir_eval.register first.program "identity" (fun _ _ -> Ir_value.of_int 17);
  let call machine = Ir_value.to_int (Ir_eval.call machine "identity" [Ir_value.of_int 42]) in
  assert (call first = 17);
  assert (call second = 42)
