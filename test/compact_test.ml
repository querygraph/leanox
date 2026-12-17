(* Build a tiny standalone compacted module without a Lean toolchain:
   def ident (p : Prop) : Prop := p. Each byte layout is independent of
   the reader. Addresses are relative to the start of the fixed header. *)
open Leanox

let fixture ~version ~unsafe ~body =
  let buf = Buffer.create 1024 and base = 0x100000 in
  let position () = base + Buffer.length buf in
  let u8 = Buffer.add_uint8 buf and u16 = Buffer.add_uint16_le buf in
  let word n = Buffer.add_int64_le buf (Int64.of_int n) in
  let pad n = Buffer.add_string buf (String.make n '\000') in
  let header size fields tag =
    let p = position () in
    pad 4; u16 size; u8 fields; u8 tag; p in
  let ctor tag fields scalars =
    let rest = List.length scalars in
    let extra = (rest+7)/8*8 in
    let p = header (8+8*List.length fields+extra) (List.length fields) tag in
    List.iter word fields; List.iter u8 scalars; pad (extra-rest);
    p in
  let array xs =
    let p = header 1 0 246 in
    word (List.length xs); word (List.length xs); List.iter word xs; p in
  Buffer.add_string buf "olean"; u8 version; u8 1;
  Buffer.add_string buf "4.37.0"; pad 27;
  Buffer.add_string buf "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"; word base;
  word 0;
  let start = Buffer.length buf in
  word 0;
  let text = header 1 0 249 in
  word 6; word 6; word 5; Buffer.add_string buf "ident"; pad 3;
  let name = ctor 1 [1;text] [] in
  let sort = ctor 3 [1] [] in
  let pi = ctor 7 [1;sort;sort] (List.init 9 (fun _ -> 0)) in
  let body = match body with
    | `Bound index -> ctor 0 [2*index+1] []
    | `Cycle -> position ()
    (* The type has already cached [sort]. A tagged scalar in the
       same word must miss the cache and fail the Expr check. *)
    | `Scalar -> sort lor 1 in
  let lam = ctor 6 [1;sort;body] (List.init 9 (fun _ -> 0)) in
  let info = ctor 0 [name;1;pi] [] in
  let all = ctor 1 [name;1] [] in
  let value = ctor 0 [info;lam;1;all] [if unsafe then 0 else 1] in
  let def = ctor 1 [value] [] in
  let empty = array [] and ns = array [name] and cs = array [def] in
  (* ModuleData: the two prefix trees are none (box 0). *)
  let root = ctor 0 [empty;ns;cs;empty;empty;1;1] [0] in
  let len = Buffer.length buf - start in
  (* The closure trailer: no closure offsets, no libraries. *)
  pad 8;
  let data = Buffer.to_bytes buf in
  Bytes.set_int64_le data start (Int64.of_int root);
  Bytes.set_int64_le data 88 (Int64.of_int len);
  Bytes.to_string data

let () =
  let path = Filename.temp_file "leanox-binary-" ".olean" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    let load ?(roots=[]) s =
      Out_channel.with_open_bin path (fun oc -> output_string oc s);
      Olean.file ~jobs:4 ~roots path in
    let good version = fixture ~version ~unsafe:false ~body:(`Bound 0) in
    let reject ?roots s = match load ?roots s with
      | exception Failure _ -> ()
      | _ -> failwith "accepted invalid binary module" in
    let valid env =
      Iarray.length env.Env.decls = 1 &&
      Iarray.for_all Option.is_none (Kernel.run ~jobs:2 ~fuel:500000 env) in
    List.iter (fun version ->
      let s = good version in
      if not (valid (load s)) then failwith "valid binary module rejected";
      if not (valid (load ~roots:["ident"] s)) then failwith "rooted import failed";
      (* Metadata runs after decoding and can still read the whole image. *)
      let metadata graph env =
        match Olean.snapshot graph with
        | [_,bytes] when bytes = s -> env
        | _ -> failwith "lost module bytes before metadata" in
      ignore (Olean.load ~jobs:4 ~metadata path);
      reject (fixture ~version ~unsafe:false ~body:`Cycle);
      reject (fixture ~version ~unsafe:false ~body:`Scalar);
      reject ~roots:["ident"] (fixture ~version ~unsafe:true ~body:(`Bound 0));
      reject ~roots:["missing"] s;
      if valid (load (fixture ~version ~unsafe:false ~body:(`Bound 1))) then
        failwith "unbound variable accepted";
      List.iter (fun i -> reject (String.sub s 0 i)) [0;15;88;97;String.length s - 9];
      List.iter (fun i ->
        let data = Bytes.of_string s in
        Bytes.set data i '\255'; reject (Bytes.to_string data)) [0;5;6;7;40;80;88]) [4];
    print_endline "Compacted region tests passed")
