(* Force dependencies across blocks and a short final batch. Each
   application refers to its immediate predecessor and the first sort. *)
open Leanox_core

let chain n =
  let b = Buffer.create (40*n) in
  Buffer.add_string b "{\"ie\":0,\"sort\":0}\n";
  for i = 1 to n do
    Printf.bprintf b "{\"app\":{\"arg\":0,\"fn\":%d},\"ie\":%d}\n" (i-1) i
  done;
  Buffer.contents b

let check jobs n text =
  let env = Reader.of_string ~jobs text in
  let d = Iarray.get env.decls 0 in
  let rec walk i t =
    match t.Term.node with
    | App (f,{node=Sort Level.Zero;_}) when i > 0 -> walk (i-1) f
    | Sort Level.Zero when i = 0 -> ()
    | _ -> failwith "incorrect export dependency"
  in
  if d.name <> "A" || d.line <> n+3 then failwith "incorrect export order";
  walk n d.ty

let () =
  let n = 65537 in
  let prefix = chain n in
  let text = prefix ^ {|{"in":9,"str":{"pre":0,"str":"A"}}
|} ^ Printf.sprintf {|{"axiom":{"name":9,"type":%d,"levelParams":[]}}|} n in
  (* A later syntax error must not hide a bad reference in an earlier
     batch. A failed consumer must still wait for its workers. *)
  let bad = {|{"app":{"arg":0,"fn":0},"ie":1}
|} ^ chain 20000 ^ "bad json" in
  List.iter (fun jobs ->
    (match Reader.of_string ~jobs bad with
     | exception Failure msg when msg = "line 1: undefined expression id 0" -> ()
     | _ -> failwith "incorrect first export error");
    check jobs n text) [1;8]

(* Prefixing a space forces the JSON decoder. Both routes must build
   identical terms and binder metadata, or fail at the same reference. *)
let () =
  let prelude = {|{"in":1,"str":{"pre":0,"str":"A"}}
{"ie":0,"sort":0}
|} in
  let decl = {|{"axiom":{"name":1,"type":3,"levelParams":[]}}|} in
  let lam = {|{"ie":1,"lam":{"binderInfo":"default","body":0,"name":1,"type":0}}|} in
  let pi info name ty body id =
    Printf.sprintf
      {|{"forallE":{"binderInfo":"%s","body":%d,"name":%d,"type":%d},"ie":%d}|}
      info body name ty id in
  (match Record.decode lam, Record.decode (pi "strictImplicit" 1 0 1 2) with
   | Binder {kind=Lambda;_}, Binder {kind=Forall Strict;_} -> ()
   | _ -> failwith "expected canonical binder records");
  (match Record.decode (pi {|impl\u0069cit|} 1 0 1 2) with
   | Json _ -> ()
   | _ -> failwith "escaped binder must use the JSON parser");
  let parse jobs prefix lines =
    Reader.of_string ~jobs (prelude ^ String.concat "" (List.map (fun s -> prefix ^ s ^ "\n") lines) ^ decl) in
  let check (info,expected) =
    let inner = pi info 1 0 1 2 in
    let lines = [lam; inner; pi "default" 1 0 2 3] in
    List.iter (fun jobs ->
      let fast = parse jobs "" lines and json = parse jobs " " lines in
      if fast.decls <> json.decls then failwith "inconsistent binder decoding";
      if (Iarray.get fast.decls 0).binders <> expected then failwith "lost binder metadata")
      [1;8] in
  let open Env in
  List.iter check ["implicit",[Explicit;Implicit]; "strictImplicit",[Explicit;Strict];
                   "instImplicit",[Explicit;Instance]; "default",[];
                   {|impl\u0069cit|},[Explicit;Implicit]];
  List.iter (fun line ->
    let reject prefix =
      match parse 8 prefix [line] with
      | exception Failure s -> s
      | _ -> failwith "accepted invalid binder" in
    if reject "" <> reject " " then failwith "inconsistent binder error")
    [pi "default" 9 0 0 3; pi "implicit" 1 7 0 3; pi "implicit" 1 0 4 3;
     pi "implicit" 1 0 0 0]

(* Close a gap after the end of a dense page. Its out-of-order neighbor
   remains reachable and defining it a second time must still fail. *)
let () =
  let prelude = chain 4095 ^ {|{"ie":4097,"sort":0}
{"ie":4096,"sort":0}
|} in
  let good = prelude ^ {|{"in":1,"str":{"pre":0,"str":"S"}}
{"axiom":{"name":1,"type":4097,"levelParams":[]}}|} in
  let duplicate = prelude ^ {|{"ie":4097,"sort":0}|} in
  ignore (Reader.of_string ~jobs:8 good);
  match Reader.of_string ~jobs:8 duplicate with
  | exception Failure msg when msg = "line 4099: duplicate expression id 4097" -> ()
  | _ -> failwith "lost out-of-order expression id"

(* A channel can end a read just before, on or just after a newline.
   Keep a final unterminated record and allow a single long line to
   span many blocks. Include an empty record to check line numbers. *)
let () =
  let size = Record_stream.block_size in
  let check jobs text =
    let collect fill =
      let lines = ref [] in
      Record_stream.iter ~jobs fill (fun n record -> lines := (n,record) :: !lines);
      List.rev !lines in
    let path = Filename.temp_file "export" ".ndjson" in
    Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
      Out_channel.with_open_bin path (fun oc -> output_string oc text);
      let expected = In_channel.with_open_bin path (fun ic ->
        In_channel.input_lines ic |> List.mapi (fun i s -> i+1,Record.decode s)) in
      let channel = In_channel.with_open_bin path (fun ic -> collect (Record_stream.channel ic)) in
      if channel <> expected || collect (Record_stream.string text) <> expected then
        failwith "export block boundary changed a record")
  in
  let literal n = "\"" ^ String.make (n-2) 'x' ^ "\"" in
  let app = {|{"app":{"arg":0,"fn":1},"ie":2}|} in
  (* Reuse both batches several times. Each long JSON string spans a
     block. Hold the delivered values while those buffers are reused. *)
  let mixed =
    List.init 260 (fun i ->
      Printf.sprintf "\"%d%s\"\n%s" i (String.make size 'x') (if i mod 3 = 0 then "?" else app))
    |> String.concat "\n" in
  List.iter (fun jobs ->
    check jobs mixed;
    List.iter (fun n ->
      let s = literal n ^ "\n\n" ^ literal (size*3) ^ "\r\n" ^ {|{"ie":1,"sort":0}|} in
      check jobs s;
      check jobs (s ^ "\n");
      (* End the fast record either side of a read boundary. A broken
         record must not consume any bytes of the next one. *)
      let first = literal (n - 1 - String.length app) in
      check jobs (String.concat "\n"
        [first; app; app ^ "\r"; app ^ "X"; app; ""; {|{"app":{"arg":|}; app;
         {|{"ie":1,"lam":{"binderInfo":"implicit|}; app]))
      [size-1; size; size+1]) [1;8]

(* A syntactically different number or a nonempty suffix needs the
   JSON parser, including its exact error text for this line. *)
let () =
  let app arg = Printf.sprintf {|{"app":{"arg":%s,"fn":1},"ie":2}|} arg in
  List.iter (fun line ->
    let expected =
      try Record.Json (Yojson.Basic.from_string line)
      with Yojson.Json_error msg -> Record.Invalid msg in
    if Record.decode line <> expected then failwith "incorrect JSON fallback")
    [app "01"; app "-1"; app "12345678901234567"; app "1.2"; app "0" ^ " ";
     app "0" ^ "x"; app "0" ^ app "1"]
