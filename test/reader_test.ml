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
      let file = Record_stream.file ~size:(String.length text) (fun data pos len at ->
        Bytes.blit_string text at data pos len) in
      if channel <> expected || collect (Record_stream.string text) <> expected
         || collect file <> expected then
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

(* The binder words that are read in place, others like them, and the
   general parser agree on what they mean. *)
let () =
  List.iter (fun (word,info) ->
    let line = Printf.sprintf
      {|{"forallE":{"binderInfo":"%s","body":3,"name":1,"type":2},"ie":4}|} word in
    let kind = match Record.decode line with
      | Binder {id=4; kind; name=1; ty=2; body=3} -> kind
      | Json (`Assoc [("forallE",v); ("ie",`Int 4)]) ->
          (match Reader.get v "binderInfo" with
           | `String word -> Forall (Record.binder_info word) | _ -> failwith "binder word lost")
      | _ -> failwith "binder misread" in
    if kind <> Forall info then failwith ("binder word " ^ word))
    Env.["default",Explicit; "implicit",Implicit; "instImplicit",Instance;
         "strictImplicit",Strict; "defaulted",Explicit; "impl",Explicit; "inst",Explicit;
         "strict",Explicit; "i",Explicit; "",Explicit; "other",Explicit]

(* Overlapping native-word comparisons must inspect every literal byte,
   and must never see leftover bytes beyond the live end of a block. *)
let () =
  let line = {|{"app":{"arg":120,"fn":39},"ie":121}|} in
  assert (Record.decode line = Record.Application (121,39,120));
  let scratch = Buffer.create 128 in
  let fallback data length =
    let block = Record.{data;length} in
    let #(r,_) = Record.next block ~scratch 0 in
    match Record.boxed block r with Json _ | Invalid _ -> () | _ -> failwith "accepted a broken literal" in
  String.iteri (fun i c ->
    let data = Bytes.of_string line in
    fallback data i;
    if c < '0' || c > '9' then begin
      Bytes.set data i '?';
      fallback data (Bytes.length data)
    end) line

(* [Record.number] reads eight digits as one word. It must agree with the
   loop it replaces for every length and value of the byte after, at every
   distance from the end of the block, leading zeros included, and never
   look at the stale bytes beyond the block's length. *)
let () =
  let result f = match f () with
    | #(n,i) -> Some (n,i)
    | exception Record.Fallback -> None in
  let same data length start =
    let s = Record.{data; length} in
    let fast = result (fun () -> Record.number s start)
    and slow = result (fun () -> Record.digits s start start 0) in
    if fast <> slow then
      failwith (Printf.sprintf "number %S from %d, length %d" (Bytes.to_string data) start length) in
  let texts = ["";"0";"1";"9";"00";"07";"10";"42";"019";"100";"999";"1234";"0000";"90909";"123456";
    "1234567";"9999999";"12345678";"99999999";"00000000";"01234567";"113031998";"123456789";
    "1000000000";"012345678901";"1234567890123456";"12345678901234567";"123456789012345678";
    "99999999999999999999"] in
  List.iter (fun text ->
    for c = 0 to 255 do
      List.iter (fun start ->
        List.iter (fun after ->
          let data = Bytes.concat Bytes.empty
            [Bytes.make start '7'; Bytes.of_string text; Bytes.make 1 (Char.chr c); Bytes.of_string after] in
          let n = Bytes.length data in
          for length = start to n do same data length start done)
          ["";"5";"1234567";"\000\255\1289";"/:/:/:/:"])
        [0;1;5]
    done) texts;
  (* Any eight bytes. *)
  let random = Random.State.make [|38|] in
  for _ = 1 to 200_000 do
    let data = Bytes.init 20 (fun _ ->
      if Random.State.int random 8 = 0 then Char.chr (Random.State.int random 256)
      else Char.chr (48 + Random.State.int random 10)) in
    same data 20 (Random.State.int random 8)
  done

(* The reader of plain JSON gives what the general parser gives, or leaves
   the line to it. Every value here goes through both, whole, cut short
   and with one byte changed. *)
let () =
  let scratch = Buffer.create 256 in
  let compare_at text =
    let s = Record.{data = Bytes.of_string text; length = String.length text} in
    let #(fast,i) = Record.fallback s scratch 0 and #(slow,j) = Record.general s scratch 0 in
    let same = match fast,slow with
      | Record.Json a,Record.Json b -> a = b
      | Invalid a,Invalid b -> a = b
      | _ -> false in
    if not same || i <> j then failwith ("plain JSON differs on " ^ String.escaped text) in
  let lines = [
    {|{"ie":7,"letE":{"body":6,"name":3,"nondep":false,"type":1,"value":2}}|};
    {|{"ie":12,"proj":{"idx":0,"struct":9,"typeName":44}}|};
    {|{"thm":{"all":[5],"levelParams":[],"name":5,"type":7,"value":8}}|};
    {|{"def":{"all":[1,2,34],"hints":{"regular":3},"levelParams":[4,5],"name":1,"safety":"safe","type":7,"value":8}}|};
    {|{"def":{"hints":"abbrev","isRec":true},"a":[[],[[1]],{"b":"\u00e9"}]}|};
    {|{"ie":3,"natVal":"123456789012345678901234567890"}|}; {|{"ie":3,"strVal":"a\nb \"q\" /"}|};
    {|{"ie":3,"strVal":"é∀𝔸"}|}; {|{}|}; {|[]|}; {|""|}; {|0|}; {|-1|}; {|01|}; {|1.5|}; {|1e3|}; {|null|}; {|true|};
    {|{"a":1,"a":2}|}; {| {"a" : [ 1 , 2 ] } |}; {|{"a":1,}|}; {|[1,]|}; {|{"a"}|}; {|{"n":99999999999999999999}|};
    {|{"n":4611686018427387904}|}; {|{"n":12345678901234567}|};
    String.make 40 '[' ^ String.make 40 ']'; String.make 16 '[' ^ String.make 16 ']' ] in
  List.iter (fun text ->
    compare_at text; compare_at (text ^ "\n"); compare_at (text ^ "\n{\"x\":1}\n");
    for i = 0 to String.length text - 1 do
      compare_at (String.sub text 0 i);
      List.iter (fun c -> compare_at (String.mapi (fun j d -> if i = j then c else d) text))
        ['"'; '\\'; ','; ':'; '{'; '}'; '['; ']'; '0'; '9'; ' '; '\n'; '\000'; '\255'; 'e'; '-'; '.']
    done) lines

(* [Record.application] reads what [Record.next] would, or nothing: the
   id counted up as text is the right one across every carry, and a line
   with any byte changed, another id or the block's end too near is left. *)
let () =
  let read expected data length =
    let #(fn,arg,next) = Record.application Record.{data;length} expected 0 in
    if next < 0 then None else Some (fn,arg,next) in
  let expected = Record.Expected.create () in
  let try_at ?(broken=false) id =
    let line = Printf.sprintf {|{"app":{"arg":%d,"fn":%d},"ie":%d}|} (id / 3) (id / 7) id ^ "\n" in
    let n = String.length line in
    let data = Bytes.of_string (line ^ String.make Record.longest '5') in
    let all = Bytes.length data in
    if read expected data all <> Some (id/7, id/3, n) then
      failwith (Printf.sprintf "application %d not read" id);
    if broken then begin
      if read expected data (Record.longest - 1) <> None then failwith "read near the end of the block";
      String.iteri (fun i c ->
        for b = 0 to 255 do
          Bytes.set data i (Char.chr b);
          match read expected data all with
          | None -> ()
          | Some (fn,arg,next) ->
              let same = match Record.next Record.{data; length=all} ~scratch:(Buffer.create 16) 0 with
                | #(#{kind=Apply;id=id';a;b;_},next') -> (id',a,b,next') = (id,fn,arg,next)
                | #(_,_) -> false in
              if not same then failwith "read a line that Record.next reads otherwise"
        done;
        Bytes.set data i c) line
    end in
  for id = 0 to 12_000 do
    try_at ~broken:(id mod 1000 = 999) id; Record.Expected.next expected
  done;
  List.iter (fun from ->
    Record.Expected.start expected from;
    for id = from to from + 20 do try_at ~broken:(id = from + 9) id; Record.Expected.next expected done)
    [99_990; 999_990; 9_999_990; 99_999_990; 999_999_990; 2_147_483_600];
  Record.Expected.start expected 5;
  let other = Bytes.of_string ({|{"app":{"arg":1,"fn":2},"ie":6}|} ^ "\n" ^ String.make 100 ' ') in
  assert (read expected other (Bytes.length other) = None)
