(* JSON entry points for standalone programs. *)
type input = Natural | Boolean | StringArg | CharArg | NameArg | ListArg of input | ArrayArg of input | Pair of input * input
           | Enum of string list
let natural n =
  let z = Z.of_string n in
  if Z.sign z < 0 then failwith "expected a natural number";
  N (Natural.bounded z)

let rec decode schema (v:Yojson.Safe.t) =
  match schema,v with
  | Natural,`Int n -> natural (string_of_int n)
  | Natural,`Intlit n -> natural n
  | Boolean,`Bool b -> bool b
  | StringArg,`String s -> lean_string s
  | CharArg,`String s when s<>"" ->
      let d = String.get_utf_8_uchar s 0 in
      if not (Uchar.utf_decode_is_valid d) || Uchar.utf_decode_length d <> String.length s
      then failwith "expected one Unicode scalar";
      char_of_nat (N (Z.of_int (Uchar.to_int (Uchar.utf_decode_uchar d))))
  | NameArg,`List parts ->
      List.fold_left (fun p -> function
        | `String s -> C ("Lean.Name.str",[: p;lean_string s :])
        | (`Int _ | `Intlit _) as i -> C ("Lean.Name.num",[: p;decode Natural i :])
        | _ -> failwith "expected a string or natural name component")
        (C ("Lean.Name.anonymous",[: :])) parts
  | Enum ns,`String ctor when List.mem ctor ns -> C (ctor,[: :])
  | Enum ns,`Assoc (["ctor",`String ctor;"fields",`List []] |
                    ["fields",`List [];"ctor",`String ctor]) when List.mem ctor ns ->
      C (ctor,[: :])
  | ArrayArg t,`List xs -> A (vector (Array.of_list (List.map (decode t) xs)))
  | ListArg t,`List xs ->
      List.fold_left (fun tail x -> C ("List.cons",[: decode t x;tail :]))
        (C ("List.nil",[: :])) (List.rev xs)
  | Pair (a,b),`List [x;y] -> C ("Prod.mk",[: decode a x;decode b y :])
  | _ -> failwith "argument does not match the Lean entry type"

let rec encode : value -> Yojson.Safe.t = function
  | A v -> `List (List.init v.length (fun i -> encode v.data.(i)))
  | C ("Array.mk",[:xs:]) -> encode xs
  | S s -> `String s
  | N n -> `Intlit (Z.to_string n)
  | C ("String.ofByteArray",[: bytes;_ :]) -> `String (read_string bytes)
  | C ("Char.mk",_) as c ->
      let buf = Buffer.create 4 in
      Buffer.add_utf_8_uchar buf (Uchar.of_int (Z.to_int (nat (char_to_nat c))));
      `String (Buffer.contents buf)
  | C (("Lean.Name.anonymous"|"Lean.Name.str"|"Lean.Name.num"),_) as name ->
      let rec parts acc = function
        | C ("Lean.Name.anonymous",_) -> `List acc
        | C (("Lean.Name.str"|"Lean.Name.num"),[:p;x:]) -> parts (encode x::acc) p
        | _ -> failwith "invalid name" in
      parts [] name
  | C ("Bool.true",_) -> `Bool true
  | C ("Bool.false",_) -> `Bool false
  | C (("List.nil"|"List.cons"),_) as xs ->
      let rec list acc = function
        | C ("List.nil",_) -> `List (List.rev acc)
        | C ("List.cons",[: x;tail :]) -> list (encode x::acc) tail
        | _ -> failwith "invalid list value"
      in list [] xs
  | C ("Prod.mk",[: a;b :]) -> `List [encode a;encode b]
  | C (ctor,args) ->
      `Assoc ["ctor",`String ctor;"fields",`List (List.map encode (Iarray.to_list args))]
  | E -> `Null
  | F _ -> failwith "function-valued output"
  | Abstract _ -> failwith "abstract output requires a typed module"

let main entries =
  let invoke jobs name args =
    let types,parallel_arrays,fn = match List.assoc_opt name entries with
      | Some entry -> entry
      | None -> failwith ("unknown entry " ^ name)
    in
    if List.length types <> List.length args then
      failwith (Printf.sprintf "%s expects %d arguments" name (List.length types));
    let result = with_jobs (if parallel_arrays then jobs else 1) (fun () ->
      List.fold_left2 (fun f t arg -> apply f (decode t arg)) fn types args) in
    Yojson.Safe.to_string (encode result)
  in
  let jobs = ref Parallel.capacity and batch = ref false and args = ref [] in
  let help = "program [entry] [JSON ...] or program --batch [-j N]" in
  let report msg = prerr_endline msg; exit 2 in
  try
    Arg.parse ["--batch",Arg.Set batch,"read [entry, arg, ...] arrays from stdin";
               "-j",Arg.Set_int jobs,"N maximum domains"]
      (fun s -> args := s::!args) help;
    if !jobs < 1 then failwith "expected positive job count";
    let limit = min Parallel.capacity !jobs in
    if !batch then begin
      if !args <> [] then failwith "batch mode reads stdin";
      let rec loop pool first =
        let rec read i acc =
          if i = 0 then acc else
          match In_channel.input_line stdin with
          | None -> acc | Some line -> read (i-1) (line::acc)
        in
        let lines = Iarray.of_list (List.rev (read 4096 [])) in
        let n = Iarray.length lines in
        let dispatch ?pool () =
          let grain = max 1 (n / (32 * limit)) in
          let output = Parallel.init ?pool ~jobs:!jobs ~grain n (fun i ->
            try match Yojson.Safe.from_string (Iarray.get lines i) with
              | `List (`String name::args) -> invoke (max 1 (limit / n)) name args
              | _ -> failwith "expected [entry, arg, ...]"
            with Failure s | Invalid_argument s | Yojson.Json_error s ->
              failwith (Printf.sprintf "line %d: %s" (first+i) s)) in
          Iarray.iter (fun s -> output_string stdout s; output_char stdout '\n') output;
          flush stdout
        in
        if n = 0 then (fun () -> ())
        else if n < limit then
          (* Release idle workers before giving a short tail's spare domains
             to parallel array operations inside each invocation. *)
          dispatch ?pool:None
        else begin
          dispatch ~pool ();
          if n = 4096 then loop pool (first+n) else (fun () -> ())
        end
      in
      let finish = Parallel.with_pool (fun pool -> loop pool 1) in
      finish ()
    end else begin
      let name,args = match entries,List.rev !args with
        | [name,_],args -> name,args
        | _,name::args -> name,args
        | _,[] -> failwith "expected an entry name"
      in print_endline (invoke limit name (List.map Yojson.Safe.from_string args))
    end
  with
  | Failure s | Invalid_argument s | Yojson.Json_error s -> report s
  | Stack_overflow -> report "stack exhausted"
