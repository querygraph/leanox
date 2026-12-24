(* Decode the exporter's application and binder records directly.
   These account for over 90% of Init. Unusual layouts, escapes and
   all other records go through the general JSON parser. Workers only
   decode ids. The reader resolves and checks them in source order. *)
type abstraction = Lambda | Forall of Env.binder
type t =
  | Application of int * int * int
  | Binder of { id : int; kind : abstraction; name : int; ty : int; body : int }
  | Name_string of { id : int; prefix : int; part : string }
  | Name_number of { id : int; prefix : int; index : int }
  | Constant of { id : int; name : int; levels : int list }
  | Json of Yojson.Basic.t
  | Invalid of string

let binder_info = function
  | "implicit" -> Env.Implicit
  | "strictImplicit" -> Strict
  | "instImplicit" -> Instance
  | _ -> Explicit

(* The last record may end at [length] without a newline. *)
type block = { data : bytes; length : int }

exception Fallback

(* Pass the buffer and start explicitly. Capturing them in a local
   recursive function would allocate a closure for every integer.
   On this 64-bit runtime even the first excess digit fits. Longer
   numbers go through JSON and the reader's ordinary range check. *)
let rec digits s start i acc =
  if i >= s.length || i - start > 16 then raise_notrace Fallback;
  match Bytes.unsafe_get s.data i with
  | '0'..'9' as c -> digits s start (i+1) (acc * 10 + Char.code c - 48)
  | _ ->
      if i = start || (i > start+1 && Bytes.get s.data start = '0') then raise_notrace Fallback;
      #(acc,i)

let number s start = digits s start start 0

let after s pos pattern =
  let n = String.length pattern in
  if pos + n > s.length then raise_notrace Fallback;
  for i = 0 to n-1 do
    if Bytes.unsafe_get s.data (pos+i) <> String.unsafe_get pattern i then raise_notrace Fallback
  done;
  pos + n

(* Both binder forms have the same fields. Only a plain alphabetic
   binderInfo can be read without unescaping a JSON string. *)
let binder s i =
  let start = after s i {|{"binderInfo":"|} in
  let rec stop j =
    if j >= s.length then raise_notrace Fallback;
    match Bytes.get s.data j with
    | 'a'..'z' | 'A'..'Z' -> stop (j+1)
    | '"' -> j
    | _ -> raise_notrace Fallback
  in
  let j = stop start in
  let info = binder_info (Bytes.sub_string s.data start (j-start)) in
  let #(body,k) = number s (after s j {|","body":|}) in
  let #(name,k) = number s (after s k {|,"name":|}) in
  let #(ty,k) = number s (after s k {|,"type":|}) in
  #(info,body,name,ty,k)

(* A JSON string with no escape and no control character: its bytes are
   its value. Anything else goes through the general parser, and so does
   invalid UTF-8, which the reader then refuses. *)
let plain_string s start =
  let rec stop j =
    if j >= s.length then raise_notrace Fallback;
    match Bytes.get s.data j with
    | '"' -> j
    | '\\' | '\000'..'\031' -> raise_notrace Fallback
    | _ -> stop (j+1) in
  let j = stop start in
  let text = Bytes.sub_string s.data start (j-start) in
  if not (String.is_valid_utf_8 text) then raise_notrace Fallback;
  #(text, j+1)

(* A level list [a,b,...] of plain numbers. *)
let levels s start =
  let start = after s start "[" in
  if start < s.length && Bytes.get s.data start = ']' then #([],start+1) else
  let rec more acc i =
    let #(l,j) = number s i in
    if j >= s.length || (Bytes.get s.data j <> ',' && Bytes.get s.data j <> ']')
    then raise_notrace Fallback;
    if Bytes.get s.data j = ',' then more (l :: acc) (j+1)
    else #(List.rev (l :: acc),j+1) in
  more [] start

let json buf line =
  Buffer.clear buf;
  try Json (Yojson.Basic.from_string ~buf line) with Yojson.Json_error s -> Invalid s

let fallback s scratch start =
  let len = s.length in
  let rec newline i =
    if i = len || Bytes.get s.data i = '\n' then i else newline (i+1) in
  let stop = newline start in
  #(json scratch (Bytes.sub_string s.data start (stop-start)),stop+1)

let finish s pos suffix record =
  let stop = after s pos suffix in
  if stop < s.length && Bytes.get s.data stop <> '\n' then raise_notrace Fallback;
  #(record,stop+1)

(* Only literals, digits and letters can match here. None can cross
   a newline. Only the general parser needs to find and copy a line. *)
let next s ~scratch start =
  if start + 2 >= s.length then fallback s scratch start else
  try
    match Bytes.get s.data (start+2) with
    | 'a' ->
        let #(arg,i) = number s (after s start {|{"app":{"arg":|}) in
        let #(fn,j) = number s (after s i {|,"fn":|}) in
        let #(id,k) = number s (after s j {|},"ie":|}) in
        finish s k "}" (Application (id,fn,arg))
    | 'f' ->
        let #(info,body,name,ty,i) = binder s (after s start {|{"forallE":|}) in
        let #(id,j) = number s (after s i {|},"ie":|}) in
        finish s j "}" (Binder {id; kind=Forall info; name; ty; body})
    | 'i' when start + 3 < s.length && Bytes.get s.data (start+3) = 'e' ->
        let #(id,i) = number s (after s start {|{"ie":|}) in
        let #(_,body,name,ty,j) = binder s (after s i {|,"lam":|}) in
        finish s j "}}" (Binder {id; kind=Lambda; name; ty; body})
    | 'i' ->
        let #(id,i) = number s (after s start {|{"in":|}) in
        if i + 3 >= s.length then raise_notrace Fallback;
        if Bytes.get s.data (i+2) = 's' then begin
          let #(prefix,j) = number s (after s i {|,"str":{"pre":|}) in
          let #(part,k) = plain_string s (after s j {|,"str":"|}) in
          finish s k "}}" (Name_string {id; prefix; part})
        end else begin
          let #(index,j) = number s (after s i {|,"num":{"i":|}) in
          let #(prefix,k) = number s (after s j {|,"pre":|}) in
          finish s k "}}" (Name_number {id; prefix; index})
        end
    | 'c' ->
        let #(name,i) = number s (after s start {|{"const":{"name":|}) in
        let #(levels,j) = levels s (after s i {|,"us":|}) in
        let #(id,k) = number s (after s j {|},"ie":|}) in
        finish s k "}" (Constant {id; name; levels})
    | _ -> fallback s scratch start
  with Fallback -> fallback s scratch start

let decode line =
  let scratch = Buffer.create 256 in
  if String.contains line '\n' then json scratch line else
  let block = {data=Bytes.of_string line; length=String.length line} in
  let #(record,_) = next block ~scratch 0 in
  record
