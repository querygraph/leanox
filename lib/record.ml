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

(* What [next] finds in a line. Nearly all are applications, binders and
   names: their numbers are handed over as they are, with nothing allocated.
   [a] and [b] are the function and argument, or the type and body, or
   where a name's part starts and ends in the block; [name] is a binder's
   or a name's prefix. An [Other] record has its numbers itself. *)
type part = Text | Number
type kind = Apply | Abstract of abstraction | Name of part | Other of t
type item = #{ kind : kind; id : int; name : int; a : int; b : int }

let other record = #{ kind = Other record; id = -1; name = -1; a = -1; b = -1 }

let binder_info = function
  | "implicit" -> Env.Implicit
  | "strictImplicit" -> Strict
  | "instImplicit" -> Instance
  | _ -> Explicit

(* The last record may end at [length] without a newline. *)
type block = { data : bytes; length : int }

(* An item of a block as one value, for whoever keeps it. *)
let boxed block (i : item) = match i.#kind with
  | Apply -> Application (i.#id,i.#a,i.#b)
  | Abstract kind -> Binder { id = i.#id; kind; name = i.#name; ty = i.#a; body = i.#b }
  | Name part ->
      let s = Bytes.sub_string block.data i.#a (i.#b - i.#a) in
      (match part with
       | Text -> Name_string { id = i.#id; prefix = i.#name; part = s }
       | Number -> Name_number { id = i.#id; prefix = i.#name; index = int_of_string s })
  | Other record -> record

exception Fallback

(* A native word at [i]; the caller keeps [i + 8] within the bytes. *)
external word : bytes -> int -> int64 = "%caml_bytes_get64u"
external half : bytes -> int -> int32 = "%caml_bytes_get32u"
external pattern_word : string -> int -> int64 = "%caml_string_get64u"
external pattern_half : string -> int -> int32 = "%caml_string_get32u"

(* Digit by digit, from [i] with [acc] read so far. Pass the buffer and
   start explicitly. Capturing them in a local recursive function would
   allocate a closure for every integer.
   On this 64-bit runtime even the first excess digit fits. Longer
   numbers go through JSON and the reader's ordinary range check. *)
let rec digits s start i acc =
  if i >= s.length || i - start > 16 then raise_notrace Fallback;
  match Bytes.unsafe_get s.data i with
  | '0'..'9' as c -> digits s start (i+1) (acc * 10 + Char.code c - 48)
  | _ ->
      if i = start || (i > start+1 && Bytes.unsafe_get s.data start = '0') then raise_notrace Fallback;
      #(acc,i)

(* Most numbers have at most eight digits, so one word holds them and
   the byte after. [d] has the value of each digit in its byte, the first
   lowest. Adding 0x76 sets the high bit of a byte above 9; a carry only
   reaches later bytes, so the lowest high bit marks the first byte that
   is no digit. [n] is that byte's position, by a multiplication that
   moves byte 7 - n of the constant, which is n, to the top. Shifting the
   other bytes out leaves leading zeros, and neighbours are combined in
   pairs, fours and eights. *)
let number s start =
  if Sys.big_endian || start + 8 > s.length then digits s start start 0 else
  let open Int64 in
  let d = logxor (word s.data start) 0x3030303030303030L in
  let high = logand (logor (add d 0x7676767676767676L) d) 0x8080808080808080L in
  let combine d =
    let d = logand (add (mul d 10L) (shift_right_logical d 8)) 0x00FF00FF00FF00FFL in
    let d = logand (add (mul d 100L) (shift_right_logical d 16)) 0x0000FFFF0000FFFFL in
    to_int (logand (add (mul d 10000L) (shift_right_logical d 32)) 0xFFFFFFFFL) in
  if equal high 0L then digits s start (Stdlib.( + ) start 8) (combine d)
  else begin
    let first = shift_right_logical (logand high (neg high)) 7 in
    let n = to_int (shift_right_logical (mul first 0x0001020304050607L) 56) in
    let open Stdlib in
    if n = 0 || (n > 1 && Int64.to_int d land 255 = 0) then raise_notrace Fallback;
    #(combine (Int64.shift_left d (64 - 8 * n)), start + n)
  end

(* Fixed grammar literals. Compare both ends in native words, allowing
   overlap so no read crosses either end. The lengths are static. *)
let[@inline always] after s pos pattern =
  let n = String.length pattern in
  if pos + n > s.length then raise_notrace Fallback;
  let word i = Int64.equal (word s.data (pos+i)) (pattern_word pattern i) in
  let half i = Int32.equal (half s.data (pos+i)) (pattern_half pattern i) in
  let same =
    if n >= 8 && n <= 16 then word 0 && word (n-8)
    else if n >= 4 && n < 8 then half 0 && half (n-4)
    else begin
      for i = 0 to n-1 do
        if Bytes.unsafe_get s.data (pos+i) <> String.unsafe_get pattern i then raise_notrace Fallback
      done;
      true
    end in
  if not same then raise_notrace Fallback;
  pos + n

(* The four words the exporter writes. Any other, or one with an escape,
   goes through the general parser and [binder_info]. *)
let info s i =
  if i + 1 >= s.length then raise_notrace Fallback;
  match Bytes.get s.data i, Bytes.get s.data (i+1) with
  | 'd',_ -> #(Abstract (Forall Explicit), after s i "default")
  | 'i','m' -> #(Abstract (Forall Implicit), after s i "implicit")
  | 'i',_ -> #(Abstract (Forall Instance), after s i "instImplicit")
  | _ -> #(Abstract (Forall Strict), after s i "strictImplicit")

(* Both binder forms have the same fields. *)
let binder s i =
  let #(info,j) = info s (after s i {|{"binderInfo":"|}) in
  let #(body,k) = number s (after s j {|","body":|}) in
  let #(name,k) = number s (after s k {|,"name":|}) in
  let #(ty,k) = number s (after s k {|,"type":|}) in
  #(info,body,name,ty,k)

(* A JSON string with no escape and no control character: its bytes are
   its value. Anything else goes through the general parser, and so does
   invalid UTF-8, which the reader then refuses. [plain_text] finds where
   the string ends; [seen] has the bits of all its bytes so far. *)
let rec plain_text s start i seen =
  if i >= s.length then raise_notrace Fallback;
  match Bytes.unsafe_get s.data i with
  | '"' ->
      if seen >= 128 && not (String.is_valid_utf_8 (Bytes.sub_string s.data start (i-start)))
      then raise_notrace Fallback;
      i
  | '\\' | '\000'..'\031' -> raise_notrace Fallback
  | c -> plain_text s start (i+1) (seen lor Char.code c)

let plain_string s start =
  let stop = plain_text s start start 0 in
  #(Bytes.sub_string s.data start (stop-start), stop+1)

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

(* A plain JSON value: small numbers, strings without escapes, and
   nothing between the tokens, as the exporter writes every record. It
   gives the value that the general parser would, at a fraction of the
   work, and leaves whatever else there is to that parser. [depth] bounds the
   stack. *)
let rec plain s i depth : #(Yojson.Basic.t * int) =
  let at i = if i >= s.length then raise_notrace Fallback else Bytes.unsafe_get s.data i in
  if depth = 0 then raise_notrace Fallback;
  match at i with
  | '0'..'9' -> let #(n,j) = number s i in #(`Int n,j)
  | '"' -> let #(text,j) = plain_string s (i+1) in #(`String text,j)
  | 't' -> let j = after s i "true" in #(`Bool true,j)
  | 'f' -> let j = after s i "false" in #(`Bool false,j)
  | '[' when at (i+1) = ']' -> #(`List [],i+2)
  | '[' ->
      let rec items acc i =
        let #(v,j) = plain s i (depth-1) in
        if at j = ',' then items (v :: acc) (j+1) else begin
          if at j <> ']' then raise_notrace Fallback;
          #(`List (List.rev (v :: acc)),j+1)
        end in
      items [] (i+1)
  | c ->
      if c <> '{' then raise_notrace Fallback;
      let rec fields acc i =
        let #(key,j) = plain_string s (after s i "\"") in
        let #(v,j) = plain s (after s j ":") (depth-1) in
        if at j = ',' then fields ((key,v) :: acc) (j+1) else begin
          if at j <> '}' then raise_notrace Fallback;
          #(`Assoc (List.rev ((key,v) :: acc)),j+1)
        end in
      fields [] (i+1)

let general s scratch start =
  let len = s.length in
  let rec newline i =
    if i = len || Bytes.get s.data i = '\n' then i else newline (i+1) in
  let stop = newline start in
  #(json scratch (Bytes.sub_string s.data start (stop-start)),stop+1)

let fallback s scratch start =
  match plain s start 16 with
  | #(v,stop) when stop >= s.length || Bytes.unsafe_get s.data stop = '\n' -> #(Json v,stop+1)
  | #(_,_) | exception Fallback -> general s scratch start

(* Where the line after a record starts. *)
let finish s pos suffix =
  let stop = after s pos suffix in
  if stop < s.length && Bytes.get s.data stop <> '\n' then raise_notrace Fallback;
  stop+1

(* Only literals, digits and letters can match here. None can cross
   a newline. Only the general parser needs to find and copy a line. *)
let next s ~scratch start : #(item * int) =
  let slowly () = let #(record,next) = fallback s scratch start in #(other record,next) in
  if start + 2 >= s.length then slowly () else
  try
    match Bytes.get s.data (start+2) with
    | 'a' ->
        let #(arg,i) = number s (after s start {|{"app":{"arg":|}) in
        let #(fn,j) = number s (after s i {|,"fn":|}) in
        let #(id,k) = number s (after s j {|},"ie":|}) in
        #(#{ kind = Apply; id; name = -1; a = fn; b = arg }, finish s k "}")
    | 'f' ->
        let #(info,body,name,ty,i) = binder s (after s start {|{"forallE":|}) in
        let #(id,j) = number s (after s i {|},"ie":|}) in
        #(#{ kind = info; id; name; a = ty; b = body }, finish s j "}")
    | 'i' when start + 3 < s.length && Bytes.get s.data (start+3) = 'e' ->
        let #(id,i) = number s (after s start {|{"ie":|}) in
        let #(_,body,name,ty,j) = binder s (after s i {|,"lam":|}) in
        #(#{ kind = Abstract Lambda; id; name; a = ty; b = body }, finish s j "}}")
    | 'i' ->
        let #(id,i) = number s (after s start {|{"in":|}) in
        if i + 3 >= s.length then raise_notrace Fallback;
        if Bytes.get s.data (i+2) = 's' then begin
          let #(prefix,j) = number s (after s i {|,"str":{"pre":|}) in
          let start = after s j {|,"str":"|} in
          let stop = plain_text s start start 0 in
          #(#{ kind = Name Text; id; name = prefix; a = start; b = stop }, finish s stop "\"}}")
        end else begin
          let start = after s i {|,"num":{"i":|} in
          let #(_,j) = number s start in
          let #(prefix,k) = number s (after s j {|,"pre":|}) in
          #(#{ kind = Name Number; id; name = prefix; a = start; b = j }, finish s k "}}")
        end
    | 'c' ->
        let #(name,i) = number s (after s start {|{"const":{"name":|}) in
        let #(levels,j) = levels s (after s i {|,"us":|}) in
        let #(id,k) = number s (after s j {|},"ie":|}) in
        let next = finish s k "}" in
        #(other (Constant {id; name; levels}), next)
    | _ -> slowly ()
  with Fallback -> slowly ()

(* The end of an application's line, once its id is known: an exporter
   numbers the terms of a file one after the other. The text is made once
   and then counted up in place, so that a line is compared with it and
   its id need not be read. *)
module Expected = struct
  type t = { mutable text : bytes; mutable id : int }
  let ending id = Bytes.of_string (Printf.sprintf "},\"ie\":%d}\n" id)
  let create () = { text = ending 0; id = 0 }

  let start t id = if id <> t.id then begin t.text <- ending id; t.id <- id end

  (* Count up the digit at [i], and those before it after a 9. *)
  let rec carry t i =
    let c = Bytes.unsafe_get t.text i in
    if c > '9' then t.text <- ending t.id
    else if c = '9' then begin Bytes.unsafe_set t.text i '0'; carry t (i-1) end
    else Bytes.unsafe_set t.text i (Char.unsafe_chr (Char.code c + 1))

  (* The digits end two bytes before the text does, and start after a
     colon, which is above 9. *)
  let[@inline] next t = t.id <- t.id + 1; carry t (Bytes.length t.text - 3)
end

(* An application written as the exporter does, on a line of its own and
   with the expected id: function, argument and the next line's start.
   That start is -1 for any other line, about which nothing is said. Such
   a line has fewer than [longest] bytes, so one look at the block's end
   does for all of it. *)
let longest = 96
let application s (expected : Expected.t) start =
  let text = expected.text in
  let n = Bytes.length text in
  if start + longest > s.length || n > 24
     || not (Int64.equal (word s.data start) (pattern_word {|{"app":{"arg":|} 0)
             && Int64.equal (word s.data (start+6)) (pattern_word {|{"app":{"arg":|} 6))
  then #(-1,-1,-1)
  else match number s (start + 14) with
    | exception Fallback -> #(-1,-1,-1)
    | #(arg,i) ->
        if not (Int32.equal (half s.data i) (pattern_half {|,"fn":|} 0)
                && Int32.equal (half s.data (i+2)) (pattern_half {|,"fn":|} 2))
        then #(-1,-1,-1)
        else match number s (i + 6) with
          | exception Fallback -> #(-1,-1,-1)
          | #(fn,j) ->
              let[@inline always] same k = Int64.equal (word s.data (j+k)) (word text k) in
              if same 0 && same (n-8) && (n <= 16 || same 8)
              then #(fn,arg,j+n) else #(-1,-1,-1)

let decode line =
  let scratch = Buffer.create 256 in
  if String.contains line '\n' then json scratch line else
  let block = {data=Bytes.of_string line; length=String.length line} in
  let #(item,_) = next block ~scratch 0 in
  boxed block item
