(* The canonical application record accounts for most lines in large
   leanexport files. Decode it without allocating a JSON tree. Every other
   layout (including different object key order) uses the ordinary parser. *)
type t = Application of int * int * int | Json of Yojson.Basic.t | Invalid of string

exception Fallback

let number s start =
  let rec loop i acc =
    if i >= String.length s || i - start > 16 then raise Fallback;
    match s.[i] with
    | '0'..'9' as c -> loop (i+1) (acc * 10 + Char.code c - 48)
    | _ ->
        if i = start || (i > start+1 && s.[start] = '0') then raise Fallback;
        #(acc,i)
  in loop start 0

let after s pos pattern =
  let n = String.length pattern in
  if pos + n > String.length s then raise Fallback;
  for i = 0 to n-1 do
    if s.[pos+i] <> pattern.[i] then raise Fallback
  done;
  pos + n

let decode s =
  let json () =
    try Json (Yojson.Basic.from_string s) with Yojson.Json_error s -> Invalid s
  in
  let prefix = {|{"app":{"arg":|} in
  if not (String.starts_with ~prefix s) then json () else
  try
    let #(arg,i) = number s (String.length prefix) in
    let #(fn,j) = number s (after s i {|,"fn":|}) in
    let #(id,k) = number s (after s j {|},"ie":|}) in
    if after s k "}" <> String.length s then raise Fallback;
    Application (id,fn,arg)
  with Fallback -> json ()
