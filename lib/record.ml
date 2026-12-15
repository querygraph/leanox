(* Decode the exporter's application and binder records directly.
   These account for over 90% of Init. Unusual layouts, escapes and
   all other records go through the general JSON parser. Workers only
   decode ids. The reader resolves and checks them in source order. *)
type abstraction = Lambda | Forall of Env.binder
type t =
  | Application of int * int * int
  | Binder of { id : int; kind : abstraction; name : int; ty : int; body : int }
  | Json of Yojson.Basic.t
  | Invalid of string

let binder_info = function
  | "implicit" -> Env.Implicit
  | "strictImplicit" -> Strict
  | "instImplicit" -> Instance
  | _ -> Explicit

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

let finish s i suffix =
  if after s i suffix <> String.length s then raise Fallback

(* Both binder forms have the same fields. Only a plain alphabetic
   binderInfo can be read without unescaping a JSON string. *)
let binder s i =
  let start = after s i {|{"binderInfo":"|} in
  let rec stop j =
    if j >= String.length s then raise Fallback;
    match s.[j] with
    | 'a'..'z' | 'A'..'Z' -> stop (j+1)
    | '"' -> j
    | _ -> raise Fallback
  in
  let j = stop start in
  let info = binder_info (String.sub s start (j-start)) in
  let #(body,k) = number s (after s j {|","body":|}) in
  let #(name,k) = number s (after s k {|,"name":|}) in
  let #(ty,k) = number s (after s k {|,"type":|}) in
  #(info,body,name,ty,k)

let decode s =
  let json () =
    try Json (Yojson.Basic.from_string s) with Yojson.Json_error s -> Invalid s
  in
  let app = {|{"app":{"arg":|} and pi = {|{"forallE":|} and ie = {|{"ie":|} in
  try
    if String.starts_with ~prefix:app s then begin
      let #(arg,i) = number s (String.length app) in
      let #(fn,j) = number s (after s i {|,"fn":|}) in
      let #(id,k) = number s (after s j {|},"ie":|}) in
      finish s k "}";
      Application (id,fn,arg)
    end else if String.starts_with ~prefix:pi s then begin
      let #(info,body,name,ty,i) = binder s (String.length pi) in
      let #(id,j) = number s (after s i {|},"ie":|}) in
      finish s j "}";
      Binder {id; kind=Forall info; name; ty; body}
    end else if String.starts_with ~prefix:ie s then begin
      let #(id,i) = number s (String.length ie) in
      let #(_,body,name,ty,j) = binder s (after s i {|,"lam":|}) in
      finish s j "}}";
      Binder {id; kind=Lambda; name; ty; body}
    end else json ()
  with Fallback -> json ()

(* Decode blocks in parallel. Only the caller resolves references, in
   file order. It consumes the previous batch while the workers decode
   the next, then joins them. No line buffer escapes a batch. *)
let iter ~jobs next emit =
  let grain = 256 in
  let lines = Array.make 16384 "" in
  let rec read i =
    if i = Array.length lines then i else
    match next () with
    | None -> i
    | Some s -> lines.(i) <- s; read (i+1)
  in
  let block n k =
    let #(first,stop) = Parallel.range ~grain n k in
    Iarray.init (stop-first) (fun i -> decode lines.(first+i))
  in
  Parallel.with_workers (fun dispatch ->
    let pending = ref [: :] and line = ref 0 in
    let flush () =
      Iarray.iter (Iarray.iter (fun r -> incr line; emit !line r)) !pending;
      pending := [: :]
    in
    let pool n work = dispatch n ~main:(fun () -> flush (); work ()) work in
    let rec loop () =
      let n = read 0 in
      if n = 0 then flush () else begin
        let records = Parallel.init ~pool ~jobs ~grain:1 (Parallel.chunks ~grain n) (block n) in
        (* A single worker runs inline, without submitting to the pool. *)
        flush ();
        pending := records;
        loop ()
      end
    in
    loop ())
