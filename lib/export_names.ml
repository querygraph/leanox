(* The names of a regular export: each a prefix, which is an earlier
   name, and a part. They are numbered in file order and there are
   millions, but few are ever asked for: most only lead to others. So
   they stay outside the collector's heap, a row of numbers for each and
   all their text in one buffer, and a name is spelled when asked for.

   A worker writes the names of its block into a table like the one that
   holds them all, and [append] adds one to the other. Whatever is not
   regular is a [Failure]. *)
type t = {
  mutable rows : Ints.t;      (* three numbers a name: prefix, end of the part's text, state *)
  text : Buffer.t;
  mutable length : int;
  mutable first : int;        (* the number of the first name *)
  mutable known : int;        (* names from here on are not defined yet *)
  spelled : string Dynarray.t;
}

(* The state: a part that is text or a number, a name whose record the
   general decoder reads, or, from [spelled] on, where its spelling is. *)
let text = 0 and number = 1 and elsewhere = 2 and spelled = 3

let width = 3
let create () = { rows = Ints.make_owned (width * 64) 0; text = Buffer.create 256; length = 0;
                  first = 0; known = 0; spelled = Dynarray.create () }
let clear t = t.length <- 0; t.first <- 0; Buffer.clear t.text
let give_back t = Ints.free t.rows

let[@inline] row t i k = Ints.get t.rows (width * (i - t.first) + k)
let[@inline] stop t i = if i < t.first then 0 else row t i 1

let reserve t n =
  let extra = width * (t.length + n) - Ints.length t.rows in
  if extra > 0 then begin
    let rows = Ints.grow ~make:Ints.make_owned t.rows extra 0 in
    Ints.free t.rows; t.rows <- rows
  end

(* The next name, whose part ends the text. *)
let push t id prefix state =
  if t.length = 0 then t.first <- id;
  if id <> t.first + t.length || prefix < 0 || prefix > id || Buffer.length t.text > Ints.longest
  then failwith "irregular names";
  reserve t 1;
  let p = width * t.length in
  Ints.set t.rows p prefix; Ints.set t.rows (p+1) (Buffer.length t.text); Ints.set t.rows (p+2) state;
  t.length <- t.length + 1

(* A name whose part is the bytes of [data] from [start] to [stop]. *)
let add t id ~prefix state data start stop =
  if prefix = id then failwith "irregular names";
  Buffer.add_subbytes t.text data start (stop - start);
  push t id prefix state

(* A name whose record is passed on: [define] gives it its spelling. *)
let expect t id = push t id 0 elsewhere

(* The last name, or -1. *)
let last t = t.first + t.length - 1

(* The names of the next block. They count as defined once [known] says so. *)
let append t block =
  if block.length > 0 then begin
    if block.first <> t.length || Buffer.length t.text + Buffer.length block.text > Ints.longest
    then failwith "irregular names";
    reserve t block.length;
    let base = Buffer.length t.text and at = width * t.length in
    for i = 0 to block.length - 1 do
      let from = width * i and p = at + width * i in
      Ints.set t.rows p (Ints.get block.rows from);
      Ints.set t.rows (p+1) (base + Ints.get block.rows (from+1));
      Ints.set t.rows (p+2) (Ints.get block.rows (from+2))
    done;
    Buffer.add_buffer t.text block.text;
    t.length <- t.length + block.length
  end

let spell_as t i s =
  Dynarray.add_last t.spelled s;
  Ints.set t.rows (width * i + 2) (spelled + Dynarray.length t.spelled - 1)

(* As Reader.decode spells a name record. *)
let rec spell t i =
  if i < 0 || i >= t.known then failwith (Printf.sprintf "undefined name id %d" i);
  let state = row t i 2 in
  if state >= spelled then Dynarray.get t.spelled (state - spelled)
  else begin
    if state = elsewhere then failwith "irregular names";
    let pre = spell t (row t i 0) and start = stop t (i-1) in
    let part = Buffer.sub t.text start (stop t i - start) in
    let part = if state = text then Env.name_part part else part in
    let s = if pre = "" then part else pre ^ "." ^ part in
    spell_as t i s; s
  end

(* The spelling of the first name not yet known. *)
let define t i s =
  if i = t.length then expect t i;
  if i <> t.known || row t i 2 <> elsewhere then failwith "irregular names";
  t.known <- i + 1;
  spell_as t i s

(* The table [Reader.decode] sees. *)
let table t : string Export_ids.t = { add = define t; find = spell t }
