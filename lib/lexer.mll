{
(* The standalone grammar covers the explicit core of Lean's Parser.Term. *)
(* A dependency scan ends at a documentation command. The full parser
   needs the documentation attached to the following declaration. *)
type mode = Header | Body
type doc = { start_line:int; start_column:int; content:string }
type token = { text : string; line : int; column : int; documented : doc option;
               interpolation : piece list option }
and piece = Lit of string | Embedded of token iarray
let token lexbuf =
  let p = Lexing.lexeme_start_p lexbuf in
  { documented = None; interpolation=None; text = Lexing.lexeme lexbuf; line = p.pos_lnum; column = p.pos_cnum - p.pos_bol + 1 }
(* Project inputs use Lexing.from_string. Only source-position
   notation needs Lean's zero-based Unicode scalar column. *)
let scalar_column buf t =
  let stop = buf.Lexing.lex_start_pos in
  let start = stop - t.column + 1 in
  if start < 0 then t.column-1 else
  let count = ref 0 in
  for i = start to stop-1 do
    if Bytes.get_uint8 buf.lex_buffer i land 0xc0 <> 0x80 then incr count
  done;
  !count

(* The byte lexer keeps identifiers such as h₁ and α together. Split
   reserved symbols even when they touch identifiers, as in ⟨hp,hq⟩. *)
let push_token acc t =
  let s = t.text in
  if s = "" || s.[0] = '"' || s.[0] = '\'' || String.for_all (fun ch -> Char.code ch < 128) s then t::acc else
  let part i j = {t with text=String.sub s i (j-i);column=t.column+i} in
  let rec scan acc start i =
    let save acc = if start=i then acc else part start i::acc in
    if i=String.length s then save acc else
    let d = String.get_utf_8_uchar s i in
    let j = i + Uchar.utf_decode_length d in
    match Uchar.to_int (Uchar.utf_decode_uchar d) with
    | 0xab ->
        (* Reserved symbols inside an escaped identifier are data. *)
        let rec skip i =
          if i>=String.length s then failwith "unterminated escaped identifier";
          let d = String.get_utf_8_uchar s i in
          let j = i + Uchar.utf_decode_length d in
          if Uchar.to_int (Uchar.utf_decode_uchar d) = 0xbb then j else skip j in
        scan acc start (skip j)
    | 0x2e when i=start ->
        (* The byte lexer may have swallowed the projection dot in
           ·.field as part of a qualified identifier. *)
        scan (part i j::acc) j j
    | 0x00d7 | 0x2295 ->
        (* Init.Notation and Init.Core also reserve ×' and ⊕'. *)
        let j = if j<String.length s && s.[j]='\'' then j+1 else j in
        scan (part i j::save acc) j j
    | 0x2039 | 0x203a | 0x2205 | 0x2208 | 0x2209 | 0x2223
    | 0x00b7 | 0x00ac | 0x2218 | 0x2200 | 0x2203 | 0x2227 | 0x2228
    | 0x2192 | 0x2190 | 0x2194 | 0x2260 | 0x2264 | 0x2265 | 0x27e8 | 0x27e9 | 0x2983 | 0x2984 | 0x25b8 ->
        scan (part i j::save acc) j j
    | _ -> scan acc start j
  in scan acc 0 0

}

let letter = ['a'-'z' 'A'-'Z' '_' '\128'-'\255']
let digit = ['0'-'9']
let hex = ['0'-'9' 'a'-'f' 'A'-'F']
let ident = letter (letter | digit | ['\'' '?' '!'])*
(* Lean.Parser.Basic.{nameLitAux,charLitFnAux}. Keep quoted names
   whole, including keywords that would otherwise split command spans. *)
let escape_id = "«" ([^ '\194' '\n'] | '\194' [^ '\187' '\n'])* "»"
let part = ident | escape_id
let byte = ['\128'-'\191']
let scalar = [^ '\128'-'\255' '\\' '\'' '\n' '\r'] | ['\194'-'\223'] byte
           | ['\224'-'\239'] byte byte | ['\240'-'\244'] byte byte byte
let escaped = '\\' (['\\' '"' '\'' 'r' 'n' 't'] | 'x' hex hex | 'u' hex hex hex hex)
rule raw mode = parse
  | '`' '`'? part ('.' part)* | part ('.' part)* | "decl_name%"
  | '\'' (scalar | escaped) '\'' { token lexbuf }
  | [' ' '\r' '\t']+ { raw mode lexbuf }
  | '\n' { Lexing.new_line lexbuf; raw mode lexbuf }
  | "--" [^ '\n']* { raw mode lexbuf }
  | "/--/" { if mode = Header then token lexbuf else raw mode lexbuf }
  | "/-!" { if mode = Header then token lexbuf else (comment 1 lexbuf; raw mode lexbuf) }
  | "/--" {
      if mode = Header then token lexbuf else
      let start = token lexbuf in
      let start_column = scalar_column lexbuf start + 3 in
      let buf = Buffer.create 128 in
      doc_comment buf 1 lexbuf;
      let doc = {start_line=start.line;start_column;content=Buffer.contents buf} in
      let t = raw mode lexbuf in {t with documented=Some doc} }
  | "/-" { comment 1 lexbuf; raw mode lexbuf }
  | '"' { token lexbuf }
  | "<;>" | "<$>" | "<*>" | "<*" | "*>" | ">>=" | ">>" | ">=>" | "<=<" | "=<<" | "<|>" | "<&&>" | "<||>"
  | "|||" | "^^^" | "&&&" | "<<<" | ">>>" | "~~~"
  | "0x" ['0'-'9' 'A'-'F' 'a'-'f']+ | "0b" ['0' '1']+ | "0o" ['0'-'7']+
  | ".." | "|>" | "<|" | "#[" | "==" | "<-" | "?_" | "&&" | "||" | "<=" | ">=" | "!=" | "++" | "::" | ":=" | "=>" | "->" | ".{" | digit+ { token lexbuf }
  | eof { token lexbuf }
  | _ { token lexbuf }
and bare_identifier = parse
  | ident eof { true }
  | _ | eof { false }
and doc_comment buf n = parse
  | "/-" { Buffer.add_string buf "/-"; doc_comment buf (n+1) lexbuf }
  | "-/" { if n>1 then (Buffer.add_string buf "-/"; doc_comment buf (n-1) lexbuf) }
  | '\n' { Lexing.new_line lexbuf; Buffer.add_char buf '\n'; doc_comment buf n lexbuf }
  | eof { failwith "unterminated documentation comment" }
  | _ as ch { Buffer.add_char buf ch; doc_comment buf n lexbuf }
and comment n = parse
  | "/-" { comment (n+1) lexbuf }
  | "-/" { if n > 1 then comment (n-1) lexbuf }
  | '\n' { Lexing.new_line lexbuf; comment n lexbuf }
  | eof { failwith "unterminated block comment" }
  | _ { comment n lexbuf }
and quoted interpolate buf = parse
  | '"' { false }
  | '{' {
      if interpolate then true
      else (Buffer.add_char buf '{'; quoted interpolate buf lexbuf) }
  | '\\' '{' {
      if not interpolate then failwith "invalid string escape";
      Buffer.add_char buf '{'; quoted interpolate buf lexbuf }
  | '\\' (['\\' '"' '\'' 'r' 'n' 't'] as c) {
      Buffer.add_char buf (match c with 'r' -> '\r' | 'n' -> '\n' | 't' -> '\t' | _ -> c);
      quoted interpolate buf lexbuf }
  | '\\' ('x' (hex hex as code) | 'u' (hex hex hex hex as code)) {
      let u = int_of_string ("0x" ^ code) in
      if not (Uchar.is_valid u) then failwith "invalid Unicode scalar in string";
      Buffer.add_utf_8_uchar buf (Uchar.of_int u); quoted interpolate buf lexbuf }
  | '\\' '\n' { Lexing.new_line lexbuf; gap interpolate buf lexbuf }
  | '\\' { failwith "invalid string escape" }
  | '\n' { Lexing.new_line lexbuf; Buffer.add_char buf '\n'; quoted interpolate buf lexbuf }
  | [^ '"' '\\' '\n' '{']+ as text { Buffer.add_string buf text; quoted interpolate buf lexbuf }
  | eof { failwith "unterminated string" }
and gap interpolate buf = parse
  | [' ' '\t' '\r']+ { gap interpolate buf lexbuf }
  | '\n' { failwith "additional newline in string gap" }
  | "" { quoted interpolate buf lexbuf }

{
(* Lean.Parser.StrInterpolation and slean-parser/safe/str_interpolation.
   An interpolant runs the ordinary lexer until its own closing brace.
   This keeps strings, comments and nested records in the term grammar,
   without letting an embedded keyword split the outer command. *)
let interpolation_context = function
  | {text=("s!"|"f!"|"m!"|"throwError");_}::_ -> true
  | _::{text="throwErrorAt";_}::_ -> true
  | _ -> false

let rec next ?(history=[]) buf =
  let start = raw Body buf in
  if start.text<>"\"" then start else
  let interpolate = interpolation_context history in
  let chunk = Buffer.create 32 in
  let rec pieces acc =
    let more = quoted interpolate chunk buf in
    let s = Buffer.contents chunk in
    if not (String.is_valid_utf_8 s) then failwith "invalid UTF-8 in string";
    if not interpolate then {start with text="\"" ^ s ^ "\""} else
    let acc = if s="" then acc else Lit s::acc in
    if more then begin
      Buffer.clear chunk;
      let tokens = embedded 0 [] in
      pieces (Embedded tokens::acc)
    end else
      let parts = if acc=[] then [Lit ""] else List.rev acc in
      {start with text="\"\"";interpolation=Some parts}
  and embedded depth acc =
    let t = next ~history:acc buf in
    match t.text with
    | "" -> failwith "unterminated interpolated expression"
    | "}" when depth=0 -> Iarray.of_list (List.rev ({t with text=""}::acc))
    | "}" -> embedded (depth-1) (t::acc)
    | "{" | ".{" -> embedded (depth+1) (t::acc)
    | _ ->
        let t = match t.text with
          | "panic!" | "unreachable!" -> {t with column=1+scalar_column buf t}
          | _ -> t in
        embedded depth (push_token acc t)
  in pieces []
}
