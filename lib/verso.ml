(* Inline Lean roles in declaration docstrings. Track Unicode scalar
   columns in the host file, even when the input uses CRLF. *)
let iter (doc:Lexer.doc) check =
  let s = doc.content in
  let len = String.length s in
  let line = ref doc.start_line and column = ref doc.start_column in
  let advance i =
    if s.[i]='\n' then (incr line; column := 0)
    else if Char.code s.[i] land 0xc0 <> 0x80 then incr column in
  let rec close ticks run i =
    if run=ticks && (i=len || s.[i]<>'`') then Some i
    else if i=len then None
    else close ticks (if s.[i]='`' then run+1 else 0) (i+1) in
  let rec scan i =
    if i<len then
    if s.[i]='\\' && i+1<len then (advance i; advance (i+1); scan (i+2))
    else if s.[i]='`' then begin
      let rec opening j = if j<len && s.[j]='`' then opening (j+1) else j in
      let start = opening i in
      let ticks = start-i in
      let role = if i=0 || s.[i-1]<>'}' then None else
        match String.rindex_from_opt s (i-1) '{' with
        | None -> None
        | Some j ->
            let name = String.trim (String.sub s (j+1) (i-j-2)) in
            if name="lean" then Some ""
            else if String.starts_with ~prefix:"lean " name then
              Some (String.trim (String.sub name 5 (String.length name-5)))
            else None in
      for j=i to start-1 do advance j done;
      match close ticks 0 start with
      | None -> if Option.is_some role then failwith "unterminated inline Lean role" else scan start
      | Some stop ->
          Option.iter (fun args -> check !line !column args (String.sub s start (stop-start-ticks))) role;
          for j=start to stop-1 do advance j done;
          scan stop
    end else (advance i; scan (i+1)) in
  scan 0

(* Inline terms are elaborated in the declaration's telescope. Reopen
   the checked signature in order so later parameters see the same
   locals as earlier ones. A name found only in the implementation
   of an explicitly typed definition is out of scope here. *)
let context (c : Type_checker.checker) vs =
  let open Term in
  List.iter (fun (_,_,x) -> c.a.locals <- max c.a.locals x.top) vs;
  let rec bind ctx names kinds domains ty =
    match names,ty.node with
    | name::rest,Pi (dom,body) ->
        let kind,kinds = Env.next_binder kinds in
        let x = fresh c.a (Recursor.domain dom) in
        let domains = match domains with
          | [] -> []
          | ks::more ->
              if ks <> Env.explicit then c.local_binders <- (x.id,([],ks)) :: c.local_binders;
              more in
        let ctx = if name = "_" || name = "" then ctx else (name,x)::ctx in
        let ctx = if kind = Env.Instance || Application.class_type c.env dom
          then ("$instance",x)::ctx else ctx in
        bind ctx rest kinds domains (inst c.a body x)
    | _ -> ctx in
  let d = c.decl in
  bind (Section.context vs) d.labels d.binders d.domains d.ty

let stream code =
  let buf = Lexing.from_string code in
  let rec tokens acc =
    let t = Lexer.next ~history:acc buf in
    if t.text="" then Iarray.of_list (List.rev (t::acc))
    else tokens (Lexer.push_token acc t) in
  let tokens = tokens [] in
  Parser.{tactics=Tactic_syntax.core;tokens;pos=0;stop=Iarray.length tokens-1;dots=None;proofs=ref 0}

let parse args st =
  let expected = if args="" then None else
    let a = stream args in
    Parser.need a "("; Parser.need a "type"; Parser.need a ":=";
    let s = Parser.pop a in
    if not (String.starts_with ~prefix:"\"" s) then Parser.error a "expected quoted type";
    Parser.need a ")";
    if Parser.peek a<>"" then Parser.error a "unexpected role argument";
    let ty = stream (String.sub s 1 (String.length s-2)) in
    let t = Parser.term ty in
    if Parser.peek ty<>"" then Parser.error ty "unexpected token in type";
    Some t in
  let syntax = Parser.term st in
  let ty = Parser.annotation st in
  if Parser.peek st<>"" then Parser.error st "unexpected token in documentation";
  match expected,ty with
  | Some _,Some _ -> failwith "two expected types for inline Lean"
  | Some t,None | None,Some t -> Parser.Typed (syntax,t)
  | _ -> syntax

(* Recover an offending token only when it has a unique source position.
   Otherwise keep the code span's start. Lexer columns are one-based bytes. *)
let location row col code (st:Parser.stream) msg =
  let prefix = "type mismatch for " in
  if not (String.starts_with ~prefix msg) then row,col else
  let stop = Option.value ~default:(String.length msg) (String.index_opt msg '\n') in
  let text = String.sub msg (String.length prefix) (stop - String.length prefix) in
  match List.filter (fun (t:Lexer.token) -> t.text=text) (Iarray.to_list st.tokens) with
  | [t] ->
      let s = List.nth (String.split_on_char '\n' code) (t.line-1) in
      let column = ref (if t.line=1 then col else 0) in
      for i=0 to min (t.column-2) (String.length s-1) do
        if Char.code s.[i] land 0xc0 <> 0x80 then incr column
      done;
      row+t.line-1,!column
  | _ -> row,col
