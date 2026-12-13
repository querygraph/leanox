(* Init.Data.Format.Basic. Work groups contain only immutable items.
   A probe stops at the first hard break or overflow. Rendering and
   lookahead both use explicit stacks, including for left-nested appends. *)
module Pretty = struct
  type fragment = Doc of value | Text of string * int
  type group = { items : (fragment * Z.t) list; flat : bool; fill : bool; allow : bool }

  let integer = function
    | C ("Int.ofNat",[: N n :]) -> n
    | C ("Int.negSucc",[: N n :]) -> Z.neg (Z.succ n)
    | _ -> failwith "expected Int"
  let flag = function
    | C ("Bool.true",_) -> true | C ("Bool.false",_) -> false
    | _ -> failwith "expected Bool"
  let fill = function
    | C ("Std.Format.FlattenBehavior.fill",_) -> true
    | C ("Std.Format.FlattenBehavior.allOrNone",_) -> false
    | _ -> failwith "expected FlattenBehavior"
  let line_end s pos = match String.index_from_opt s pos '\n' with
    | None -> String.length s | Some i -> i
  (* [margin] is the width plus the starting column minus the indent.
     It stays fixed across the two halves of an append. *)
  type probe = Fits of Z.t | Break of bool | Overflow
  let rec measure room todo =
    if Z.sign room < 0 then Overflow else
    match todo with
    | [] -> Fits room
    | (item,flat,margin)::rest ->
        let more f = measure room ((f,flat,margin)::rest) in
        match item with
        | Doc (C ("Std.Format.nil",_)) -> measure room rest
        | Doc (C ("Std.Format.tag",[: _;f :])) -> more (Doc f)
        | Doc (C ("Std.Format.group",[: f;_ :])) ->
            measure room ((Doc f,true,margin)::rest)
        | Doc (C ("Std.Format.append",[: x;y :])) ->
            measure room ((Doc x,flat,margin)::(Doc y,flat,margin)::rest)
        | Doc (C ("Std.Format.nest",[: n;f :])) ->
            measure room ((Doc f,flat,Z.sub margin (integer n))::rest)
        | Doc (C ("Std.Format.line",_)) ->
            if flat then measure (Z.pred room) rest else Break false
        | Doc (C ("Std.Format.align",[: force :])) ->
            if flat && not (flag force) then measure room rest
            else if Z.lt room margin then measure (Z.sub (Z.mul (Z.of_int 2) room) margin) rest
            else Break false
        | Doc (C ("Std.Format.text",[: s :])) -> more (Text (string_value s,0))
        | Text (s,pos) ->
            let stop = line_end s pos in
            let room = Z.sub room (columns s pos stop) in
            if Z.sign room<0 then Overflow
            else if stop=String.length s then measure room rest else Break flat
        | _ -> failwith "expected Std.Format"

  let rec scan col room = function
    | [] -> Fits room
    | {items=[];_}::gs -> scan col room gs
    | ({items=(item,indent)::items;_} as g)::gs ->
        let margin = Z.sub (Z.add room col) indent in
        match measure room [item,g.flat,margin] with
        | Fits next -> scan col next ({g with items}::gs)
        | r -> r

  let push col width fill items gs =
    let g = {items;flat=not fill;fill;allow=true} in
    let flat = match scan col (Natural.sub width col) [g] with
      | Overflow | Break true -> false
      | Break false -> true
      | Fits room -> scan col room gs <> Overflow in
    {g with flat}

  let render f width indent column =
    let out = Buffer.create 128 in
    let spaces n =
      if Z.gt n (Z.of_int 8_000_000) then failwith "format indentation exceeds output budget";
      Buffer.add_string out (String.make (Z.to_int n) ' ') in
    let newline indent =
      let indent = Z.max Z.zero indent in
      Buffer.add_char out '\n'; spaces indent; indent in
    let rec run col = function
      | [] -> lean_string (Buffer.contents out)
      | {items=[];_}::gs -> run col gs
      | ({items=(item,i)::rest;_} as g)::gs ->
          let continue col items = run col ({g with items}::gs) in
          let resume col items =
            if g.allow then run col (push col width g.fill items gs::gs)
            else continue col items in
          match item with
          | Doc (C ("Std.Format.nil",_)) -> continue col rest
          | Doc (C ("Std.Format.tag",[: _;x :])) -> continue col ((Doc x,i)::rest)
          | Doc (C ("Std.Format.append",[: x;y :])) ->
              continue col ((Doc x,i)::(Doc y,i)::rest)
          | Doc (C ("Std.Format.nest",[: n;x :])) ->
              continue col ((Doc x,Z.add i (integer n))::rest)
          | Doc (C ("Std.Format.text",[: s :])) ->
              continue col ((Text (string_value s,0),i)::rest)
          | Text (s,pos) ->
              let stop = line_end s pos in
              Buffer.add_substring out s pos (stop-pos);
              if stop=String.length s then continue (Z.add col (columns s pos stop)) rest
              else resume (newline i) ((Text (s,stop+1),i)::rest)
          | Doc (C ("Std.Format.group",[: x;behavior :])) ->
              if g.flat then continue col ((Doc x,i)::rest)
              else
                let gs = {g with items=rest}::gs in
                run col (push col width (fill behavior) [Doc x,i] gs::gs)
          | Doc (C ("Std.Format.line",_)) ->
              if not g.fill then
                if g.flat then (Buffer.add_char out ' '; continue (Z.succ col) rest)
                else continue (newline i) rest
              else if not g.flat then resume (newline i) rest
              else
                let next = push col (Natural.sub width Z.one) true rest gs in
                if next.flat then (Buffer.add_char out ' '; run (Z.succ col) (next::gs))
                else resume (newline i) rest
          | Doc (C ("Std.Format.align",[: force :])) ->
              if g.flat && not (flag force) then continue col rest
              else if Z.lt col i then (spaces (Z.sub i col); continue i rest)
              else continue (newline i) rest
          | _ -> failwith "expected Std.Format"
    in run column [{items=[Doc f,indent];flat=false;fill=false;allow=false}]
end

let pretty f w i k = Pretty.render f (nat w) (nat i) (nat k)
