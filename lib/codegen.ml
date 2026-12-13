(* Emit ordinary OxCaml functions. Saturated globals use direct calls.
   Only partial applications and first-class functions need F closures.
   All identifiers are numeric. User data is emitted as quoted literals. *)
open Lower
open Printf

let arity = function
  | Code e -> List.length (fst (peel [] e))
  | Build (params,fields) -> params+fields
  | Eliminate r -> r.prefix + r.indices + 1
  | Primitive (_,n) -> n

let variable i = sprintf "_x%d" i
let args n = List.init n (sprintf "a%d")
let separated = String.concat " "
let closure names body =
  List.fold_right (fun s b -> sprintf "(F (fun %s -> %s))" s b) names body

let dynamic f xs =
  List.fold_left (fun fn x -> sprintf "(apply %s %s)" fn x) f xs

let direct id n xs =
  let count = List.length xs in
  if count < n then
    let missing = List.init (n-count) (sprintf "missing%d") in
    closure missing (sprintf "(%s %s)" id (separated (xs @ missing)))
  else
    let call = if n = 0 then id else sprintf "(%s %s)" id (separated (List.take n xs)) in
    dynamic call (List.drop n xs)

(* One addition by a loop-invariant natural. Keep the increment
   restricted to a literal or an already evaluated variable, so this
   transformation cannot introduce work or diagnostics on a zero trip. *)
let increment index params actual =
  match params,actual with
  | [a],[Call (Global "Nat.succ",[Var x])] when x=a -> Some (Number Z.one)
  | [a],[Call (Global "Nat.add",[x;y])] ->
      let stable = function
        | Var i -> i<>index && i<>a
        | Number _ -> true
        | _ -> false in
      (match x,y with
       | Var i,v when i=a && stable v -> Some v
       | v,Var i when i=a && stable v -> Some v
       | _ -> None)
  | _ -> None

(* Only expressions over the index, accumulator, captured naturals
   and checked arithmetic primitives may be replayed after overflow.
   Closures, branches, diagnostics and arbitrary calls stay generic. *)
let small_step index params actual =
  let captures = ref [] in
  let small i = sprintf "_small%d" i in
  let rec emit scope = function
    | Var i when List.mem i scope -> variable i
    | Var i ->
        if not (List.mem i !captures) then captures := i :: !captures;
        small i
    | Number z when Z.fits_int z && Z.sign z>=0 -> string_of_int (Z.to_int z)
    | Bind (i,v,b) ->
        sprintf "(let %s = %s in %s)" (variable i) (emit scope v) (emit (i::scope) b)
    | Call (Global "Nat.succ",[x]) -> sprintf "(small_add %s 1)" (emit scope x)
    | Call (Global "Nat.mul",[x; (Number _ as k)]) ->
        (* Keep a constant in the divisor position of the overflow
           guard. The compiler can calculate max_int / k once. *)
        sprintf "(small_mul %s %s)" (emit scope k) (emit scope x)
    | Call (Global op,[x;y]) ->
        let fn = match op with
          | "Nat.add" -> "small_add" | "Nat.sub" -> "small_sub" | "Nat.mul" -> "small_mul"
          | "Nat.div" -> "small_div" | "Nat.mod" -> "small_mod"
          | _ -> raise Specialize.Generic in
        sprintf "(%s %s %s)" fn (emit scope x) (emit scope y)
    | _ -> raise Specialize.Generic in
  match params,actual with
  | [acc],[arg] ->
      (match emit [index;acc] arg with
       | code ->
           let step = sprintf "(fun %s %s -> %s)" (variable index) (variable acc) code in
           (* Unbox once outside the loop. A non-immediate capture
              selects the ordinary arbitrary-precision loop. *)
           let guard fast generic =
             List.fold_right (fun i body ->
               let name = small i in
               sprintf "(match %s with N %s when Natural.immediate %s -> let %s = Z.to_int %s in %s | _ -> %s)"
                 (variable i) name name name name body generic)
               (List.sort Int.compare !captures) fast in
           Some (step,guard)
       | exception Specialize.Generic -> None)
  | _ -> None

let rec schema = function
  | Natural -> "Natural" | Boolean -> "Boolean" | StringArg -> "StringArg"
  | CharArg -> "CharArg" | NameArg -> "NameArg"
  | Enum ns -> sprintf "(Enum [%s])" (String.concat ";" (List.map (sprintf "%S") ns))
  | ArrayArg t -> sprintf "(ArrayArg %s)" (schema t)
  | ListArg t -> sprintf "(ListArg %s)" (schema t)
  | Pair (x,y) -> sprintf "(Pair (%s,%s))" (schema x) (schema y)

type unit_code = {
  header : string;
  functions : func iarray;
  code : string iarray;
  entries : string list;
  driver : string;
}

let prepare ~jobs ~fuel env names =
  if names = [] then failwith "compile requires at least one entry";
  if List.length (List.sort_uniq String.compare names) <> List.length names then
    failwith "duplicate entry";
  let entries = List.map (entry ~fuel env) names in
  let functions = program ~jobs ~fuel env names in
  let plans = Hashtbl.create 16 in
  let globals = Hashtbl.create (Iarray.length functions) in
  Iarray.iteri (fun i f ->
    Option.iter (Hashtbl.add plans f.decl.name) (Specialize.plan f);
    Hashtbl.add globals f.decl.name (sprintf "g%d" i,arity f.body)) functions;
  let checked = Loop_codegen.validated env globals in
  let global name xs =
    let id,n = Hashtbl.find globals name in direct id n xs
  in
  let rec expr = function
    | Erased -> "E"
    | Var i -> variable i
    | Number z when Z.fits_int z -> sprintf "(N (Z.of_int %d))" (Z.to_int z)
    | Number z -> sprintf "(N (Z.of_string %S))" (Z.to_string z)
    | Text s -> sprintf "(lean_string %S)" s
    | Lambda (x,b) -> closure [variable x] (expr b)
    | Bind (x,v,b) -> sprintf "(let %s = %s in %s)" (variable x) (expr v) (expr b)
    | Field (_,i,x) -> sprintf "(field %d %s)" i (expr x)
    | Branch (p,t,f) ->
        sprintf "(match %s with C (\"Bool.true\",_) -> %s | C (\"Bool.false\",_) -> %s | _ -> failwith \"invalid condition\")"
          (expr p) (expr t) (expr f)
    | Global name -> global name []
    | Call (Global "String.append",[Call (Global "String.append",_) as left;right]) ->
        (* The interpolation macro produces a left spine. Copy each
           UTF-8 fragment once instead of rebuilding each prefix. *)
        let rec parts acc = function
          | Call (Global "String.append",[l;r]) -> parts (expr r :: acc) l
          | t -> expr t :: acc in
        sprintf "(concat_strings [%s])" (String.concat ";" (parts [expr right] left))
    | Call (Global "Nat.rec",_::base::Lambda (k,Lambda (ih,step))::n::rest) ->
        (* Cases without an induction hypothesis take constant time,
           even on an arbitrarily large natural. *)
        let params,tail = peel [] step in
        let body = match tail with
          | Call (Var f,actual) when f = ih && params <> [] &&
              List.length params = List.length actual && not (List.exists (uses ih) actual) ->
              (* Tail calls can descend directly with the accumulator.
                 The base is evaluated only at zero. *)
              let xs = List.map variable params in
              let entry = match increment k params actual with
                | Some inc -> sprintf "(descend_add descend (nat %s) %s %s)"
                    (expr n) (separated xs) (expr inc)
                | None ->
                    let generic = sprintf "(descend count0 %s)" (separated xs) in
                    let run = match small_step k params actual with
                      | Some (step,guard) ->
                          guard (sprintf "(descend_small %s descend count0 %s)" step (separated xs)) generic
                      | None -> generic in
                    sprintf "(let count0 = nat %s in %s)" (expr n) run in
              let loop = sprintf "(let rec descend count %s = if Z.equal count Z.zero then %s else let pred = Z.pred count in let %s = N pred in descend pred %s in %s)"
                (separated xs) (dynamic (expr base) xs) (variable k)
                (separated (List.map expr actual))
                (closure xs entry) in
              loop
          | _ when not (uses ih step) ->
            sprintf "(let limit = nat %s in if Z.equal limit Z.zero then %s else let %s = N (Z.pred limit) in %s)"
              (expr n) (expr base) (variable k) (expr step)
          | _ ->
            sprintf "(fold_nat %s (fun %s %s -> %s) %s)"
              (expr base) (variable k) (variable ih) (expr step) (expr n)
        in dynamic body (List.map expr rest)
    | Call (Global (("ForIn.forIn"|"ForIn'.forIn'") as name),xs) ->
        (match Loop_codegen.recognize checked name xs with
         | Some loop -> Loop_codegen.emit ~expr ~inline loop
         | None -> global name (List.map expr xs))
    | Call (Global name,xs) ->
        let generic () = global name (List.map expr xs) in
        (match Hashtbl.find_opt plans name with
         | Some plan ->
             (match Specialize.instantiate plan xs with
              | major,more,cases -> eliminate major more cases
              | exception Specialize.Generic -> generic ())
         | None -> generic ())
    | Call (f,xs) -> dynamic (expr f) (List.map expr xs)
  and eliminate major more cases =
    let open Specialize in
    let names = List.init (List.length more) (sprintf "acc%d") in
    let branch b =
      let body = List.fold_right (fun (ih,field) code ->
        let step = closure names (sprintf "(walk %s %s)" (variable field) (separated names)) in
        sprintf "let %s = %s in %s" (variable ih) step code) b.recursive (expr b.body) in
      let body = List.fold_right2 (fun x a code ->
        sprintf "let %s = %s in %s" (variable x) a code) b.extra names body in
      sprintf "| C (%S,[: %s :]) -> %s" b.ctor
        (String.concat ";" (List.map variable b.fields)) body in
    let data = if List.exists (fun b -> b.ctor = "String.ofByteArray" || b.ctor = "Array.mk") cases
      then "as_ctor data" else "data" in
    let branches = String.concat "\n" (List.map branch cases) in
    let rec_ = if List.exists (fun b -> b.recursive <> []) cases then "rec " else "" in
    sprintf "(let %swalk data %s = match %s with\n%s\n| _ -> failwith \"unexpected constructor\" in walk %s %s)"
      rec_ (separated names) data branches (expr major) (separated (List.map expr more))
  and inline fn xs =
    match fn,xs with
    | Lambda (x,b),v::rest ->
        let body = inline b rest in
        if uses x b then sprintf "(let %s = %s in %s)" (variable x) v body else body
    | _ -> dynamic (expr fn) xs
  in
  let emit i =
    let f = Iarray.get functions i in
    let id,n = Hashtbl.find globals f.decl.name in
    let define keyword params rhs =
      sprintf "%s %s %s =\n  %s\n" keyword id (separated params) rhs
    in
    match f.body with
    | Code e ->
        let xs,b = peel [] e in
        let keyword = match Env.Names.find_opt f.decl.name env.inline_attrs with
          | Some NoInline when xs<>[] -> "let[@inline never]"
          | _ -> "let" in
        define keyword (List.map variable xs) (expr b)
    | Build (params,_) ->
        let xs = args n in
        define "let" xs (sprintf "C (%S,[: %s :])" f.decl.name
          (String.concat ";" (List.drop params xs)))
    | Primitive (name,_) -> define "let" [] name
    | Eliminate r ->
        let group = i > 0 &&
          let prev = Iarray.get functions (i-1) in
          prev.decl.line = f.decl.line &&
          match prev.body with Eliminate _ -> true | _ -> false in
        let xs = args n in
        let case (ctor,count,rhs) =
          let fields = List.init count (sprintf "f%d") in
          let body = inline rhs (List.take r.prefix xs @ fields) in
          sprintf "| C (%S,[: %s :]) -> %s" ctor (String.concat ";" fields) body
        in
        let body = match r.proof,r.cases with
          | Some fields,[_,_,rhs] ->
              let values = List.map (function
                | None -> "E" | Some i -> List.nth xs i) fields in
              inline rhs (List.take r.prefix xs @ values)
          | Some _,[] -> "failwith \"unreachable proof elimination\""
          | Some _,_ -> failwith ("unsupported proof elimination in " ^ f.decl.name)
          | None,_ ->
              let major = sprintf "a%d" (n-1) in
              let major = if List.exists (fun (ctor,_,_) -> ctor = "String.ofByteArray" || ctor = "Array.mk") r.cases
                then "as_ctor " ^ major else major in
              sprintf "(match %s with\n  %s\n  | _ -> failwith %S)" major
                (String.concat "\n  " (List.map case r.cases))
                ("unexpected constructor in " ^ f.decl.name)
        in define (if group then "and" else "let rec") xs body
  in
  let code = Parallel.init ~jobs ~grain:1 (Iarray.length functions) emit in
  (* Panic diagnostics are observable. Mark callers along reverse edges
     once, so an unrelated entry cannot disable parallel traversals. *)
  let callers = Hashtbl.create 16 and pending = Queue.create () in
  Iarray.iter (fun f ->
    (match f.body with
     | Primitive (("panic"|"panic_at"|"array_get_bang"),_) -> Queue.add f.decl.name pending
     | _ -> ());
    Dependencies.iter (fun callee -> Hashtbl.add callers callee f.decl.name) f.deps) functions;
  let diagnostics = Hashtbl.create 16 in
  while not (Queue.is_empty pending) do
    let id = Queue.take pending in
    if not (Hashtbl.mem diagnostics id) then begin
      Hashtbl.add diagnostics id ();
      List.iter (fun caller -> Queue.add caller pending) (Hashtbl.find_all callers id)
    end
  done;
  let exports = List.map (fun (name,types) ->
    sprintf "%S,([%s],%b,%s)" name (String.concat ";" (List.map schema types))
      (not (Hashtbl.mem diagnostics name)) (global name []))
    entries in
  let b = Buffer.create 32768 in
  let put s = Buffer.add_string b s; Buffer.add_char b '\n' in
  put "(* Generated by Leanox. *)";
  put "module Parallel = struct";
  put Parallel_source.source;
  put "end";
  put "module Natural = struct";
  put Natural_source.source;
  put "end";
  put "module Hash64 = struct";
  put Hash64_source.source;
  put "end";
  put Runtime_source.source;
  if Iarray.exists (fun f -> match f.body with
    | Primitive (id,_) -> String.starts_with ~prefix:"array_" id || id="list_to_array"
    | _ -> false) functions then put Arrays_source.source;
  if Iarray.exists (fun f -> match f.body with
    | Primitive ("pretty",_) -> true | _ -> false) functions then put Pretty_source.source;
  let driver = "let () = main [\n" ^ String.concat ";\n" exports ^ "\n]\n" in
  {header=Buffer.contents b;functions;code;entries=names;driver}

let flat unit_ =
  String.concat "\n" (unit_.header :: Iarray.to_list unit_.code @ [unit_.driver])

let generate ~jobs ~fuel env names = flat (prepare ~jobs ~fuel env names)

(* Assign each entry to a compilation unit. A function reached from two
   different units moves to the base along with all its dependencies.
   The owner of each function changes at most twice. Adjacent eliminators
   in the same recursive definition must always move together. *)
let partition ~jobs unit_ =
  let n = Iarray.length unit_.functions in
  let count = min jobs (List.length unit_.entries) in
  let owners = Array.make n (-1) in
  let index = Hashtbl.create n in
  Iarray.iteri (fun i f -> Hashtbl.add index f.decl.name i) unit_.functions;
  let rec visit owner i =
    let previous = owners.(i) in
    if previous <> owner && previous <> 0 then begin
      let owner = if previous = -1 then owner else 0 in
      owners.(i) <- owner;
      let f = Iarray.get unit_.functions i in
      Dependencies.iter (fun name -> visit owner (Hashtbl.find index name)) f.deps;
      match f.body with
      | Eliminate _ ->
          let join j =
            if j >= 0 && j < n then
              let other = Iarray.get unit_.functions j in
              match other.body with
              | Eliminate _ when other.decl.line = f.decl.line -> visit owner j
              | _ -> ()
          in join (i-1); join (i+1)
      | _ -> ()
    end
  in
  List.iteri (fun i name -> visit (1 + (i mod count)) (Hashtbl.find index name)) unit_.entries;
  let groups = Array.init (count+1) (fun _ -> Buffer.create 2048) in
  Iarray.iteri (fun i code ->
    Buffer.add_string groups.(owners.(i)) code;
    Buffer.add_char groups.(owners.(i)) '\n') unit_.code;
  let base = unit_.header ^ Buffer.contents groups.(0) in
  let parts = List.filter_map (fun b ->
    if Buffer.length b = 0 then None else Some ("open Leanox_base\n" ^ Buffer.contents b))
    (List.tl (Array.to_list groups)) in
  let modules = List.mapi (fun i part -> sprintf "Leanox_part%d" i,part) parts in
  let open_parts = List.map (fun (m,_) -> "open " ^ m ^ "\n") modules in
  let driver = "open Leanox_base\n" ^ String.concat "" open_parts ^ unit_.driver in
  base,Iarray.of_list modules,driver
