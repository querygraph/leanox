(* Lean src/LeanExport/Basic.lean, slean-export/src/lib.rs.
   Preserve the exporter's sharing, including sparse, nonmonotone ids. *)
open Term
open Env

let fail fmt = Printf.ksprintf failwith fmt
let obj : Yojson.Basic.t -> _ = function `Assoc xs -> xs | _ -> fail "expected object"
let get x key = match List.assoc_opt key (obj x) with
  | Some v -> v | None -> fail "missing %s" key
let int = function `Int i when i >= 0 && i < max_int -> i | _ -> fail "expected natural number"
let string = function `String s -> s | _ -> fail "expected string"
let bool = function `Bool b -> b | _ -> fail "expected boolean"
let list f = function `List xs -> List.map f xs | _ -> fail "expected array"
let number x k = int (get x k)
let tag x =
  match List.filter (fun (k,_) -> k <> "ie" && k <> "in" && k <> "il") (obj x) with
  | [pair] -> pair | _ -> fail "expected a single record kind"

(* Keep the dense prefix in fixed-size pages. Appending a page never
   copies terms already read. The first entry initializes the page,
   and the length keeps the unused tail inaccessible. *)
let table label =
  let size = 4096 in
  let pages = Dynarray.create () and length = ref 0 and sparse = Hashtbl.create 8 in
  let page i = Dynarray.get pages (i / size) in
  let add i v =
    if i < !length || (Hashtbl.length sparse > 0 && Hashtbl.mem sparse i) then
      fail "duplicate %s id %d" label i;
    if i = !length then begin
      if i mod size = 0 then Dynarray.add_last pages (Array.make size v)
      else (page i).(i mod size) <- v;
      incr length
    end else Hashtbl.add sparse i v
  and find i =
    if i < !length then (page i).(i mod size)
    else match Hashtbl.find_opt sparse i with
      | Some v -> v | None -> fail "undefined %s id %d" label i
  in add,(fun x -> find (int x)),find

let at line f =
  try f () with
  | Failure s | Yojson.Json_error s | Invalid_argument s -> fail "line %d: %s" line s

(* Decode and validate in file order. The target chooses how to
   represent expression links and whether to retain binder metadata. *)
let[@inline always] decode ~jobs ~make ~abstraction ~declare fill =
  let add_name,name,name_id = table "name" and add_level,level,_ = table "level"
  and add_expr,expr,expr_id = table "expression" in
  add_name 0 ""; add_level 0 Level.Zero;
  let decls = ref [] in
  let consume line x =
    let k,v = tag x in
    let keys = List.filter_map (function
      | ("ie" | "in" | "il" as key),_ -> Some key | _ -> None) (obj x)
    in
    let n key = name (get v key) and e key = expr (get v key) in
    let add d kind =
      if List.assoc_opt "isUnsafe" (obj d) |> Option.fold ~none:false ~some:bool
      then fail "unsafe declaration";
      let params = list name (get d "levelParams") in
      let name = name (get d "name") in
      if name = "" then fail "anonymous declaration";
      if List.length (List.sort_uniq String.compare params) <> List.length params
      then fail "duplicate universe parameter in %s" name;
      let ty = expr (get d "type") in
      decls := declare ~name ~params ~line ty kind :: !decls
    in
    match keys with
    | ["in"] ->
        let pre = n "pre" in
        let part = match k with
          | "str" ->
              let s = string (get v "str") in
              Env.name_part s
          | "num" -> string_of_int (number v "i")
          | _ -> fail "unknown name %s" k
        in add_name (number x "in") (if pre = "" then part else pre ^ "." ^ part)
    | ["il"] ->
        let l = match k,v with
          | "succ",_ -> Level.Succ (level v)
          | "param",_ -> Param (name v)
          | "max",`List [u;w] -> Max (level u,level w)
          | "imax",`List [u;w] -> Imax (level u,level w)
          | _ -> fail "invalid level %s" k
        in add_level (number x "il") l
    | ["ie"] ->
        let term = match k with
          | "mdata" -> e "expr"
          | "lam" | "forallE" ->
              ignore (n "name");
              let ty = e "type" and body = e "body" in
              let kind = match k,List.assoc_opt "binderInfo" (obj v) with
                | "lam",_ -> Record.Lambda
                | _,Some (`String info) -> Forall (Record.binder_info info)
                | _ -> Forall Explicit in
              abstraction kind ty body
          | _ -> make (match k with
            | "bvar" -> Bound (int v)
            | "sort" -> Sort (level v)
            | "natVal" ->
                let s = string v in
                if s = "" || not (String.for_all (function '0'..'9' -> true | _ -> false) s)
                then fail "invalid Nat literal";
                Nat (Z.of_string s)
            | "strVal" -> Str (string v)
            | "const" -> Const (n "name",list level (get v "us"))
            | "app" -> App (e "fn",e "arg")
            | "letE" ->
                ignore (n "name");
                let ty = e "type" and b = e "body" in
                Let (ty,e "value",b)
            | "proj" -> Proj (n "typeName",number v "idx",e "struct")
            | _ -> fail "unknown expression %s" k)
        in
        add_expr (number x "ie") term
    | [] ->
        (match k with
         | "meta" when line = 1 ->
             let ver = string (get (get v "format") "version") in
             if not (String.starts_with ~prefix:"3." ver) then fail "unsupported format %s" ver
         | "axiom" -> add v Axiom
         | "def" ->
             if string (get v "safety") <> "safe" then fail "unsupported definition safety";
             let rank = match List.assoc_opt "hints" (obj v) with
               | Some (`String "abbrev") -> max_int
               | Some (`Assoc [("regular",h)]) -> int h
               | _ -> 0
             in add v (Definition (rank,e "value"))
         | "thm" -> add v (Theorem (e "value"))
         | "opaque" -> add v (Opaque (e "value"))
         | "quot" ->
             let expected = match string (get v "kind") with
               | "type" -> "Quot" | "ctor" -> "Quot.mk"
               | "ind" -> "Quot.ind" | "lift" -> "Quot.lift"
               | _ -> fail "invalid quotient kind"
             in
             if n "name" <> expected then fail "incorrect name for %s" expected;
             add v Quotient
         | "inductive" ->
             let each key f = List.iter f (list Fun.id (get v key)) in
             let names key = List.map (fun d -> name (get d "name")) (list Fun.id (get v key)) in
             let types = names "types" in
             if types = [] then fail "empty inductive block";
             let family d =
               if list name (get d "all") <> types then fail "inconsistent mutual group";
               types
             in
             let nested = number (List.hd (list Fun.id (get v "types"))) "numNested" in
             let recs = names "recs" in
             if nested > List.length recs then fail "missing nested recursors";
             let expected = List.map (fun s -> s ^ ".rec") types @
               List.init nested (fun i -> Printf.sprintf "%s.rec_%d" (List.hd types) (i+1)) in
             if List.sort compare recs <> List.sort compare expected then
               fail "wrong recursor set for %s" (List.hd types);
             each "types" (fun d -> add d (Inductive {
               params = number d "numParams"; indices = number d "numIndices";
               all = family d; nested = number d "numNested"; reflexive = bool (get d "isReflexive");
               ctors = list name (get d "ctors"); recursive = bool (get d "isRec") }));
             each "ctors" (fun d -> add d (Constructor {
               parent = name (get d "induct"); index = number d "cidx"; params = number d "numParams";
               fields = number d "numFields" }));
             each "recs" (fun d ->
               let params = number d "numParams" in
               let rule r = { ctor = name (get r "ctor"); fields = number r "nfields";
                              rhs = expr (get r "rhs") } in
               let motives = number d "numMotives" and minors = number d "numMinors" in
               if motives <> List.length recs || minors > max_int - motives ||
                  params > max_int - motives - minors then fail "invalid recursor arity";
               add d (Recursor { params; all = family d; motives; minors; indices = number d "numIndices";
                 prefix = params + motives + minors;
                 k = bool (get d "k"); rules = list rule (get d "rules") }))
         | _ -> fail "unknown declaration %s" k)
    | _ -> fail "ambiguous record"
  in
  Record_stream.iter ~jobs fill (fun line r ->
    at line (fun () -> match r with
      | Record.Json x -> consume line x
      | Invalid s -> fail "%s" s
      | Binder {id; kind; name; ty; body} ->
          ignore (name_id name);
          let ty = expr_id ty and body = expr_id body in
          add_expr id (abstraction kind ty body)
      | Application (id,fn,arg) -> add_expr id (make (App (expr_id fn,expr_id arg)))));
  if !decls = [] then fail "no declarations";
  List.rev !decls

let load ~jobs fill =
  let a = arena ~shared:true in
  let hidden = Ids.create 128 in
  let binders t = Option.value ~default:[] (Ids.find_opt hidden t.id) in
  let abstraction kind ty body =
    match kind with
    | Record.Lambda -> make a (Lam (ty,body))
    | Forall info ->
        let term = make a (Pi (ty,body)) in
        let args = Env.cons info (binders body) in
        if args <> [] then Ids.add hidden term.id args;
        term
  in
  let declare ~name ~params ~line ty kind =
    { (Env.signature ~name ~params ~line ty) with kind; binders=binders ty;
      domains=Env.domains binders ty; body_binders=Env.body_binders binders kind } in
  let ds = decode ~jobs ~make:(make a) ~abstraction ~declare fill in
  Env.of_list ~last_id:a.next ds

let read ~jobs ic = load ~jobs (Record_stream.channel ic)

let file ~jobs path = In_channel.with_open_bin path (read ~jobs)

(* The resident builder compares exact prelude bytes and decodes the
   same snapshot, even when the file is being replaced concurrently. *)
let of_string ~jobs text = load ~jobs (Record_stream.string text)

(* LeanExport shares alpha-equivalent types. Read each constant's own
   binder information separately when freezing the standalone prelude. *)
let binder_metadata path =
  let component = function
    | `String s -> Env.name_part s | `Int i -> string_of_int i
    | _ -> fail "invalid Lean name" in
  let name x = String.concat "." (list component x) in
  let kind = function
    | 'e' -> Explicit | 'i' -> Implicit | 's' -> Strict | 'c' -> Instance
    | _ -> fail "invalid Lean binder kind" in
  let names = Hashtbl.create 1024 in
  In_channel.with_open_bin path (fun ic ->
    let rec loop () = match In_channel.input_line ic with
      | None -> ()
      | Some s ->
          (match Yojson.Basic.from_string s with
           | `List [n;`String bs;ls] ->
               Hashtbl.add names (name n) (List.init (String.length bs) (fun i -> kind bs.[i]),list name ls)
           | _ -> fail "invalid Lean binder metadata");
          loop () in
    loop ());
  fun n -> match Hashtbl.find_opt names n with
    | Some b -> b | None -> fail "binder data missing for %s" n
