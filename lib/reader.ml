(* Lean src/LeanExport/Basic.lean, slean-export/src/lib.rs.
   Preserve the exporter's sharing, including sparse, nonmonotone ids. *)
open Term
open Env

let fail fmt = Printf.ksprintf failwith fmt
let obj : Yojson.Basic.t -> _ = function `Assoc xs -> xs | _ -> fail "expected object"
let get x key = match List.assoc_opt key (obj x) with
  | Some v -> v | None -> fail "missing %s" key
let int = function `Int i when i >= 0 && i < max_int -> i | _ -> fail "expected natural number"
(* Lean's strings, names included, are sequences of Unicode scalars. The
   JSON parser takes any bytes, and lets an escape spell a surrogate. *)
let string = function
  | `String s when String.is_valid_utf_8 s -> s
  | `String _ -> fail "invalid UTF-8"
  | _ -> fail "expected string"
let bool = function `Bool b -> b | _ -> fail "expected boolean"
let list f = function `List xs -> List.map f xs | _ -> fail "expected array"
let number x k = int (get x k)
let tag x =
  match List.filter (fun (k,_) -> k <> "ie" && k <> "in" && k <> "il") (obj x) with
  | [pair] -> pair | _ -> fail "expected a single record kind"

let at line f =
  try f () with
  | Failure s | Yojson.Json_error s | Invalid_argument s -> fail "line %d: %s" line s

(* An export of a format this reader does not know: neither right nor wrong. *)
exception Unsupported of string

(* The rules an export is checked by. Format 3.2 came with Lean 4.38. *)
let edition version =
  match List.map int_of_string_opt (String.split_on_char '.' version) with
  | Some 3 :: Some minor :: _ -> if minor >= 2 then Edition.Lean_4_38 else Lean_4_37
  | _ -> raise (Unsupported ("unsupported format " ^ version))

(* Two lowercase hexadecimal digits for each byte. *)
let bytes_of_hex s =
  let digit i = match s.[i] with
    | '0'..'9' as c -> Char.code c - 48
    | 'a'..'f' as c -> Char.code c - 87
    | _ -> fail "invalid byte array literal" in
  if String.length s land 1 <> 0 then fail "invalid byte array literal";
  String.init (String.length s / 2) (fun i -> Char.chr (16 * digit (2*i) + digit (2*i+1)))

let hex_of_bytes s =
  String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) (List.of_seq (String.to_seq s)))

(* Decode and validate in file order. The target chooses how to
   represent expression links and whether to retain binder metadata.
   [iter] delivers the records numbered by line; [names], [levels] and
   [exprs] may replace the tables, for a reader that keeps them itself. *)
let[@inline always] decode ?names ?levels ?exprs ~iter ~layout ~make ~abstraction ~declare () =
  let table given layout label = match given with
    | Some table -> table
    | None -> Export_ids.create layout label in
  let names = table names Values "name" and levels = table levels Values "level"
  and exprs = table exprs layout "expression" in
  let name x = names.find (int x) and level x = levels.find (int x)
  and expr x = exprs.find (int x) in
  names.add 0 ""; levels.add 0 Level.Zero;
  let decls = ref [] and rules = ref Edition.Lean_4_37 in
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
      (* Name.anonymous is a name like any other, but the names that are
         made from a type's, as its recursor's, are not spelled from it. *)
      (match kind with
       | Inductive _ | Constructor _ | Recursor _ when name = "" ->
           fail "an inductive type, constructor or recursor without a name"
       | _ -> ());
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
        in names.add (number x "in") (if pre = "" then part else pre ^ "." ^ part)
    | ["il"] ->
        let l = match k,v with
          | "succ",_ -> Level.Succ (level v)
          | "param",_ -> Param (name v)
          | "max",`List [u;w] -> Max (level u,level w)
          | "imax",`List [u;w] -> Imax (level u,level w)
          | _ -> fail "invalid level %s" k
        in levels.add (number x "il") l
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
            | "byteArrayVal" when !rules = Lean_4_38 -> Bytes (bytes_of_hex (string v))
            | "const" -> Const (n "name",list level (get v "us"))
            | "app" -> App (e "fn",e "arg")
            | "letE" ->
                ignore (n "name");
                let ty = e "type" and b = e "body" in
                Let (ty,e "value",b,bool (get v "nondep"))
            | "proj" -> Proj (n "typeName",number v "idx",e "struct")
            | _ -> fail "unknown expression %s" k)
        in
        exprs.add (number x "ie") term
    | [] ->
        (match k with
         | "meta" when line = 1 ->
             rules := edition (string (get (get v "format") "version"))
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
             let features d = match !rules with
               | Lean_4_37 -> Edition.Reflexive (bool (get d "isReflexive"))
               | Lean_4_38 ->
                   let flag key = bool (get d key) in
                   Declared { impredicative = flag "isImpredicative"; k = flag "isK";
                              projections = flag "hasProjections"; eta = flag "hasEta";
                              large_elim = flag "hasLargeElim" } in
             each "types" (fun d -> add d (Inductive {
               params = number d "numParams"; indices = number d "numIndices";
               all = family d; nested = number d "numNested"; features = features d;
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
  iter (fun line r ->
    at line (fun () -> match r with
      | Record.Json x -> consume line x
      | Invalid s -> fail "%s" s
      | Binder {id; kind; name; ty; body} ->
          ignore (names.find name);
          let ty = exprs.find ty and body = exprs.find body in
          exprs.add id (abstraction kind ty body)
      | Application (id,fn,arg) -> exprs.add id (make (App (exprs.find fn,exprs.find arg)))
      (* As consume does for the same records read as JSON. *)
      | Name_string {id; prefix; part} ->
          let pre = names.find prefix and part = Env.name_part part in
          names.add id (if pre = "" then part else pre ^ "." ^ part)
      | Name_number {id; prefix; index} ->
          let pre = names.find prefix and part = string_of_int index in
          names.add id (if pre = "" then part else pre ^ "." ^ part)
      | Constant {id; name; levels = us} ->
          let name = names.find name in
          exprs.add id (make (Const (name,List.map levels.find us)))));
  if !decls = [] then fail "no declarations";
  !rules,List.rev !decls

let load ~jobs fill =
  let a = arena ~shared:true in
  let hidden = Ids.create 128 in
  let binders t = (Env.calling hidden t).kinds in
  let abstraction kind ty body =
    match kind with
    | Record.Lambda -> make a (Lam (ty,body))
    | Forall info ->
        let term = make a (Pi (ty,body)) in
        Env.remember_pi hidden term info ty body;
        term
  in
  let declare ~name ~params ~line ty kind =
    { (Env.signature ~name ~params ~line ty) with kind; binders=binders ty;
      domains=(Env.calling hidden ty).arguments; body_binders=Env.body_binders binders kind } in
  let edition,ds = decode ~iter:(Record_stream.iter ~jobs fill) ~layout:Values ~make:(make a) ~abstraction ~declare () in
  Env.of_list ~edition ~last_id:a.next ds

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
