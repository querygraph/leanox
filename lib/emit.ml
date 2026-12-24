(* Lean src/LeanExport/Basic.lean and slean-ndjson. Batches never split
   a mutual declaration. Each gets disjoint name, level and term ids.
   Chunk order and ids depend on the input and never on the worker count. *)
open Term
open Env

let obj fields : Yojson.Basic.t = `Assoc fields
let num i : Yojson.Basic.t = `Int i
let str s : Yojson.Basic.t = `String s
let bool b : Yojson.Basic.t = `Bool b
let array f xs = `List (List.map f xs)

(* Export.load quotes string components that would collide with name
   separators or numeric components. Only actual numeric components use num. *)
let components s =
  let len = String.length s in
  let rec go i =
    if i >= len then [] else
    let quoted = i+1 < len && s.[i] = '\194' && s.[i+1] = '\171' in
    if quoted then begin
      let rec ending j =
        if j+1 >= len then failwith ("unterminated quoted name: " ^ s);
        if s.[j] = '\194' && s.[j+1] = '\187' then j else ending (j+1)
      in
      let j = ending (i+2) in
      if j+2 < len && s.[j+2] <> '.' then failwith ("invalid quoted name: " ^ s);
      `Str (Scanf.unescaped (String.sub s (i+2) (j-i-2))) :: go (j+3)
    end else
      let j = Option.value ~default:len (String.index_from_opt s i '.') in
      let part = String.sub s i (j-i) in
      let component = if part <> "" && String.for_all (function '0'..'9' -> true | _ -> false) part
        then `Num (int_of_string part) else `Str part in
      component :: go (j+1)
  in go 0

let batch ~stride ~slot groups =
  let out = Buffer.create 4096 in
  let emit fields =
    Yojson.Basic.to_buffer out (obj fields);
    Buffer.add_char out '\n'
  in
  let intern tag =
    let tbl = Hashtbl.create 128 in
    fun key build ->
      match Hashtbl.find_opt tbl key with
      | Some i -> i
      | None ->
          let value = build () in
          let i = num (1 + slot + stride * Hashtbl.length tbl) in
          Hashtbl.add tbl key i;
          emit [tag,i;value];
          i
  in
  let names = intern "in" and levels = intern "il" and terms = intern "ie" in
  let by_name = Hashtbl.create 128 in
  let name s = match Hashtbl.find_opt by_name s with
    | Some i -> i
    | None ->
        let id = List.fold_left (fun pre key ->
          names (pre,key) (fun () -> match key with
            | `Str s -> "str",obj ["pre",pre;"str",str s]
            | `Num i -> "num",obj ["pre",pre;"i",num i])) (num 0) (components s) in
        Hashtbl.add by_name s id; id
  in
  let rec level = function
    | Level.Zero -> num 0
    | u -> levels u (fun () -> match u with
        | Level.Zero -> assert false
        | Param s -> "param",name s
        | Succ u -> "succ",level u
        | Max (u,v) -> "max",array level [u;v]
        | Imax (u,v) -> "imax",array level [u;v])
  in
  let rec expr ?(binders=[]) ?(domains=[]) t = terms (t.id,binders,domains) (fun () ->
    let binder ty body extras = obj (["name",num 0;"type",expr ty;"body",expr body] @ extras) in
    match t.node with
    | Bound i -> "bvar",num i
    | Local _ -> failwith "unclosed local in export"
    | Sort u -> "sort",level u
    | Const (s,us) -> "const",obj ["name",name s;"us",array level us]
    | Nat n -> "natVal",str (Z.to_string n)
    | Str s -> "strVal",str s
    | Bytes s -> "byteArrayVal",str (Reader.hex_of_bytes s)
    | App (f,x) -> "app",obj ["arg",expr x;"fn",expr f]
    | Pi (d,b) ->
        let info,rest = next_binder binders in
        let arg,domains = next_domain domains in
        let tag = match info with
          | Explicit -> "default" | Implicit -> "implicit"
          | Strict -> "strictImplicit" | Instance -> "instImplicit" in
        "forallE",obj ["name",num 0;"type",expr ~binders:arg.kinds ~domains:arg.arguments d;
                       "body",expr ~domains ~binders:rest b;
                       "binderInfo",str tag]
    | Lam (d,b) -> "lam",binder d b ["binderInfo",str "default"]
    | Let (d,v,b,nondep) -> "letE",binder d b ["value",expr v;"nondep",bool nondep]
    | Proj (s,i,x) -> "proj",obj ["typeName",name s;"idx",num i;"struct",expr x])
  in
  let safe = "isUnsafe",bool false in
  let rule (r:rule) = obj ["ctor",name r.ctor;"nfields",num r.fields;"rhs",expr r.rhs] in
  let declaration d =
    let common = ["name",name d.name;"levelParams",array name d.params;"type",expr ~binders:d.binders ~domains:d.domains d.ty] in
    let info tag fields = tag,obj (common @ fields) in
    let body v = ["all",array name [d.name];"value",expr v] in
    match d.kind with
    | Axiom -> info "axiom" [safe]
    | Definition (rank,v) ->
        let hint = if rank = max_int then str "abbrev" else if rank = 0 then str "opaque"
          else obj ["regular",num rank] in
        info "def" (("hints",hint)::("safety",str "safe")::body v)
    | Theorem v -> info "thm" (body v)
    | Opaque v -> info "opaque" (safe::body v)
    | Quotient ->
        let kind = match d.name with
          | "Quot" -> "type" | "Quot.mk" -> "ctor" | "Quot.lift" -> "lift"
          | "Quot.ind" -> "ind" | _ -> failwith "unknown quotient" in
        info "quot" ["kind",str kind]
    | Inductive k -> info "types" ([safe;"all",array name k.all;"ctors",array name k.ctors;
        "numParams",num k.params;"numIndices",num k.indices;"numNested",num k.nested;
        "isRec",bool k.recursive] @ (match k.features with
          | Reflexive r -> ["isReflexive",bool r]
          | Declared d ->
              ["isImpredicative",bool d.impredicative;"isK",bool d.k;"hasProjections",bool d.projections;
               "hasEta",bool d.eta;"hasLargeElim",bool d.large_elim]))
    | Constructor k -> info "ctors" [safe;"induct",name k.parent;"cidx",num k.index;
        "numParams",num k.params;"numFields",num k.fields]
    | Recursor k -> info "recs" [safe;"all",array name k.all;"numParams",num k.params;
        "numIndices",num k.indices;"numMotives",num k.motives;"numMinors",num k.minors;
        "k",bool k.k;"rules",array rule k.rules]
  in
  List.iter (fun ds -> match List.map declaration ds with
    | ["types",_] -> failwith "incomplete inductive block"
    | [single] -> emit [single]
    | members ->
        let section tag = tag,`List (List.filter_map (fun (t,v) ->
          if t = tag then Some v else None) members) in
        emit ["inductive",obj (List.map section ["types";"ctors";"recs"])]) groups;
  Buffer.contents out

let write ~jobs oc env =
  let release = List.find (fun (r : Compact.release) -> r.edition = env.edition) Compact.releases in
  let format = match env.edition with Lean_4_37 -> "3.1.0" | Lean_4_38 -> "3.2.0" in
  Printf.fprintf oc {|{"meta":{"exporter":{"name":"leanox","version":"0.1"},"format":{"version":"%s"},"lean":{"version":"%s"}}}
|} format release.version;
  let groups = ref [] in
  Iarray.iter (fun d -> match !groups with
    | (prev::_ as ds)::rest when prev.line = d.line -> groups := (d::ds)::rest
    | _ -> groups := [d]::!groups) env.decls;
  let groups = Iarray.of_list (List.rev_map List.rev !groups) in
  let count = Iarray.length groups and size = 64 in
  let stride = (count+size-1)/size in
  let rec flush pool i =
    if i < stride then begin
      let n = min (stride-i) (2*jobs) in
      let output = Parallel.init ~pool ~jobs ~grain:1 n (fun j ->
        let slot = i+j in
        let base = slot*size in
        batch ~stride ~slot (List.init (min size (count-base)) (fun k -> Iarray.get groups (base+k))))
      in
      Iarray.iter (output_string oc) output;
      flush pool (i+n)
    end
  in Parallel.with_pool (fun pool -> flush pool 0)
