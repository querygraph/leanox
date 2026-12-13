(* Data-only subset of Lean's persistent extensions. Layouts follow
   Lean/{Class,Structure,Meta/Instances}.lean and slean-olean/src/ext.rs.
   No extension initializers, user callbacks or executable closures run. *)
open Compact
open Olean_decode

type entry =
  | Simp of string * Env.simp_kind
  | Inlining of string * Env.inline_attr
  | MatchPattern of string
  | Protected of string
  | Alias of string * string
  | Class of string * int list * int list
  | Structure of string * Env.record_info
  | Instance of string * int * int list

let key = function
  | Simp (n,_) | Inlining (n,_) | MatchPattern n | Protected n | Alias (_,n) | Class (n,_,_) | Structure (n,_) | Instance (n,_,_) -> n

let read (src:source) = at src.path (fun () ->
  let img = src.names.image in
  let name = name src.names in
  let result = ref [] in
  let add x = result := x :: !result in
  let positions ptr =
    Iarray.to_list (array img ptr) |> List.map (fun p ->
      if p land 1=0 || p lsr 1>0xffffffff then fail "invalid parameter position";
      p lsr 1) in
  let instance p =
    let wrapper = locate img p in
    match wrapper.tag with
    | 1 -> check wrapper 1 2 (* scoped, requires an open namespace *)
    | 0 ->
        check wrapper 0 1;
        let data = ctor img (field wrapper 0) 5 in
        let attr = byte data 0 in
        if attr > 2 then fail "invalid instance attribute";
        let global = field data 3 in
        if attr = 0 && global <> 1 then begin
          let some = locate img global in
          check some 1 1;
          let n = name (field some 0) in
          let value = locate img (field data 1) in
          check value 4 2;
          if name (field value 0) <> n then fail "instance name mismatch for %s" n;
          add (Instance (n,small data 2,positions (field data 4)))
        end
    | _ -> fail "invalid scoped entry" in
  (* slean-olean/src/ext.rs, discr_key. Preserve the entire prefix
     path, including stars for instance dictionaries and proofs. *)
  let discr_key = function
    | 1 -> Env.Star | 3 -> Other | 11 -> Arrow
    | p ->
        let k = locate img p in
        match k.tag,k.fields with
        | 2,1 ->
            let l = locate img (field k 0) in
            (match l.tag,l.fields with
             | 0,1 -> LitNat (literal_nat img l)
             | 1,1 -> LitStr (string img (field l 0))
             | _ -> fail "invalid discrimination literal")
        | 3,2 -> FVarKey (name (field k 0),small k 1)
        | 4,2 -> ConstKey (name (field k 0),small k 1)
        | 6,3 -> ProjKey (name (field k 0),small k 1,small k 2)
        | _ -> fail "invalid discrimination key at 0x%x" p in
  (* slean-olean/src/ext.rs, ScopedEnvExtension.Entry SimpEntry.
     Only global constant proofs are usable without running callbacks.
     Recompute the local index from their actual telescope. *)
  let simp p =
    let wrapper = locate img p in
    match wrapper.tag with
    | 1 -> check wrapper 1 2
    | 0 ->
        check wrapper 0 1;
        let e = locate img (field wrapper 0) in
        (match e.tag with
         | 0 ->
             check e 0 1;
             let t = ctor img (field e 0) 5 in
             let proof = locate img (field t 2) and origin = locate img (field t 4) in
             if proof.tag=4 && origin.tag=0 then begin
               check proof 4 2; check origin 0 1;
               let post = bool t 0 in
               if post<>bool origin 0 then fail "simp phase mismatch";
               let kind = Env.SimpTheorem {origin=name (field origin 0);inv=bool origin 1;
                 priority=small t 3;post;perm=bool t 1;
                 keys=Iarray.to_list (Iarray.map discr_key (array img (field t 0)))} in
               add (Simp (name (field proof 0),kind))
             end
         | 1 -> check e 1 1; add (Simp (name (field e 0),Env.SimpUnfold))
         | 2 -> check e 2 2 (* equation names, registered individually above *)
         | _ -> fail "invalid simp entry")
    | _ -> fail "invalid scoped simp entry" in
  Iarray.iter (fun p ->
    let pair = ctor img p 2 in
    let each f = Iarray.iter f (array img (field pair 1)) in
    match name (field pair 0) with
    | "Lean.Meta.simpExtension" -> each simp
    | "Lean.Compiler.inlineAttrs" ->
        each (fun p ->
          let e = ctor img p 2 in
          add (Inlining (name (field e 0),Env.inline_attr (small e 1))))
    | "Lean.matchPatternAttr" -> each (fun p -> add (MatchPattern (name p)))
    | "Lean.protectedExt" -> each (fun p -> add (Protected (name p)))
    | "Lean.aliasExtension" ->
        each (fun p ->
          let e = ctor img p 2 in
          add (Alias (name (field e 0),name (field e 1))))
    | "Lean.classExtension" ->
        each (fun p ->
          let o = ctor img p 3 in
          add (Class (name (field o 0),positions (field o 1),positions (field o 2))))
    | "_private.Lean.Structure.0.Lean.structureExt" ->
        each (fun p ->
          let info = ctor img p 4 in
          let fields = Iarray.map name (array img (field info 1)) in
          let parents = Iarray.map (fun p ->
            let v = ctor img p 2 in
            Env.{structure_name=name (field v 0);projection=name (field v 1);subobject=bool v 0})
            (array img (field info 3)) in
          add (Structure (name (field info 0),
            {fields=Iarray.to_list fields;parents=Iarray.to_list parents})))
    | "Lean.Meta.instanceExtension" -> each instance
    | _ -> ()) (array img src.entries);
  List.rev !result)

let collect ~jobs (graph:Olean.graph) =
  Parallel.init ~jobs ~grain:1 (Iarray.length graph.sources)
    (fun i -> read (Iarray.get graph.sources i))

(* Collect once for compilation, including private helpers referenced by
   public bodies. A kernel-only import need not read these extensions. *)
let add_attrs attrs entries =
  List.fold_left (fun attrs -> function
    | Inlining (n,k) -> Env.Names.add n k attrs
    | _ -> attrs) attrs entries

let for_compilation ~jobs graph (env:Env.t) =
  let inline_attrs = Iarray.fold_left add_attrs Env.Names.empty (collect ~jobs graph) in
  {env with inline_attrs}

let module_entries path =
  let src = Olean_decode.read path in
  src.header,read src,read (Olean_decode.public src)

let publish (env:Env.t) entry =
  match Env.Names.find_opt (key entry) env.names with
  | None -> env
  | Some d ->
      match entry with
      | Simp (_,kind) -> Simp_index.publish env d kind
      | Inlining _ -> env
      | MatchPattern n -> {env with match_patterns=Env.Names.add n () env.match_patterns}
      | Protected n -> {env with protected=Env.Names.add n () env.protected}
      | Alias (id,target) ->
          let old = Env.aliases env id in
          if List.mem target old then env else
          {env with aliases=Env.Names.add id (target::old) env.aliases}
      | Class (n,_,_) -> {env with classes=Env.Names.add n () env.classes}
      | Structure (n,fs) -> {env with records=Env.Names.add n fs env.records}
      | Instance (_,priority,synth_order) -> Application.register ~imported:true env priority {d with synth_order}
