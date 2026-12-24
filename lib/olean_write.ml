(* Assemble Lean 4.37 modules from the checked local declarations.
   No names, terms or registrations inherited from imports are copied. *)
open Env
open Compact_write
open Olean_encode

type unit_ = {
  src : Project.source;
  decls : decl iarray;
  runtime : (decl * Olean_decode.safety) Names.t;
  structures : (string * string list * bool * int) list;
  instances : (int * decl) list;
  simp_rules : (string * simp_kind) list;
  inlining : (string * inline_attr) list;
  noncomputable : string list;
  auxiliary : string list;
  sparse : string list;
  confusion : (string * No_confusion.info) list;
  abbrevs : string list;
  match_patterns : string list;
  protected : string list;
  aliases : (string * string) list;
}

let capture ?(public=false) ~(env:Env.t) ~aliases src cmds added =
  let runtime = ref Names.empty and arena = lazy (Term.arena ~shared:false) in
  let sparse = ref [] and protected = ref [] and confusion = ref [] in
  let simp_rules = ref [] and match_patterns = ref [] in
  let inlining = ref [] and abbrevs = ref [] in
  let noncomputable = ref [] and auxiliary = ref [] in
  let decls = Dynarray.create () and structures = ref [] and instances = ref [] in
  let add_runtime safety d =
    if Names.mem d.name env.names || Names.mem d.name !runtime then
      fail "duplicate declaration %s" d.name;
    runtime := Names.add d.name (d,safety) !runtime;
    Dynarray.add_last decls d in
  Array.iteri (fun i (ds,_,visible) ->
    let cmd : Parser.command = Iarray.get cmds i in
    if not public || cmd.scope.public then begin
      let ds = if public then visible else ds in
      if cmd.inductives<>[] then begin
        let attrs = No_confusion.attributes ds in
        auxiliary := attrs.auxiliary @ !auxiliary;
        sparse := attrs.sparse @ !sparse;
        confusion := attrs.confusion @ !confusion;
        protected := attrs.protected @ !protected;
        abbrevs := attrs.reducible @ !abbrevs;
        inlining := List.map (fun s -> s,MacroInline) attrs.inline @ !inlining
      end;
      List.iter (fun (t:Parser.inductive) ->
        protected := (t.type_name ^ ".recOn") :: !protected;
        List.iter (fun suffix ->
          let s = t.type_name ^ suffix in
          if List.exists (fun d -> d.name=s) ds then auxiliary := s :: !auxiliary)
          [".casesOn";".recOn"]) cmd.inductives;
      Option.iter (fun priority ->
        let d,kind = Simp_index.source env ~theorem:(cmd.kind="theorem") priority cmd.name ds in
        simp_rules := (d.name,kind)::!simp_rules) cmd.simp_attr;
      Option.iter (fun k -> inlining := (cmd.name,k)::!inlining) cmd.inline_attr;
      if cmd.match_pattern then match_patterns := cmd.name :: !match_patterns;
      if cmd.protected_ then protected := cmd.name :: !protected;
      if cmd.abbrev then abbrevs := cmd.name :: !abbrevs;
      if cmd.noncomputable then noncomputable := cmd.name :: !noncomputable;
      List.iter (Dynarray.add_last decls) ds;
      if cmd.inductives<>[] then
        Ctor_runtime.iter arena ds (fun impl ->
          add_runtime Olean_decode.Unsafe impl;
          protected := impl.name :: !protected;
          inlining := (impl.name,AlwaysInline) :: !inlining);
      if cmd.kind="def" then List.iter (fun d ->
        if d.name=cmd.name ^ "._sunfold" then begin
          let partial = Structural_helpers.runtime (Lazy.force arena) cmd.name d in
          add_runtime (if partial.kind=Axiom then Olean_decode.Unsafe else Partial) partial
        end) ds;
      if cmd.inductives<>[] then
        Option.iter (fun d -> instances := (Parser.default_priority,d) :: !instances) (Constructor_helpers.instance cmd.name ds);
      match cmd.kind with
      | "structure" | "class" ->
          let k = List.hd cmd.inductives in
          structures := (cmd.name,k.projections,cmd.kind="class",k.arity)::!structures
      | kind when Parser.instance_command kind ->
          instances := (cmd.instance_priority,List.find (fun d -> d.name=cmd.name) ds)::!instances
      | _ -> ()
    end) added;
  {src;runtime= !runtime;aliases;match_patterns= !match_patterns;sparse= !sparse;confusion= !confusion;protected= !protected;simp_rules=List.rev !simp_rules;abbrevs= !abbrevs;inlining= !inlining;auxiliary= !auxiliary;noncomputable= !noncomputable;decls=Iarray.init (Dynarray.length decls) (Dynarray.get decls);
   structures=List.rev !structures;instances=List.rev !instances}

let safety m d =
  match Names.find_opt d.name m.runtime with
  | None -> Olean_decode.Safe
  | Some (_,safety) -> safety

(* Lean binary-searches several extension arrays by Name.quickLt. *)
let entries ~declarations ~ir ~program e m =
  let h = e.heap in
  let obj = ctor h and arr = array h and n = name e in
  let empty = arr [] in
  let sorted fields =
    List.sort (fun (a,_) (b,_) -> Lean_hash.quick_compare a b) fields |> List.map snd in
  let projections = ref [] and classes = ref [] in
  let structures = List.map (fun (s,fields,cls,params) ->
    if cls then begin
      let out,levels = Class_info.outputs (Names.find s declarations) in
      classes := obj 0 [n s;arr (List.map box out);arr (List.map box levels)] :: !classes
    end;
    let infos = List.mapi (fun i field ->
      let proj = s ^ "." ^ field in
      let data = obj 0 [n (s ^ ".mk");box params;box i] ~extra:(flags [Bool.to_int cls]) in
      projections := (proj,obj 0 [n proj;data]) :: !projections;
      field,obj 0 [n field;n proj;1L;1L] ~extra:"\000") fields in
    s,obj 0 [n s;arr (List.map n fields);arr (sorted infos);empty]) m.structures in
  (* Keep the same discrimination path in memory and in both module
     parts. Lean rechecks the complete pattern after retrieval. *)
  let discr_key = function
    | Star -> box 0 | Other -> box 1 | Arrow -> box 5
    | LitNat z -> obj 2 [obj 0 [nat h z]]
    | LitStr s -> obj 2 [obj 1 [Compact_write.string h s]]
    | FVarKey (id,a) -> obj 3 [n id;box a]
    | ConstKey (id,a) -> obj 4 [n id;box a]
    | ProjKey (id,i,a) -> obj 6 [n id;box i;box a] in
  let instance (priority,(d:decl)) =
    let rec result ty = match ty.Term.node with Pi (_,b) -> result b | _ -> ty in
    let head,args = Term.spine (result d.ty) in
    let cls = match head.node with
      | Const (s,_) -> s | _ -> fail "unsupported instance result %s" d.name in
    (* Index rigid type heads so a new instance can override a matching
       imported one. Variables and reducible arguments stay wildcards. *)
    let rec key arg =
      let head,args = Term.spine arg in
      match head.node with
      | Const (s,_) when (match Names.find_opt s declarations with
          | Some {kind=Inductive _;_} -> true | _ -> false) ->
          ConstKey (s,List.length args) :: List.concat_map key args
      | _ -> [Star] in
    let keys = match cls,args with
      | "DecidableEq",[ty] ->
          (* Lean indexes the fully applied class after reducing this
             abbreviation and introducing the two equality operands. *)
          ConstKey ("Decidable",1) :: ConstKey ("Eq",3) :: key ty @ [Star;Star]
      | _ -> ConstKey (cls,List.length args) :: List.concat_map key args in
    let path = arr (List.map discr_key keys) in
    let order = List.map box d.synth_order in
    let us = List.map (fun p -> Level.Param p) d.params in
    let term = Term.make (Term.arena ~shared:false) (Const (d.name,us)) in
    let value = fst (expr (create h) term) in
    let data = obj 0 [path;value;box priority;obj 1 [n d.name];arr order] ~extra:"\000" in
    (d.name,Array.of_list keys,path,data) in
  let simp (id,kind) = match kind with
    | SimpUnfold -> `Unfold (obj 1 [n id])
    | SimpTheorem k ->
        let path = arr (List.map discr_key k.keys) in
        let term = Term.make (Term.arena ~shared:false) (Const (id,[])) in
        let proof = fst (expr (create h) term) in
        let b = Bool.to_int in
        let origin = obj 0 [n k.origin] ~extra:(flags [b k.post;b k.inv]) in
        let data = obj 0 [path;empty;proof;box k.priority;origin]
          ~extra:(flags [b k.post;b k.perm;0;0]) in
        `Theorem ((k.origin,k.post,k.inv),origin,(id,Array.of_list k.keys,path,data)) in
  let simp_entry = function `Unfold e -> e | `Theorem (_,_,(_,_,_,data)) -> obj 0 [data] in
  (* Lean 4.37 imports global instances and simp lemmas only through the
     summaries a module stores beside them (Discr_summary). A module owns
     the entries about constants it declares. *)
  let declared = Hashtbl.create 64 in
  Iarray.iter (fun (d:decl) -> Hashtbl.replace declared d.name ()) m.decls;
  let owns s = Hashtbl.mem declared s in
  let roots entries =
    Discr_summary.encode ~ctor:obj ~array:arr ~key:discr_key ~box
      ~path:(fun (_,_,path,_) -> path) ~value:(fun (_,_,_,data) -> data)
      (Discr_summary.module_roots ~same:(fun (a,_,_,_) (b,_,_,_) -> a = b)
         (List.map (fun ((_,keys,_,_) as e) -> keys,e) entries)) in
  let instances = List.map instance m.instances in
  let instance_summary = if instances = [] then [] else
    let owned,foreign = List.partition (fun (s,_,_,_) -> owns s) instances in
    let owned = Discr_summary.sort_owned ~lt:Discr_summary.name_lt
      (List.map (fun ((s,_,_,_) as e) -> s,e) owned) in
    let pair es = obj 0 [arr (List.map (fun (s,_) -> n s) es);
                         arr (List.map (fun (_,(_,_,_,data)) -> data) es)] in
    [obj 0 [roots instances;pair owned;pair (List.map (fun ((s,_,_,_) as e) -> s,e) foreign)]] in
  let simps = List.map simp m.simp_rules in
  let simp_summary = if simps = [] then [] else
    let theorems = List.filter_map (function `Theorem t -> Some t | `Unfold _ -> None) simps in
    let rest = List.filter_map (function `Unfold e -> Some e | `Theorem _ -> None) simps in
    let side side = List.filter_map (fun ((_,post,_),_,e) ->
      if post = side then Some e else None) theorems in
    (* Origin.quickLt, for the decl origins written here. *)
    let origin_lt (a,ai) (b,bi) = Discr_summary.name_lt a b || (a = b && not ai && bi) in
    let owned,foreign = List.partition (fun ((s,_,_),_,_) -> owns s) theorems in
    let owned = Discr_summary.sort_owned ~lt:(fun (a,_) (b,_) -> origin_lt a b)
      (List.map (fun ((s,_,inv),origin,_) -> ((s,inv),origin),()) owned) in
    let backward = List.filter_map (fun ((s,_,inv),_,_) ->
      if inv then Some (n s) else None) theorems in
    [obj 0 [roots (side false);roots (side true);
            arr (List.map (fun ((_,origin),()) -> origin) owned);
            arr (List.map (fun (_,origin,_) -> origin) foreign);
            arr backward;arr rest]] in
  let spaces = Hashtbl.create 16 in
  let rec add s = match String.rindex_opt s '.' with
    | None -> ()
    | Some i ->
        let p = String.sub s 0 i in
        if not (Hashtbl.mem spaces p) then (Hashtbl.add spaces p (); add p) in
  Iarray.iter (fun d -> add d.name) m.decls;
  List.iter (fun (id,_) -> add id) m.aliases;
  let namespaces = List.of_seq (Hashtbl.to_seq_keys spaces) |> List.sort Lean_hash.quick_compare in
  let families = Iarray.fold_left (fun acc d ->
    match Names.find_opt d.name program.Lean_ir.records with
    | Some family -> (d.name,family)::acc | None -> acc) [] m.decls in
  let original,axioms = if not m.src.modular then [],[] else
    (* Unsafe implementations may call runtime primitives that have no
       entry in the proof environment and no logical axiom summary. *)
    let logical d = safety m d <> Olean_decode.Unsafe in
    let ax = Axioms.collect ~logical declarations m.decls in
    Iarray.fold_left (fun (ks,axs) d ->
      if not (logical d) then ks,axs else
      let id = n d.name in
      let k = match d.kind,(Names.find d.name declarations).kind with
        | Axiom,Definition _ -> Some 0
        | Axiom,Theorem _ -> Some 1
        | Axiom,Opaque _ -> Some 3
        | _ -> None in
      let ks = match k with None -> ks | Some tag -> (d.name,obj 0 [id;box tag])::ks in
      ks,(d.name,obj 0 [id;arr (List.map n (ax d.name))])::axs) ([],[]) m.decls in
  (* Signatures without generated code must not reach Lean's boxing
     pass. A downstream definition may still depend on them in proofs. *)
  let unavailable = if not m.src.modular then m.noncomputable else
    Iarray.fold_left (fun acc d ->
      match (Names.find d.name declarations).kind with
      | Definition _ | Opaque _ when not (Names.mem d.name program.functions) -> d.name::acc
      | _ -> acc) [] m.decls in
  let entries = Lean_ir_encode.layouts e families @ [
    "Lean.Meta.simpExtension",List.map (fun e -> obj 0 [simp_entry e]) simps;
    "Lean.Meta.simpExtension.moduleSummary",simp_summary;
    "Lean.matchPatternAttr",List.map n (List.sort Lean_hash.quick_compare m.match_patterns);
    "Lean.protectedExt",List.map n (List.sort Lean_hash.quick_compare m.protected);
    "Lean.aliasExtension",List.map (fun (id,target) -> obj 0 [n id;n target]) m.aliases;
    "Lean.Compiler.inlineAttrs",sorted (List.map (fun (s,k) ->
      s,obj 0 [n s;box (inline_code k)]) m.inlining);
    "Lean.noncomputableExt",List.map n (List.sort Lean_hash.quick_compare unavailable);
    "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",sorted original;
    "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",sorted axioms;
    "Lean.noConfusionExt",sorted (List.map (fun (s,info) ->
      let value = match info with
        | No_confusion.Regular (arity,lhs,rhs) -> obj 0 [box arity;box lhs;box rhs]
        | Per_ctor (arity,fields) -> obj 1 [box arity;box fields] in
      s,obj 0 [n s;value]) m.confusion);
    "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",List.map n (List.sort Lean_hash.quick_compare m.sparse);
    "Lean.Elab.Term.elabAsElim",List.map n (List.sort Lean_hash.quick_compare m.sparse);
    "Lean.auxRecExt",List.map n (List.sort Lean_hash.quick_compare m.auxiliary);
    "reducibilityCore",sorted (List.map (fun s -> s,obj 0 [n s;box 0]) (m.abbrevs @ m.auxiliary));
    "Lean.IR.declMapExt",List.map (fun (_,_,d,_) -> d) ir;
    "Lean.Compiler.LCNF.impureSigExt",List.map (fun (_,_,_,s) -> s) ir;
    "_private.Lean.Namespace.0.Lean.namespacesExt",List.map n namespaces;
    "_private.Lean.Structure.0.Lean.structureExt",sorted structures;
    "Lean.projectionFnInfoExt",sorted !projections;
    "Lean.classExtension",List.rev !classes;
    "Lean.Meta.instanceExtension",List.map (fun (_,_,_,data) -> obj 0 [data]) instances;
    "Lean.Meta.instanceExtension.moduleSummary",instance_summary
  ] in
  arr (List.filter_map (function _,[] -> None | s,items -> Some (obj 0 [n s;arr items])) entries)

let grain = 32
type chunk = { segment : segment; constants : (int64 * int64) iarray;
               ir : (string * int64 * int64 * int64) list }
let encode (program:Lean_ir.program) m start =
  let ir = ref [] in
  let h = Compact_write.create () in
  let e = create h in
  let constants = Iarray.init (min grain (Iarray.length m.decls - start)) (fun i ->
    let d = Iarray.get m.decls (start+i) in
    Option.iter (List.iter (fun fn -> ir := Lean_ir_encode.encode e fn :: !ir))
      (Names.find_opt d.name program.functions);
    declaration ~safety:(safety m d) e d) in
  {segment=finish h;constants;ir= !ir}

let write_file ~declarations ~program ~base ~public path m pieces =
  let ir = ref [] in
  let pos = ref (Compact_write.origin base) and ns = ref [] and cs = ref [] in
  List.iter (fun chunk ->
    let start = !pos in
    Iarray.iter (fun (n,c) ->
      ns := Int64.add start n :: !ns;
      cs := Int64.add start c :: !cs) chunk.constants;
    let ptr = Int64.add start in
    List.iter (fun (s,id,d,sig_) -> ir := (s,ptr id,ptr d,ptr sig_) :: !ir) chunk.ir;
    pos := Int64.add start (word (Bytes.length chunk.segment.bytes))) pieces;
  let h = Compact_write.create ~origin:!pos () in
  let e = create h in
  let imports = List.map (fun (i:Module_header.import) ->
    ctor h 0 [name e i.id] ~extra:(Module_header.flags i)) m.src.header in
  let ir = List.sort (fun (a,_,_,_) (b,_,_,_) -> Lean_hash.quick_compare a b) !ir in
  let extras = List.filter_map (fun (s,id,_,_) ->
    if Names.mem s program.Lean_ir.functions then None else Some (s,id)) ir in
  let constants = List.rev !cs in
  let names = Iarray.to_list (Iarray.map (fun (d:Env.decl) -> d.name) m.decls) in
  if List.length names <> List.length constants then fail "constant names out of step";
  let fields = [array h imports;array h (List.rev !ns);array h constants;
                array h (List.map snd extras);entries ~declarations ~ir ~program e m;
                Const_trie.encode e (List.combine names constants);
                Const_trie.encode e (List.map (fun (s,_) -> s,1L) extras)] in
  let extra = if m.src.modular then "\001" else "\000" in
  let root = ctor h 0 fields ~extra in
  let next = Out_channel.with_open_bin path (fun oc ->
    Compact_write.output oc ~base ~root ~stop:(position h) (fun () ->
      List.iter (fun c -> output_bytes oc c.segment.bytes) pieces;
      Buffer.output_buffer oc h.data)) in
  if not public then next else begin
    (* There are no source-position extensions yet. The server view
       references the exported arrays in the preceding region. *)
    let server = Compact_write.create ~origin:(Compact_write.origin next) () in
    let root = ctor server 0 fields ~extra in
    Out_channel.with_open_bin (path ^ ".server") (fun oc ->
      Compact_write.output oc ~base:next ~root ~stop:(position server) (fun () ->
        Buffer.output_buffer oc server.data))
  end

(* Lean.Environment.mkIRData. The separate IR part supplies executable
   code for meta imports, including calls to private helpers. The first
   file is the empty signature placeholder produced before leanir runs. *)
let write_ir ~program path m =
  let stem = Filename.chop_suffix path ".olean" in
  let base = Lean_hash.base (m.src.module_name ^ ".ir") in
  let emit base path modular build =
    let h = Compact_write.create ~origin:(Compact_write.origin base) () in
    let e = create h in
    let arr = array h and obj = ctor h and n = name e in
    let imports = if modular then List.map (fun (i:Module_header.import) ->
      obj 0 [n i.id] ~extra:(Module_header.flags i)) m.src.header else [] in
    let fns = build e in
    let empty = arr [] in
    let entries = if fns=[] then empty else
      arr [obj 0 [n "Lean.IR.declMapExt";arr (List.map (fun (_,_,d,_) -> d) fns)]] in
    let root = obj 0 [arr imports;empty;empty;arr (List.map (fun (_,id,_,_) -> id) fns);entries;
                      Const_trie.encode e [];
                      Const_trie.encode e (List.map (fun (s,_,_,_) -> s,1L) fns)]
      ~extra:(if modular then "\001" else "\000") in
    Out_channel.with_open_bin path (fun oc ->
      Compact_write.output oc ~base ~root ~stop:(position h) (fun () ->
        Buffer.output_buffer oc h.data)) in
  let base = emit base (stem ^ ".ir.sig") false (fun _ -> []) in
  ignore (emit base (stem ^ ".ir") true (fun e ->
    let fns = Iarray.fold_left (fun acc d ->
      match Names.find_opt d.name program.Lean_ir.functions with
      | None -> acc
      | Some fs -> List.rev_append fs acc) [] m.decls in
    List.sort (fun (a:Lean_ir.fn) (b:Lean_ir.fn) -> Lean_hash.quick_compare a.id b.id) fns
    |> List.map (Lean_ir_encode.encode e)))

(* Read back from disk with a fresh decoder before publishing. Ignore
   source positions, which are not part of a ConstantInfo. *)
let verify ~program ~declarations path m (src:Olean_decode.source) =
  if src.header <> m.src.header || src.modular <> m.src.modular || Iarray.length src.constants <> Iarray.length m.decls then
    fail "module header mismatch in %s" path;
  let expected_ir = Iarray.fold_left (fun entries d ->
    match Names.find_opt d.name program.Lean_ir.functions with
    | None -> entries
    | Some fs -> List.fold_left (fun es (f:Lean_ir.fn) -> (f.id,(f.arity,[]))::es) entries fs)
    [] m.decls in
  if List.sort compare expected_ir <> List.sort compare (Lean_abi.read src) then
    fail "module IR signature mismatch in %s" path;
  let open Olean_extensions in
  let fields = List.concat_map (fun (name,fields,cls,_) ->
    Structure (name,{fields;parents=[]}) :: (if cls then
      let out,levels = Class_info.outputs (Names.find name declarations) in
      [Class (name,out,levels)] else [])) m.structures in
  let attrs = List.map (fun (n,k) -> Inlining (n,k)) m.inlining in
  let simp = List.map (fun (n,k) -> Simp (n,k)) m.simp_rules in
  let names = List.map (fun id -> MatchPattern id) m.match_patterns @
    List.map (fun id -> Protected id) m.protected @
    List.map (fun (id,target) -> Alias (id,target)) m.aliases in
  let expected = names @ simp @ attrs @ fields @ List.map (fun (p,d) -> Instance (d.name,p,d.synth_order)) m.instances in
  if List.sort compare expected <> List.sort compare (read src) then
    fail "module registration mismatch in %s" path;
  src

(* The image is immutable. Each decoder needs its own name cache too. *)
let verify_chunk (src:Olean_decode.source) m start =
  let names = {src.names with table=Term.Ids.create 128} in
  let src = {src with names} in
  let decoder = Olean_decode.create src 0 1 in
  for i = start to min (Iarray.length src.constants) (start+grain) - 1 do
    let key,ptr,_ = Iarray.get src.constants i in
    let expected = Iarray.get m.decls i in
    let h = Olean_decode.header src ptr in
    let d = (Olean_decode.constant decoder key h).decl in
    if h.safety <> safety m expected || d.name <> expected.name ||
       d.params <> expected.params || d.binders <> expected.binders || d.labels <> expected.labels ||
       not (Term.same d.ty expected.ty && same_kind d.kind expected.kind) then
      fail "module declaration mismatch in %s for %s" src.path expected.name
  done

(* All ready files share the same domain budget. Fixed chunk boundaries
   and a prefix sum make object addresses independent of worker order. *)
let write ~jobs ~fuel ~(env:Env.t) ~abi ~roots ~interfaces units paths =
  let declarations = env.names in
  let types = Iarray.fold_left (fun types m ->
      Iarray.fold_left (fun acc d -> match d.kind with
        | Inductive _ -> Names.add d.name () acc | _ -> acc) types m.decls) Names.empty units in
  let program = if roots=[] then
    (* Downstream Lean may compile code that constructs a local type
       even when no executable functions were requested here. *)
    {Lean_ir.empty with records=Lean_layout.collect ~jobs env types}
  else
    let locals = Iarray.fold_left (fun locals m ->
      Iarray.fold_left (fun acc d -> match d.kind with
        | Definition _ | Opaque _ when not (Names.mem d.name m.runtime) -> Names.add d.name (List.mem d.name m.noncomputable) acc
        | _ -> acc) locals m.decls) Names.empty units in
    let candidates = Names.fold (fun name _ acc -> Names.add name () acc) env.records types in
    let records = Lean_layout.collect ~jobs env candidates in
    Lean_ir.compile ~jobs ~fuel ~abi env ~locals ~types ~records roots in
  (* Runtime code is absent from the logical environment. Include
     it only for extension metadata computed from the serialized image. *)
  let declarations = Iarray.fold_left (fun acc m ->
    Names.fold (fun id (d,_) -> Names.add id d) m.runtime acc) declarations units in
  (* Schedule both sets of declaration chunks together. The smaller
     public headers determine the aligned bases of the private parts. *)
  let files = Dynarray.create () in
  Iarray.iteri (fun i -> function
    | None -> ()
    | Some m -> Dynarray.add_last files (i,true,m)) interfaces;
  let count = Dynarray.length files in
  Iarray.iteri (fun i m -> Dynarray.add_last files (i,false,m)) units;
  let files = Iarray.init (Dynarray.length files) (Dynarray.get files) in
  let sizes = Iarray.map (fun (_,_,m) -> (Iarray.length m.decls+grain-1)/grain) files in
  let tasks = Dynarray.create () in
  let first = Iarray.mapi (fun i count ->
    let offset = Dynarray.length tasks in
    for j=0 to count-1 do Dynarray.add_last tasks (i,j*grain) done;
    offset) sizes in
  let tasks = Iarray.init (Dynarray.length tasks) (Dynarray.get tasks) in
  let chunks = Parallel.init ~jobs ~grain:1 (Iarray.length tasks) (fun slot ->
    let i,start = Iarray.get tasks slot in
    let _,_,m = Iarray.get files i in encode program m start) in
  let bases = Array.init (Iarray.length units) (fun i ->
    Lean_hash.base (Iarray.get units i).src.module_name) in
  let emit offset len =
    let position = ref 0L in
    let begin_ = Iarray.get first offset in
    let end_ = if offset+len=Iarray.length files then Iarray.length tasks
               else Iarray.get first (offset+len) in
    let origins = Iarray.init (end_-begin_) (fun k ->
      let slot = begin_+k in
      let i,start = Iarray.get tasks slot in
      let index,_,_ = Iarray.get files i in
      if start=0 then position := Compact_write.origin bases.(index);
      let addr = !position in
      position := Int64.add addr (word (Bytes.length (Iarray.get chunks slot).segment.bytes));
      addr) in
    ignore (Parallel.init ~jobs ~grain:1 (Iarray.length origins) (fun k ->
      relocate (Iarray.get chunks (begin_+k)).segment (Iarray.get origins k)));
    ignore (Parallel.init ~jobs ~grain:1 len (fun k ->
      let i = offset+k in
      let index,public,m = Iarray.get files i in
      let pieces = List.init (Iarray.get sizes i) (fun j -> Iarray.get chunks (Iarray.get first i+j)) in
      let path = Iarray.get paths index in
      let target = if public || not m.src.modular then path else path ^ ".private" in
      if not public && m.src.modular then write_ir ~program path m;
      bases.(index) <- write_file ~declarations ~program
        ~base:bases.(index) ~public target m pieces)) in
  if count>0 then emit 0 count;
  emit count (Iarray.length units);
  let images = Parallel.init ~jobs ~grain:1 (Iarray.length files) (fun i ->
    let index,public,m = Iarray.get files i in
    let path = Iarray.get paths index in
    let src = if not public then Olean_decode.read path else
      let main = Compact.target_part path and server = Compact.target_part (path ^ ".server") in
      let image = [server;main] in
      let a = Compact.module_root [main] main and b = Compact.module_root image server in
      if not (Compact.bool b 0) then fail "invalid server header";
      for j=0 to 4 do
        if Compact.field a j <> Compact.field b j then fail "inconsistent server interface"
      done;
      Olean_decode.read_root path [main] a in
    if m.src.modular && not public then begin
      let stem = Filename.chop_suffix path ".olean" in
      let image,root = Compact.open_ir (stem ^ ".ir") in
      let ir = Olean_decode.read_root path image root in
      if ir.header<>src.header || not ir.modular || Iarray.length ir.constants<>0 ||
         List.sort compare (Lean_abi.read ir) <> List.sort compare (Lean_abi.read src)
      then fail "IR companion mismatch for %s" path
    end;
    verify ~program ~declarations path m src) in
  ignore (Parallel.init ~jobs ~grain:1 (Iarray.length tasks) (fun slot ->
    let i,start = Iarray.get tasks slot in
    let _,_,m = Iarray.get files i in
    verify_chunk (Iarray.get images i) m start))
