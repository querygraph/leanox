type 'a reduction_rule = { ctor : string; fields : int; rhs : 'a }
type 'a declaration_kind =
  | Axiom | Definition of int * 'a | Theorem of 'a | Opaque of 'a
  | Inductive of { params : int; indices : int; ctors : string list; recursive : bool;
                    all : string list; nested : int; features : Edition.features }
  | Constructor of { parent : string; index : int; params : int; fields : int }
  | Recursor of { params : int; indices : int; prefix : int; k : bool; rules : 'a reduction_rule list;
                   all : string list; motives : int; minors : int }
  | Quotient
type rule = Term.t reduction_rule
type kind = Term.t declaration_kind

(* Binder information belongs to the elaborator. Trailing explicit
   binders are omitted. The kernel ignores this metadata. *)
type binder = Explicit | Implicit | Strict | Instance
let cons kind rest = match kind,rest with Explicit,[] -> [] | _ -> kind::rest
let hidden n = List.init n (fun _ -> Implicit)
let next_binder = function [] -> Explicit,[] | k::ks -> k,ks

(* Parameters inferred from a constructor, major premise or receiver
   remain instance arguments when declared with square brackets. *)
let rec inferred_parameters n ks =
  if n=0 then [] else
  let k,rest = next_binder ks in
  (if k=Instance then Instance else Implicit) :: inferred_parameters (n-1) rest

(* The Pi prefix after a definition's lambdas determines the calling
   convention of a local whose type unfolds to that definition. *)
let body_binders binders = function
  | Definition (_,body) ->
      let rec peel t = match t.Term.node with
        | Term.Lam (_,b) -> peel b
        | _ -> binders t in
      peel body
  | _ -> []

(* Nested binder kinds on function arguments. Omit the all-explicit
   suffix, as for the declaration's own binder list. *)
type calling = { kinds : binder list; arguments : calling list }
let explicit = {kinds=[];arguments=[]}
let domain_cons arg rest = if arg=explicit && rest=[] then [] else arg::rest
let next_domain = function [] -> explicit,[] | arg::rest -> arg,rest

(* Both readers visit a Pi's children first. Share their metadata
   instead of walking the same nested callback type at every use. *)
let calling table t =
  Option.value ~default:explicit (Term.Ids.find_opt table t.Term.id)

let remember_pi table term kind dom body =
  let result = calling table body in
  let kinds = cons kind result.kinds in
  let arg = match dom.Term.node with Term.Pi _ -> calling table dom | _ -> explicit in
  let arguments = domain_cons arg result.arguments in
  if kinds<>[] || arguments<>[] then Term.Ids.add table term.Term.id {kinds;arguments}

type 'a declaration = {
  name : string; params : string list; binders : binder list; labels : string list;
  domains : calling list; body_binders : binder list; synth_order : int list; ty : 'a; kind : 'a declaration_kind; line : int;
}
type decl = Term.t declaration
(* A checker can start from the signature alone. No body is visible. *)
let signature ~name ~line ~params ty =
  {name;line;params;ty;kind=Axiom;binders=[];labels=[];domains=[];body_binders=[];synth_order=[]}

module Names = Map.Make(String)
(* Only worker-local snapshots in the incremental builder record reads.
   Record keys (including misses), then sample the external environment
   before the command's own transient inductive bindings were installed. *)
type reads = {
  constants_read : (string,unit) Hashtbl.t;
  simp_read : (string,unit) Hashtbl.t;
  instances_read : (string,unit) Hashtbl.t;
  classes_read : (string,unit) Hashtbl.t;
  protected_read : (string,unit) Hashtbl.t;
  match_patterns_read : (string,unit) Hashtbl.t;
  aliases_read : (string,unit) Hashtbl.t;
  records_read : (string,unit) Hashtbl.t;
}

(* A registration id breaks priority ties across the two candidate lists.
   The complete list remains the witness used by the incremental engine. *)
type ranked = int * string * int * decl
type dispatch = { next : int; general : ranked list; by_head : ranked list Names.t }

(* Lean.Compiler.InlineAttributeKind. This is compilation metadata,
   independent of kernel reducibility and declaration hints. *)
type inline_attr = Inline | NoInline | MacroInline | InlineIfReduce | AlwaysInline
let inline_code = function
  | Inline -> 0 | NoInline -> 1 | MacroInline -> 2 | InlineIfReduce -> 3 | AlwaysInline -> 4
let inline_attr = function
  | 0 -> Inline | 1 -> NoInline | 2 -> MacroInline | 3 -> InlineIfReduce | 4 -> AlwaysInline
  | _ -> failwith "invalid Lean.Compiler.InlineAttributeKind"

(* Lean.Meta.DiscrTree.Key in prefix order. A star covers one entire
   argument, regardless of the size of its application spine. *)
type discr_key =
  | Star | Other | Arrow | LitNat of Z.t | LitStr of string
  | FVarKey of string * int | ConstKey of string * int
  | ProjKey of string * int * int

type simp_kind =
  | SimpUnfold
  | SimpTheorem of {origin:string;priority:int;post:bool;perm:bool;inv:bool;keys:discr_key list}

module Discr = Map.Make(struct type t = discr_key let compare = Stdlib.compare end)
type simp_rule = int * string * simp_kind
type simp_trie = { rules : simp_rule list; star : simp_trie option; children : simp_trie Discr.t }
type simp_bucket = { serial : int; tree : simp_trie }

type parent = { structure_name : string; projection : string; subobject : bool }
type record_info = { fields : string list; parents : parent list }

type t = {
  edition : Edition.t;
  simp : simp_bucket Names.t;
  inline_attrs : inline_attr Names.t;
  dispatch : dispatch Names.t;
  reads : reads option;
  names : decl Names.t;
  (* Unchecked imported constants may be named, never used as terms. *)
  quote_only : unit Names.t;
  instances : ranked list Names.t;
  classes : unit Names.t;
  protected : unit Names.t;
  match_patterns : unit Names.t;
  aliases : string list Names.t;
  records : record_info Names.t;
  decls : decl iarray;
  last_id : int;
  (* Declarations that are produced on demand, for an environment that
     is not held as terms. Consulted for names absent from [names]. *)
  fallback : (string -> decl option) option;
}
let of_list ?(edition=Edition.Lean_4_37) ~last_id ds =
  let names = List.fold_left (fun m d ->
    if Names.mem d.name m then failwith ("duplicate declaration " ^ d.name);
    Names.add d.name d m) Names.empty ds
  in { edition; reads=None; quote_only=Names.empty; simp=Names.empty; inline_attrs=Names.empty; dispatch=Names.empty; names; protected=Names.empty; match_patterns=Names.empty; aliases=Names.empty; instances=Names.empty; classes=Names.empty; records=Names.empty; last_id; decls = Iarray.of_list ds; fallback = None }

let find env name =
  (match env.reads with None -> () | Some r -> Hashtbl.replace r.constants_read name ());
  match Names.find_opt name env.names with
  | Some _ as found -> found
  | None -> (match env.fallback with None -> None | Some produce -> produce name)

let simp_rules env head =
  (match env.reads with None -> () | Some r -> Hashtbl.replace r.simp_read head ());
  Names.find_opt head env.simp

let is_match_pattern env name =
  (match env.reads with None -> () | Some r -> Hashtbl.replace r.match_patterns_read name ());
  Names.mem name env.match_patterns

let is_protected env name =
  (match env.reads with None -> () | Some r -> Hashtbl.replace r.protected_read name ());
  Names.mem name env.protected

let aliases env name =
  (match env.reads with None -> () | Some r -> Hashtbl.replace r.aliases_read name ());
  Option.value ~default:[] (Names.find_opt name env.aliases)

let is_class env name =
  (match env.reads with None -> () | Some r -> Hashtbl.replace r.classes_read name ());
  Names.mem name env.classes

let record_info env name =
  (match env.reads with None -> () | Some r -> Hashtbl.replace r.records_read name ());
  Names.find_opt name env.records

let fields env name = Option.map (fun r -> r.fields) (record_info env name)

let record_instances env name =
  match env.reads with None -> () | Some r -> Hashtbl.replace r.instances_read name ()

let candidates env name =
  record_instances env name;
  Names.find_opt name env.instances |> Option.map (List.map (fun (p,_,_,d) -> p,d))

let name_part s =
  if s = "" || String.contains s '.' || String.starts_with ~prefix:"«" s
     || (s.[0] >= '0' && s.[0] <= '9')
  then "«" ^ String.escaped s ^ "»" else s

(* Include dependencies introduced by elaboration, even when the source
   contains no identifier for them. The exporter additionally includes
   helpers for expanding strings that a literal alone does not reference. *)
let dependencies ?(expand_strings=false) d =
  let open Term in
  let visited = Ids.create 32 and seen = Hashtbl.create 8 and deps = ref [] in
  let add n = if not (Hashtbl.mem seen n) then begin
    Hashtbl.add seen n (); deps := n::!deps
  end in
  let rec visit x =
    if not (Ids.mem visited x.id) then begin
      Ids.add visited x.id ();
      match x.node with
      | Const (s,_) -> add s
      | App (a,b) | Pi (a,b) | Lam (a,b) -> visit a; visit b
      | Let (t,a,b,_) -> visit t; visit a; visit b
      | Proj (s,_,a) -> add s; visit a
      | Nat _ -> add "Nat"
      | Str _ ->
          add "String";
          if expand_strings then (add "Char.ofNat"; add "String.ofList")
      | Bytes _ -> add "ByteArray"
      | Bound _ | Sort _ -> ()
      | Local _ -> failwith ("open term in " ^ d.name)
    end in
  visit d.ty;
  (match d.kind with
   | Definition (_,v) | Theorem v | Opaque v -> visit v
   | Recursor r -> List.iter (fun (rule:rule) -> visit rule.rhs) r.rules
   | _ -> ());
  List.rev !deps

(* Compare closed declarations across independently allocated term DAGs. *)
let same_rule (a:rule) (b:rule) =
  a.ctor = b.ctor && a.fields = b.fields && Term.same a.rhs b.rhs

let same_kind a b = match a,b with
  | Definition (i,x),Definition (j,y) -> i=j && Term.same x y
  | Theorem x,Theorem y | Opaque x,Opaque y -> Term.same x y
  | Recursor x,Recursor y ->
      x.params=y.params && x.indices=y.indices && x.prefix=y.prefix &&
      x.motives=y.motives && x.minors=y.minors && x.k=y.k && x.all=y.all &&
      List.equal same_rule x.rules y.rules
  | _ -> a=b

(* Change the representation of every expression link, leaving all
   names intact, including references to missing declarations. *)
let map_terms f d =
  let kind = match d.kind with
    | Definition (rank,e) -> Definition (rank,f e)
    | Theorem e -> Theorem (f e)
    | Opaque e -> Opaque (f e)
    | Recursor r ->
        let rules = List.map (fun x -> { x with rhs=f x.rhs }) r.rules in
        Recursor { r with rules }
    | Inductive k -> Inductive k
    | Constructor k -> Constructor k
    | Axiom -> Axiom
    | Quotient -> Quotient in
  { d with ty=f d.ty; kind }
