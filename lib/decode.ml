(* Lean 4.36 Name, Level, Expr and ConstantInfo as kernel declarations,
   over any view of Lean objects: compacted regions read by address
   (Olean_decode) or runtime values (Ir_kernel). One decoder, so the
   layout is written down once. Layout based on slean-olean/decode.rs. *)
open Env
open Term

module type OBJECTS = sig
  (* Where objects live, a reference to one, and an object read. *)
  type ctx
  type ptr
  type obj
  (* Identity for memo tables: equal keys, same object. *)
  val key : ptr -> int
  (* A boxed scalar: an anonymous name, an empty list, level zero. *)
  val is_scalar : ptr -> bool
  val small : ptr -> int
  val obj : ctx -> ptr -> obj
  val tag : obj -> int
  val fields : obj -> int
  val field : obj -> int -> ptr
  val byte : obj -> int -> int
  val u32 : obj -> int -> int
  val string : ctx -> ptr -> string
  val bytes : ctx -> ptr -> string
  (* What an InductiveVal says of its type, by the objects' Lean. *)
  val features : ctx -> obj -> Edition.features
  val array : ctx -> ptr -> ptr iarray
  (* A Nat field: boxed, or a big number. *)
  val nat : ctx -> obj -> int -> Z.t
  val describe : ptr -> string
end

module Make (O : OBJECTS) = struct
  let fail fmt = Compact.fail fmt

  let list ctx f p =
    let rec loop acc p =
      if O.is_scalar p then List.rev acc else
      let o = O.obj ctx p in
      if O.tag o <> 1 || O.fields o <> 2 then fail "invalid list at %s" (O.describe p);
      loop (f (O.field o 0) :: acc) (O.field o 1) in
    loop [] p

  let shape o tag n what p =
    if O.tag o <> tag || O.fields o <> n then fail "invalid %s at %s" what (O.describe p)

  let small_field o i =
    let p = O.field o i in
    if not (O.is_scalar p) then fail "expected a small number at %s" (O.describe p);
    O.small p

  let bool o off = match O.byte o off with
    | 0 -> false | 1 -> true | _ -> fail "invalid boolean"

  (* Names, cached by object. [on_name] sees each name decoded with its
     object, so a name can be looked up where it came from. *)
  type names = { ctx : O.ctx; table : string Ids.t; on_name : string -> O.ptr -> unit }

  let rec name s p =
    if O.is_scalar p then "" else
    let k = O.key p in
    match Ids.find_opt s.table k with
    | Some n -> n
    | None ->
        let o = O.obj s.ctx p in
        if O.fields o <> 2 || (O.tag o <> 1 && O.tag o <> 2) then
          fail "invalid Name at %s" (O.describe p);
        let prefix = name s (O.field o 0) in
        let part =
          if O.tag o = 1 then Env.name_part (O.string s.ctx (O.field o 1))
          else Z.to_string (O.nat s.ctx o 1) in
        let n = if prefix = "" then part else prefix ^ "." ^ part in
        Ids.add s.table k n;
        s.on_name n p;
        n

  (* Name.isInternal tests the original components. Quoted strings can
     themselves contain dots, including a dot followed by an underscore. *)
  let rec internal ctx p =
    not (O.is_scalar p) &&
    let o = O.obj ctx p in
    (O.tag o = 1 && String.starts_with ~prefix:"_" (O.string ctx (O.field o 1))) ||
    internal ctx (O.field o 0)

  type decoder = {
    (* Where the objects come from, for messages. *)
    label : string;
    names : names;
    arena : arena;
    levels : Level.t Ids.t;
    exprs : Term.t Ids.t;
    hidden : Env.calling Ids.t;
    (* Open expressions are legal only for a query with its own local
       context. Imported constants use a separate, closed decoder. *)
    local : (decoder -> O.ptr -> Term.t) option;
    on_binder : (Term.t -> O.ptr -> unit) option;
    on_metadata : (O.ptr -> Term.t -> Term.t) option;
  }

  let decoder ?local ?on_binder ?on_metadata ~label names arena =
    {label;names;arena;local;on_binder;on_metadata;
     levels=Ids.create 64;exprs=Ids.create 512;hidden=Ids.create 64}

  let rec level d p =
    if O.is_scalar p then Level.Zero else
    let k = O.key p in
    match Ids.find_opt d.levels k with
    | Some l -> l
    | None ->
        let o = O.obj d.names.ctx p in
        let child i = level d (O.field o i) in
        let l = match O.tag o,O.fields o with
          | 0,0 -> Level.Zero
          | 1,1 -> Succ (child 0)
          | 2,2 -> Max (child 0,child 1)
          | 3,2 -> Imax (child 0,child 1)
          | 4,1 -> Param (name d.names (O.field o 0))
          | _ -> fail "invalid level at %s" (O.describe p) in
        Ids.add d.levels k l; l

  let binders d t = (Env.calling d.hidden t).kinds

  let binder_kind o = match O.byte o 8 with
    | 0 -> Explicit | 1 -> Implicit | 2 -> Strict | 3 -> Instance
    | _ -> fail "invalid binder info"

  let rec expr d p =
    let k = O.key p in
    match Ids.find_opt d.exprs k with
    | Some e -> e
    | None ->
        let s = d.names in
        let o = O.obj s.ctx p in
        let child i = expr d (O.field o i) in
        let mk = make d.arena in
        let binder node =
          let t = mk node in
          (match d.on_binder with None -> () | Some remember -> remember t p);
          t in
        let e = match O.tag o,O.fields o with
          | 0,1 -> mk (Bound (small_field o 0))
          | 1,1 ->
              (match d.local with
               | Some lookup -> lookup d (O.field o 0)
               | None -> fail "free variable in closed Expr at %s" (O.describe p))
          | 3,1 -> mk (Sort (level d (O.field o 0)))
          | 4,2 -> mk (Const (name s (O.field o 0),list s.ctx (level d) (O.field o 1)))
          | 5,2 -> mk (App (child 0,child 1))
          | (6|7),3 ->
              let kind = binder_kind o in
              let dom = child 1 and body = child 2 in
              if O.tag o = 6 then binder (Lam (dom,body)) else
              let t = binder (Pi (dom,body)) in
              Env.remember_pi d.hidden t kind dom body;
              t
          | 8,4 -> binder (Let (child 1,child 2,child 3,bool o 8))
          | 9,1 ->
              let lp = O.field o 0 in
              let lit = O.obj s.ctx lp in
              (match O.tag lit,O.fields lit with
               | 0,1 -> mk (Nat (O.nat s.ctx lit 0))
               | 1,1 -> mk (Str (O.string s.ctx (O.field lit 0)))
               | 2,1 -> mk (Bytes (O.bytes s.ctx (O.field lit 0)))
               | _ -> fail "invalid literal at %s" (O.describe p))
          | 10,2 ->
              let t = child 1 in
              (match d.on_metadata with
               | None -> t
               | Some annotate -> annotate (O.field o 0) t)
          | 11,3 -> mk (Proj (name s (O.field o 0),small_field o 1,child 2))
          | t,n -> fail "invalid or open Expr %d/%d at %s" t n (O.describe p) in
        Ids.add d.exprs k e; e

  let hints ctx p =
    if O.is_scalar p then (match O.small p with 0 -> 0 | 1 -> max_int | _ -> fail "invalid hints")
    else
      let o = O.obj ctx p in
      shape o 2 0 "reducibility hints" p;
      O.u32 o 0

  type safety = Safe | Unsafe | Partial
  type header = { tag : int; value : O.obj; safety : safety }

  (* A ConstantInfo: its kind and its value structure. *)
  let header ctx p =
    let ci = O.obj ctx p in
    let tag = O.tag ci in
    if tag > 7 || O.fields ci <> 1 then fail "invalid ConstantInfo at %s" (O.describe p);
    let count = match tag with
      | 0 | 4 -> 1 | 1 -> 4 | 2 | 3 -> 3 | 5 -> 6 | 6 -> 5 | _ -> 7 in
    let vp = O.field ci 0 in
    let value = O.obj ctx vp in
    shape value 0 count "constant value" vp;
    let safety = match tag with
      | 1 -> (match O.byte value 0 with
          | 0 -> Unsafe | 1 -> Safe | 2 -> Partial | _ -> fail "invalid definition safety")
      | 0 | 3 | 6 -> if bool value 0 then Unsafe else Safe
      | 5 | 7 -> if bool value 1 then Unsafe else Safe
      | _ -> Safe in
    {tag;value;safety}

  type constant = { decl : decl; all : string list }

  (* Expose the original Name and Expr for kernel exceptions. The
     bridge checks signatures before it may even inspect a body. *)
  let constant_val ctx h =
    let p = O.field h.value 0 in
    let cv = O.obj ctx p in
    shape cv 0 3 "constant header" p;
    cv

  let ident cv = O.field cv 0
  let type_expr cv = O.field cv 2
  let value_expr h = O.field h.value 1

  let identity ?key d cv =
    let s = d.names in
    let id = name s (ident cv) in
    (* Runtime declarations can have Name.anonymous. File entries
       still require a nonempty key matching the declaration. *)
    (match key with
     | Some key when id <> key || id = "" -> fail "invalid constant key %s for %s" key id
     | _ -> ());
    #(id,list s.ctx (name s) (O.field cv 1))

  (* Report the first parameter that occurs again, in source order. *)
  let check_params params =
    let rec check seen duplicate = function
      | [] ->
          (match duplicate with
           | None -> ()
           | Some p -> fail "failed to add declaration to environment, duplicate universe level parameter: '%s'" p)
      | p::ps ->
          if Names.mem p seen then check seen (Some p) ps
          else check (Names.add p () seen) duplicate ps in
    match params with [] | [_] -> () | _ -> check Names.empty None (List.rev params)

  let kind d h id =
    let s = d.names and v = h.value in
    let ctx = s.ctx in
    let names p = list ctx (name s) p in
    let nat = small_field v and ns i = names (O.field v i) in
    match h.tag with
      | 0 -> Axiom
      | 1 -> Definition (hints ctx (O.field v 2),expr d (value_expr h))
      | 2 -> Theorem (expr d (value_expr h))
      | 3 -> Opaque (expr d (value_expr h))
      | 4 ->
          let expected = match O.byte v 0 with
            | 0 -> "Quot" | 1 -> "Quot.mk" | 2 -> "Quot.lift" | 3 -> "Quot.ind"
            | _ -> fail "invalid quotient kind" in
          if id <> expected then fail "incorrect name for %s" expected;
          Quotient
      | 5 -> Inductive {params=nat 1;indices=nat 2;all=ns 3;ctors=ns 4;nested=nat 5;
                        recursive=bool v 0;features=O.features ctx v}
      | 6 -> Constructor {parent=name s (O.field v 1);index=nat 2;params=nat 3;fields=nat 4}
      | 7 ->
          let rule p =
            let o = O.obj ctx p in
            shape o 0 3 "recursor rule" p;
            {ctor=name s (O.field o 0);fields=small_field o 1;rhs=expr d (O.field o 2)} in
          let params = nat 2 and motives = nat 4 and minors = nat 5 in
          Recursor {params;indices=nat 3;motives;minors;prefix=params+motives+minors;
                    k=bool v 0;rules=list ctx rule (O.field v 6);all=ns 1}
      | _ -> fail "invalid constant kind"

  let kernel_fields ?key d h =
    let cv = constant_val d.names.ctx h in
    let #(id,params) = identity ?key d cv in
    check_params params;
    let source = type_expr cv in
    let ty = expr d source in
    #(id,params,ty,kind d h id,source)

  (* Kernel lookups need the type and body. Keep the outer binders for
     recursor generation. Only the elaborator uses the names of arguments,
     nested binder kinds and the source declaration's list of members. *)
  let kernel_decl ~line d h =
    let #(name,params,ty,kind,_) = kernel_fields d h in
    {(Env.signature ~name ~line ~params ty) with kind; binders=binders d ty}

  let constant ?key d h =
    let s = d.names and v = h.value in
    let ctx = s.ctx in
    let #(id,params,ty,kind,source) = kernel_fields ?key d h in
    let all = match h.tag with
      | 1 -> list ctx (name s) (O.field v 3)
      | 2 | 3 -> list ctx (name s) (O.field v 2)
      | _ -> [] in
    (* Keep names on the declaration, outside kernel equality. For field
       defaults only the helper's lambda prefix consists of dependencies. *)
    let rec labels tag p =
      if O.is_scalar p then [] else
      let o = O.obj ctx p in
      if O.tag o = tag && O.fields o = 3 then name s (O.field o 0) :: labels tag (O.field o 2)
      else if O.tag o = 10 && O.fields o = 2 then labels tag (O.field o 1)
      else [] in
    let labels = if h.tag = 1 && String.ends_with ~suffix:"._default" id
      then labels 6 (value_expr h) else labels 7 source in
    {decl={name=id;params;binders=binders d ty;labels;domains=(Env.calling d.hidden ty).arguments;
           body_binders=Env.body_binders (binders d) kind;synth_order=[];ty;kind;line=0};all}
end
