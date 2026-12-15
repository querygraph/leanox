(* Evaluator for decoded Lean IR. A program is the immutable union of
   the modules' declarations. Any number of machines can run over one
   program on separate domains. Each machine owns its step budget and its
   cache of evaluated constants. *)
open Ir_value

type program = {
  (* Declarations by name, decoded once when first asked for. *)
  decls : (string,Ir.entry) Hashtbl.t;
  decoded : (string,Ir.decl) Hashtbl.t;
  decoded_lock : Mutex.t;
  (* C symbol to the Lean definition exported under it. *)
  exported : (string,string) Hashtbl.t;
  (* Modules by name, and the module of each declaration. *)
  modules : (string,Ir.t) Hashtbl.t;
  owner : (string,string) Hashtbl.t;
  (* Values that module initializers gave to declarations, and the
     modules initialized. Written only by [initialize], before the
     program runs on other domains. *)
  initialized : (string,value) Hashtbl.t;
  started : (string,unit) Hashtbl.t;
  (* A module can be initialized while the program runs, from any
     domain: init_lock serializes initializations, values_lock guards
     the table of values that machines read. *)
  init_lock : Mutex.t;
  values_lock : Mutex.t;
  (* Declarations compiled while the program runs (the front end's, for
     evalConst), added once and never replaced. *)
  defined : (string,Ir.decl) Hashtbl.t;
  defined_lock : Mutex.t;
}

(* Decode companions on separate domains, then index them once. The
   table is never written after this returns. *)
(* A module's name from its path under one of the search directories. *)
let module_name dirs path =
  let path = Filename.chop_suffix path ".ir" in
  match List.find_opt (fun d -> String.starts_with ~prefix:(Filename.concat d "") path) dirs with
  | Some d ->
      let rel = String.sub path (String.length d + 1) (String.length path - String.length d - 1) in
      String.concat "." (String.split_on_char '/' rel)
  | None -> path

let link ?(dirs=[]) ~jobs paths : program =
  let paths = Iarray.of_list paths in
  let modules = Parallel.init ~jobs ~grain:8 (Iarray.length paths) (fun i ->
    fst (Ir.load (Iarray.get paths i))) in
  let decls = Hashtbl.create (1 lsl 19) and exported = Hashtbl.create 256 in
  let by_name = Hashtbl.create 1024 and owner = Hashtbl.create (1 lsl 19) in
  Iarray.iter (fun (m:Ir.t) ->
    let name = module_name dirs m.path in
    Hashtbl.replace by_name name m;
    List.iter (fun (symbol,name) -> Hashtbl.replace exported symbol name) m.exports;
    Iarray.iter (fun (d:Ir.entry) ->
      (* Specializations can repeat across modules with identical bodies. *)
      if not (Hashtbl.mem decls d.id) then (Hashtbl.add decls d.id d; Hashtbl.add owner d.id name))
      m.decls) modules;
  {decls;decoded=Hashtbl.create 4096;decoded_lock=Mutex.create ();exported;modules=by_name;owner;initialized=Hashtbl.create 256;started=Hashtbl.create 256;
   init_lock=Mutex.create ();values_lock=Mutex.create ();
   defined=Hashtbl.create 64;defined_lock=Mutex.create ()}

let rec companions dir acc =
  Array.fold_left (fun acc entry ->
    let path = Filename.concat dir entry in
    if Sys.is_directory path then companions path acc
    else if Filename.check_suffix entry ".ir" then path::acc else acc)
    acc (Sys.readdir dir)

let link_dirs ~jobs dirs =
  link ~dirs ~jobs (List.sort compare (List.fold_left (fun acc d -> companions d acc) [] dirs))

(* A machine resolves each function once: names become direct references,
   reference counting disappears, each jump points at its join point's
   code and literals become values. Resolution is lazy and private to the machine,
   so the shared program stays immutable. *)
type fn = {
  name : string;
  mutable decl : Ir.decl option;
  mutable state : state;
}
and state =
  | Pending
  | Code of { frame : int; params : int array; code : code }
  | Constant of value
  | Extern of (value list -> value)
and code =
  | Let of int * expr * code
  | Jump of join * Ir.arg array
  | Set of int * int * Ir.arg * code
  | SetTag of int * int * code
  | SSet of int * int * Ir.ty * int * code
  | Case of int * int array * code array * code option
  | Ret of Ir.arg
  (* The variable is dead from here on: Lean's dec and del mark where a
     frame drops a reference. Clearing it lets the collector reclaim
     what Lean would free, which is how a dropped promise is noticed. *)
  | Clear of int * code
  (* A call whose result is returned at once runs in constant stack. *)
  | Tail of expr
  | Unreachable
(* A join point: its parameters and body, shared by the jumps to it. *)
and join = { params : int array; body : code }
and expr =
  | Value of value
  | Call of fn * Ir.arg array
  | Partial of fn * int * Ir.arg array
  | Apply of int * Ir.arg array
  | Make of Ir.ctor * Ir.arg array
  | Field of int * int
  | Scalar of int * Ir.ty * int
  | Copy of int

type machine = {
  program : program;
  fns : (string,fn) Hashtbl.t;
  mutable fuel : int;
}

let machine ~fuel program = {program;fns=Hashtbl.create 1024;fuel}

(* Functions compiled ahead of time (tools/ir_aot), by name, registered
   before any program runs. A machine runs one in place of interpreting
   its IR; a constant still comes from its initializer first. *)
let compiled : (string,machine -> value list -> value) Hashtbl.t = Hashtbl.create 1
let register name run = Hashtbl.replace compiled name run

(* Each domain runs a program's tasks in a machine of its own, with no
   step budget, so the shared program stays immutable. *)
let domain_machines : (program * machine) list ref Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> ref [])
let here program =
  let machines = (Domain.DLS.get [@alert "-unsafe_multidomain"]) domain_machines in
  match List.assq_opt program !machines with
  | Some m -> m
  | None -> let m = machine ~fuel:max_int program in machines := (program,m) :: !machines; m

let relevant (p:Ir.param) = match p.ty with Erased | Void -> false | _ -> true

let bytes_of (t:Ir.ty) = match t with
  | UInt8 -> 1 | UInt16 -> 2 | UInt32 | Float32 -> 4 | UInt64 | USize | Float -> 8
  | _ -> fail "unsupported scalar field type"

(* A scalar field at OFF of the LEN scalar bytes starting at START of B. *)
let read_scalar b start len off (t:Ir.ty) =
  if off < 0 || off + bytes_of t > len then fail "scalar field out of range";
  let off = start + off in
  match t with
  | UInt8 -> of_int (Bytes.get_uint8 b off)
  | UInt16 -> of_int (Bytes.get_uint16_le b off)
  | UInt32 -> Int (Z.of_int32_unsigned (Bytes.get_int32_le b off))
  | UInt64 | USize -> Int (Z.of_int64_unsigned (Bytes.get_int64_le b off))
  | Float -> Float (Int64.float_of_bits (Bytes.get_int64_le b off))
  | Float32 -> Float (Int32.float_of_bits (Bytes.get_int32_le b off))
  | _ -> fail "unsupported scalar field type"

let write_scalar o off (t:Ir.ty) v =
  if off < 0 || off + bytes_of t > Bytes.length o.scalars then fail "scalar field out of range";
  match t,v with
  | UInt8,Int n -> Bytes.set_uint8 o.scalars off (Z.to_int n)
  | UInt16,Int n -> Bytes.set_uint16_le o.scalars off (Z.to_int n)
  | UInt32,Int n -> Bytes.set_int32_le o.scalars off (Z.to_int32_unsigned n)
  | (UInt64|USize),Int n -> Bytes.set_int64_le o.scalars off (Z.to_int64_unsigned n)
  | Float,Float f -> Bytes.set_int64_le o.scalars off (Int64.bits_of_float f)
  | Float32,Float f -> Bytes.set_int32_le o.scalars off (Int32.bits_of_float f)
  | _ -> fail "unsupported scalar field write"

let construct (c:Ir.ctor) fields =
  if c.size = 0 && c.usize = 0 && c.ssize = 0 then of_int c.cidx
  else with_scalars c.cidx fields (Bytes.make (8*c.usize + c.ssize) '\000')

(* The operations on values that compiled code shares with [run]. *)
let the_obj where = function
  | Obj o -> o | v -> fail "%s: expected a constructor, found a %s" where (kind v)
let field i = function
  | Packed p -> Region.field p i
  | v -> (the_obj "proj" v).fields.(i)
(* The scalar at byte OFF of an object, counting its object fields. *)
let scalar off t = function
  | Packed p ->
      let n,_ = Region.shape p in
      let b,start,len = Region.scalars p in
      read_scalar b start len (off - 8*n) t
  | v ->
      let o = the_obj "sproj" v in
      read_scalar o.scalars 0 (Bytes.length o.scalars) (off - 8*Array.length o.fields) t
let set_scalar x off t v =
  let o = the_obj "sset" x in
  write_scalar o (off - 8*Array.length o.fields) t v
let tag where = function
  | Int n when Z.fits_int n -> Z.to_int n
  | Obj o -> o.tag
  | Packed p -> Region.tag p
  | v -> fail "%s: case on a %s" where (kind v)

let initialized_value p name =
  Mutex.protect p.values_lock (fun () -> Hashtbl.find_opt p.initialized name)

(* A compiled declaration, decoded once for every machine. *)
let compiled_decl p name =
  match Mutex.protect p.decoded_lock (fun () -> Hashtbl.find_opt p.decoded name) with
  | Some _ as d -> d
  | None ->
      match Hashtbl.find_opt p.decls name with
      | None -> None
      | Some e ->
          let d = e.decode () in
          Mutex.protect p.decoded_lock (fun () -> Hashtbl.replace p.decoded name d);
          Some d

let find_decl p name = match compiled_decl p name with
  | Some _ as d -> d
  | None -> Mutex.protect p.defined_lock (fun () -> Hashtbl.find_opt p.defined name)

let define p (d:Ir.decl) =
  if not (Hashtbl.mem p.decls d.id) then
    Mutex.protect p.defined_lock (fun () ->
      match Hashtbl.find_opt p.defined d.id with
      | None -> Hashtbl.add p.defined d.id d
      | Some old when old = d -> ()
      | Some _ -> fail "IR declaration %s compiled twice, differently" d.id)

let lookup m name = match Hashtbl.find_opt m.fns name with
  | Some f -> f
  | None ->
      let state = match initialized_value m.program name with
        | Some v -> Constant v | None -> Pending in
      let f = {name;decl=find_decl m.program name;state} in
      Hashtbl.add m.fns name f; f

(* A name looked up before the program defined it. *)
let decl_of m f = match f.decl with
  | Some d -> d
  | None -> match find_decl m.program f.name with
    | Some d -> f.decl <- Some d; d
    | None -> fail "unknown IR function %s" f.name

let arity m f = Iarray.length (decl_of m f).params

(* Variables live in frame slots by lexical depth: a variable bound at
   depth n takes slot n, the branches of a case reuse the same slots,
   and a join point's body starts after its parameters. Lean numbers
   variables across the whole declaration, so a frame sized by the
   numbers would be mostly empty. *)
module Slots = Map.Make (Int)
type scope = { slots : int Slots.t; depth : int; joins : (int * join) list }

let resolve m (d:Ir.decl) body =
  let top = ref 0 in
  let bind sc x =
    let slot = sc.depth in
    if slot + 1 > !top then top := slot + 1;
    slot,{sc with slots = Slots.add x slot sc.slots; depth = slot + 1} in
  let binds sc ps =
    let sc = ref sc in
    let slots = Array.map (fun (p:Ir.param) -> let slot,s = bind !sc p.x in sc := s; slot)
        (Iarray.to_array ps) in
    slots,!sc in
  let var sc x = match Slots.find_opt x sc.slots with
    | Some slot -> slot
    | None -> fail "%s: variable x_%d out of scope" d.id x in
  let args sc ys = Array.map (function
    | Ir.Var x -> Ir.Var (var sc x)
    | Irrelevant -> Irrelevant) (Iarray.to_array ys) in
  let expr sc (t:Ir.ty) = function
    | Ir.Num n -> Value (Int n)
    | Str s -> Value (Str s)
    | Fap (f,ys) -> Call (lookup m f,args sc ys)
    | Pap (f,ys) -> let f = lookup m f in Partial (f,arity m f,args sc ys)
    | Ap (x,ys) -> Apply (var sc x,args sc ys)
    | Ctor (c,ys) | Reuse (_,c,_,ys) -> Make (c,args sc ys)
    | Proj (i,x) -> Field (i,var sc x)
    | UProj (i,x) -> Scalar (8*i,USize,var sc x)
    | SProj (n,off,x) -> Scalar (8*n + off,t,var sc x)
    | Box (_,x) | Unbox x -> Copy (var sc x)
    (* Every value counts as shared, so a reset never yields a cell. *)
    | IsShared _ -> Value (of_bool true)
    | Reset _ -> Value unit in
  let rec code sc = function
    | Ir.Let (x,t,(Fap _ | Ap _ as e),Ret (Var y)) when x = y -> Tail (expr sc t e)
    | Ir.Let (x,t,e,k) ->
        let e = expr sc t e in
        let slot,sc = bind sc x in
        Let (slot,e,code sc k)
    | Join (j,ps,v,k) ->
        let params,inner = binds sc ps in
        let join = {params; body = code inner v} in
        (* The continuation's variables are dead once it jumps, and a
           jump reads its arguments before it sets the parameters. *)
        code {sc with joins = (j,join)::sc.joins} k
    | Jump (j,ys) ->
        (match List.assoc_opt j sc.joins with
         | Some join -> Jump (join,args sc ys)
         | None -> fail "%s: jump to join point %d out of scope" d.id j)
    | Set (x,i,y,k) -> Set (var sc x,i,(args sc [:y:]).(0),code sc k)
    | SetTag (x,c,k) -> SetTag (var sc x,c,code sc k)
    | USet (x,i,y,k) -> SSet (var sc x,8*i,USize,var sc y,code sc k)
    | SSet (x,n,off,y,t,k) -> SSet (var sc x,8*n + off,t,var sc y,code sc k)
    | Inc (_,_,k) -> code sc k
    | Dec (x,_,k) | Del (x,k) -> Clear (var sc x,code sc k)
    | Case (_,x,_,alts) ->
        let tags = ref [] and bodies = ref [] and default = ref None in
        Iarray.iter (function
          | Ir.Alt (c,k) -> tags := c.cidx :: !tags; bodies := code sc k :: !bodies
          | Default k -> default := Some (code sc k)) alts;
        Case (var sc x,Array.of_list (List.rev !tags),Array.of_list (List.rev !bodies),!default)
    | Ret x -> Ret (args sc [:x:]).(0)
    | Unreachable -> Unreachable in
  let params,sc = binds {slots = Slots.empty; depth = 0; joins = []} d.params in
  let code = code sc body in
  Code {frame = max 1 !top;params;code}

let rec invoke m f (args:value list) =
  match f.state with
  | Code c -> run m f c.frame c.params c.code args
  | Constant v -> v
  | Extern run -> run args
  | Pending ->
      let d = decl_of m f in
      (match d.code with
       | _ when Iarray.length d.params = 0 && initialized_value m.program f.name <> None ->
           let v = Option.get (initialized_value m.program f.name) in
           f.state <- Constant v; v
       | _ when Hashtbl.mem compiled f.name ->
           let run = Hashtbl.find compiled f.name in
           if Iarray.length d.params = 0 then begin
             let v = run m [] in f.state <- Constant v; v
           end else (f.state <- Extern (run m); run m args)
       | Some body when Iarray.length d.params = 0 ->
           (match resolve m d body with
            | Code c ->
                let v = run m f c.frame c.params c.code [] in
                f.state <- Constant v; v
            | _ -> assert false)
       | Some body -> f.state <- resolve m d body; invoke m f args
       | None ->
           let keep = Array.map relevant (Iarray.to_array d.params) in
           let rec strip i = function
             | [] -> if i = Array.length keep then [] else fail "IR arity mismatch for %s" f.name
             | v::rest ->
                 if i >= Array.length keep then fail "IR arity mismatch for %s" f.name
                 else if keep.(i) then view v :: strip (i+1) rest else strip (i+1) rest in
           let native = Ir_runtime.resolve f.name and context = context m in
           (* Lean implements some externs itself and exports them. *)
           let exported = match Option.bind d.symbol (Hashtbl.find_opt m.program.exported) with
             | Some target when target <> f.name -> Some (lookup m target)
             | _ -> None in
           f.state <- Extern (match native,exported with
             | Some run,_ -> (fun args ->
                 match run context (strip 0 args) with
                 | Some v -> v
                 | None -> fail "runtime function %s rejected its arguments" f.name)
             | None,Some target -> (fun args -> invoke m target args)
             | None,None -> (fun _ -> fail "missing runtime function %s" f.name));
           invoke m f args)

and context m = {
  apply = apply m;
  call = (fun name args -> invoke m (lookup m name) args);
  local = (fun () -> context (here m.program));
  initialize = (fun name ->
    Hashtbl.mem m.program.modules name && (initialize_module m ~startup:false name; true));
  decl = find_decl m.program;
  compiled_in = Hashtbl.find_opt m.program.owner;
  define = define m.program;
  set_initialized = (fun name v ->
    Mutex.protect m.program.values_lock (fun () -> Hashtbl.replace m.program.initialized name v);
    (lookup m name).state <- Constant v);
}

and apply m f args = match f,args with
  | _,[] -> f
  | Closure c,_ ->
      let all = c.args @ args in
      let n = List.length all in
      let enter args = match c.fn with
        | Named name -> invoke m (lookup m name) args
        | Host run -> run args in
      if n < c.arity then closure c.fn c.arity all
      else if n = c.arity then enter all
      else
        let now = List.filteri (fun i _ -> i < c.arity) all
        and later = List.filteri (fun i _ -> i >= c.arity) all in
        apply m (enter now) later
  | v,_ -> fail "applied a %s" (kind v)

and run m f frame params code args =
  let vars = Array.make frame unit in
  let rec bind i = function
    | [] -> if i <> Array.length params then fail "IR arity mismatch for %s" f.name
    | v::rest ->
        if i >= Array.length params then fail "IR arity mismatch for %s" f.name;
        vars.(params.(i)) <- v; bind (i+1) rest in
  bind 0 args;
  let arg = function Ir.Var x -> vars.(x) | Irrelevant -> unit in
  let values ys =
    let rec loop i acc = if i < 0 then acc else loop (i-1) (arg ys.(i) :: acc) in
    loop (Array.length ys - 1) [] in
  let the_obj x = the_obj f.name vars.(x) in
  let expr = function
    | Value v -> v
    | Call (g,ys) -> invoke m g (values ys)
    | Partial (g,arity,ys) -> closure (Named g.name) arity (values ys)
    | Apply (x,ys) -> apply m vars.(x) (values ys)
    | Make (c,ys) -> construct c (Array.map arg ys)
    | Field (i,x) -> field i vars.(x)
    | Scalar (off,t,x) -> scalar off t vars.(x)
    | Copy x -> vars.(x) in
  let rec body b = match b with
    (* Clearing a dead slot is not a step of the program. *)
    | Clear (x,k) -> vars.(x) <- unit; body k
    | _ ->
    if m.fuel <= 0 then fail "IR step budget exhausted";
    m.fuel <- m.fuel - 1;
    match b with
    | Let (x,e,k) -> vars.(x) <- expr e; body k
    | Jump (j,ys) ->
        (* Read every argument before assigning any parameter. *)
        let vs = Array.map arg ys in
        Array.iteri (fun i v -> vars.(j.params.(i)) <- v) vs;
        body j.body
    | Set (x,i,y,k) -> (the_obj x).fields.(i) <- arg y; body k
    | SetTag (x,c,k) -> (the_obj x).tag <- c; body k
    | SSet (x,off,t,y,k) -> set_scalar vars.(x) off t vars.(y); body k
    | Case (x,tags,bodies,default) ->
        let tag = tag f.name vars.(x) in
        let rec choose i =
          if i = Array.length tags then
            (match default with Some k -> k | None -> fail "%s: missing IR branch" f.name)
          else if tags.(i) = tag then bodies.(i) else choose (i+1) in
        body (choose 0)
    | Clear _ -> assert false
    | Ret x -> arg x
    | Tail (Call (g,ys)) -> invoke m g (values ys)
    | Tail (Apply (x,ys)) -> apply m vars.(x) (values ys)
    | Tail e -> expr e
    | Unreachable -> fail "%s: reached unreachable code" f.name in
  body code

(* Module initialization, as a compiled program does it: the imports
   first, then each [builtin_init] and [init] entry of the module in
   declaration order. An entry with an initializer function gives the
   declaration the function's result; an entry without one is an IO
   action run for its effect. Each module runs once. At startup, before
   main, IO.initializing is true. *)
and initialize_module m ~startup root =
  let p = m.program in
  let fail_with action e =
    let text = match e with
      | Obj _ -> (try (match invoke m (lookup m "IO.Error.toString") [e] with Str s -> s | _ -> "?")
                  with _ -> "?")
      | _ -> "?" in
    fail "initializer %s failed: %s" action text in
  let rec start name =
    if not (Hashtbl.mem p.started name) then begin
      Hashtbl.replace p.started name ();
      Option.iter (fun (md:Ir.t) ->
        List.iter start md.imports;
        List.iter (fun (decl,init) ->
          let action = Option.value init ~default:decl in
          match invoke m (lookup m action) [unit] with
          | Obj {tag=0;fields=[|v|];_} ->
              if init <> None then begin
                Mutex.protect p.values_lock (fun () -> Hashtbl.replace p.initialized decl v);
                (match Hashtbl.find_opt m.fns decl with
                 | Some f -> f.state <- Constant v
                 | None -> ())
              end
          | Obj {tag=1;fields=[|e|];_} -> fail_with action e
          | v -> fail "initializer %s returned a %s" action (kind v)) md.inits)
        (Hashtbl.find_opt p.modules name)
    end in
  Mutex.protect p.init_lock (fun () ->
    if startup then Atomic.set Ir_os.initializing true;
    Fun.protect ~finally:(fun () -> if startup then Atomic.set Ir_os.initializing false)
      (fun () -> start root))

let call m name args = invoke m (lookup m name) args

let initialize m root = initialize_module m ~startup:true root
