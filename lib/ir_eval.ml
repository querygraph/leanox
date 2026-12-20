(* Evaluator for decoded Lean IR. A program is the immutable union of
   the modules' declarations. Any number of machines can run over one
   program on separate domains. Each machine owns its step budget and its
   cache of evaluated constants. *)
open Ir_value
open Ir_code
module Frame = Ir_frame

module Functions = Hashtbl.Make (String)

type program = {
  (* Installed after linking and before any domain starts executing. *)
  compiled : (string,machine -> value list -> value) Hashtbl.t;
  (* Declarations by name, decoded once when first asked for. *)
  decls : Ir_index.t;
  (* C symbol to the Lean definition exported under it. *)
  exported : (string,string) Hashtbl.t;
  (* Modules by name. *)
  modules : (string,Ir.t) Hashtbl.t;
  plugins : Ir_dynlib.plugins;
  (* Initializers publish values before returning to the importing code. *)
  initialized : (string,value) Hashtbl.t;
  started : (string,unit) Hashtbl.t;
  (* A module can be initialized while the program runs, from any
     domain: init_lock serializes initializations, values_lock guards
     the table of values that machines read. *)
  init_lock : Ir_sync.recursive;
  values_lock : Mutex.t;
  (* Declarations compiled while the program runs (the front end's, for
     evalConst), added once and never replaced. *)
  defined : (string,Ir.decl) Hashtbl.t;
  defined_lock : Mutex.t;
}

and machine = {
  program : program;
  fns : fn Functions.t;
  (* The same functions by symbol number (Ir_symbol), for closures;
     unresolved where not yet looked up. *)
  mutable by_symbol : fn array;
  mutable fuel : int;
  (* Call sites of compiled code, by site number: each resolved once per
     machine, as the interpreter resolves its own call sites. *)
  mutable sites : fn array;
  (* Heartbeats (Ir_heartbeat) of the domain that made the machine: a
     machine runs only there. *)
  beats : int ref;
  (* This machine's context, made once on first use, for native ports
     that compiled code calls directly (Native_ports). *)
  mutable ctx : context option;
}

(* Index the immutable program once, after parallel discovery. *)
let index ~plugins modules : program =
  let decls = Ir_index.build modules and exported = Hashtbl.create 256 in
  let by_name = Hashtbl.create 1024 in
  Iarray.iter (fun (m:Ir.t) ->
    Hashtbl.replace by_name m.module_name m;
    List.iter (fun (symbol,name) -> Hashtbl.replace exported symbol name) m.exports) modules;
  let linked name = match Hashtbl.find_opt by_name name with
    | None -> false
    | Some md -> Sys.file_exists (Filename.remove_extension md.path ^ ".olean") in
  let plugins = Ir_dynlib.plugins ~linked plugins in
  {decls;exported;modules=by_name;plugins;compiled=Hashtbl.create 1;
   initialized=Hashtbl.create 256;started=Hashtbl.create 256;
   init_lock=Ir_sync.recursive_mutex ();values_lock=Mutex.create ();
   defined=Hashtbl.create 64;defined_lock=Mutex.create ()}

let link ?(dirs=[]) ?(plugins=[]) ~jobs paths =
  let paths = Iarray.of_list paths in
  let modules = Parallel.init ~jobs ~grain:8 (Iarray.length paths) (fun i ->
    fst (Ir.load ~dirs (Iarray.get paths i))) in
  index ~plugins modules

let link_dirs ?(plugins=[]) ?(roots=[]) ~jobs dirs =
  match roots with
  | [] -> link ~plugins ~dirs ~jobs (Ir.companions dirs)
  | _ ->
      let names = List.map (fun (_,_,name) -> name) plugins in
      index ~plugins (Ir_link.closure ~jobs ~dirs (roots @ names))

let unresolved : fn = {name="";symbol=Ir_symbol.intern "";decl=None;state=Pending}
let machine ~fuel program =
  {program;fns=Functions.create 1024;by_symbol=[||];fuel;sites=[||];beats=Ir_heartbeat.here ();ctx=None}

(* An allocation Lean counts as a heartbeat. *)
let[@inline] alloc m = incr m.beats

let register p name run = Hashtbl.replace p.compiled name run

(* An unlimited budget (max_int, as proof checking runs pass) is never
   charged: a read and a branch instead of a store, which on arm64 also
   carries a barrier, at every compiled call or interpreted instruction. *)
let[@inline always] step m =
  if m.fuel <> max_int then begin
    if m.fuel <= 0 then fail "IR step budget exhausted";
    m.fuel <- m.fuel - 1
  end

(* Each domain runs a program's tasks in a machine of its own, with no
   step budget, so the shared program stays immutable. *)
let domain_machines : (program * machine) list ref Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> ref [])
let here program =
  let machines = (Domain.DLS.get [@alert "-unsafe_multidomain"]) domain_machines in
  match List.assq_opt program !machines with
  | Some m -> m
  | None -> let m = machine ~fuel:max_int program in machines := (program,m) :: !machines; m

let initialized_value p name =
  Mutex.protect p.values_lock (fun () -> Hashtbl.find_opt p.initialized name)

let compiled_in p name = Option.map Ir.owner (Ir_index.find_opt p.decls name)
let compiled_decl p name = Option.map Ir.decode (Ir_index.find_opt p.decls name)

let find_decl p name = match compiled_decl p name with
  | Some _ as d -> d
  | None -> Mutex.protect p.defined_lock (fun () -> Hashtbl.find_opt p.defined name)

let define p (d:Ir.decl) =
  if not (Ir_index.mem p.decls d.id) then
    Mutex.protect p.defined_lock (fun () ->
      match Hashtbl.find_opt p.defined d.id with
      | None -> Hashtbl.add p.defined d.id d
      | Some old when old = d -> ()
      | Some _ -> fail "IR declaration %s compiled twice, differently" d.id)

(* Initializers publish boxed objects. Direct calls expect the result
   representation declared in the IR, while evalConst returns the box. *)
let initialized_state decl v =
  match decl with
  | Some (d:Ir.decl) -> Constant (unbox d.result v)
  | None -> Pending

let publish m name v =
  let p = m.program in
  Mutex.protect p.values_lock (fun () -> Hashtbl.replace p.initialized name v);
  match Functions.find_opt m.fns name with
  | Some f -> f.state <- initialized_state f.decl v
  | None -> ()

let lookup m name = match Functions.find m.fns name with
  | f -> f
  | exception Not_found ->
      let decl = find_decl m.program name in
      let state = match initialized_value m.program name with
        | Some v -> initialized_state decl v | None -> Pending in
      let f = {name;symbol=Ir_symbol.intern name;decl;state} in
      Functions.add m.fns name f; f

(* A closure's function: by name once per symbol, then by number. *)
let lookup_symbol m (s:Ir_symbol.t) =
  let a = m.by_symbol in
  if s.id < Array.length a && a.(s.id) != unresolved then a.(s.id)
  else begin
    let f = lookup m s.name in
    if s.id >= Array.length a then begin
      let b = Array.make (max (s.id + 1) (2 * Array.length a)) unresolved in
      Array.blit a 0 b 0 (Array.length a);
      m.by_symbol <- b
    end;
    m.by_symbol.(s.id) <- f;
    f
  end

(* A name looked up before the program defined it. *)
let decl_of m f = match f.decl with
  | Some d -> d
  | None -> match find_decl m.program f.name with
    | Some d -> f.decl <- Some d; d
    | None -> fail "unknown IR function %s" f.name

let arity m f = Iarray.length (decl_of m f).params

let resolve m =
  Ir_code.resolve ~lookup:(lookup m) ~arity:(arity m) ~compiled:(Hashtbl.mem m.program.compiled)

(* Remember the first named target at this site. Hits read the current
   function state and the closure's own captures. Other names use the
   machine table without churning the cache on alternating calls. *)
let resolve_target m site (s:Ir_symbol.t) =
  match site.target with
  | This g -> if g.symbol == s then g else lookup_symbol m s
  | Null ->
      let g = lookup_symbol m s in
      site.target <- This g;
      g

let rec invoke m f (args:value list) =
  match f.state with
  | Code c -> run m f c.body (Frame.of_list f.name c args)
  | Constant v -> v
  | Extern run -> run args
  | Pending ->
      let d = decl_of m f in
      let init = if Iarray.length d.params = 0 then initialized_value m.program f.name else None in
      (match init,d.code with
       | Some result,_ ->
           let v = unbox d.result result in
           f.state <- Constant v; v
       | None,_ when Hashtbl.mem m.program.compiled f.name ->
           let run = Hashtbl.find m.program.compiled f.name in
           if Iarray.length d.params = 0 then begin
             let v = run m [] in f.state <- Constant v; v
           end else (f.state <- Extern (run m); run m args)
       | None,Some body ->
           let c = resolve m d body in
           if c.arity = 0 then begin
             let v = run m f c.body (Frame.of_list f.name c []) in
             f.state <- Constant v; v
           end else (f.state <- Code c; invoke m f args)
       | None,None ->
           let keep = Array.map relevant (Iarray.to_array d.params) in
           let rec strip i = function
             | [] -> if i = Array.length keep then [] else fail "IR arity mismatch for %s" f.name
             | v::rest ->
                 if i >= Array.length keep then fail "IR arity mismatch for %s" f.name
                 else if keep.(i) then view v :: strip (i+1) rest else strip (i+1) rest in
           let native = Ir_runtime.resolve ~plugins:m.program.plugins f.name and context = context m in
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
  initialize = (fun target ->
    let modules = m.program.modules in
    let name = match target with
      | `Plugin name -> if Hashtbl.mem modules name then Some name else None
      | `Symbol parts -> Ir.initializer_module modules parts in
    match name with
    | None -> false
    | Some name -> initialize_module m ~startup:false name; true);
  decl = find_decl m.program;
  compiled_in = compiled_in m.program;
  define = define m.program;
  initialized = initialized_value m.program;
  set_initialized = publish m;
}

and apply m f args = match args with
  | [] -> f
  | _ ->
      let fn,arity,bound = closure_parts f in
      apply_args m fn arity bound args

and apply_args m fn arity bound args =
  let all = Iarray.fold_right List.cons bound args in
  let n = Iarray.length bound + List.length args in
  let enter args = match fn with
    | Named s -> invoke m (lookup_symbol m s) args
    | Host run -> run args in
  if n < arity then closure fn arity all
  else if n = arity then enter all
  else apply m (enter (List.take arity all)) (List.drop arity all)

and apply_frame m vars site =
  let f = vars.(site.slot) and ys = site.args in
  if Array.length ys = 0 then f else
  let fn,arity,bound = closure_parts f in
  match fn with
  | Named s when Iarray.length bound = arity - Array.length ys ->
      let g = resolve_target m site s in
      (match g.state with
       | Code c -> run m g c.body (Frame.bind s.name c bound vars ys)
       | _ -> invoke m g (Iarray.fold_right List.cons bound (Frame.values vars ys)))
  | _ -> apply_args m fn arity bound (Frame.values vars ys)

(* Pass the frame directly between expression and instruction dispatch.
   Capturing it in local closures allocates them on every function entry,
   even for a tail call. *)
and expr m vars e =
  (* Direct primitives read constructors through the region-aware
     accessors. Only leaves need a host representation here. *)
  let primitive_arg a = leaf (Frame.read vars a) in
  match e with
  | Value v -> v
  | Call (g,ys) ->
      (match g.state with
       | Code c -> run m g c.body (Frame.transfer g.name c vars ys)
       | Constant v -> v
       | Pending | Extern _ -> invoke m g (Frame.values vars ys))
  | Unary (run,a) -> run (primitive_arg a)
  | Binary (run,a,b) -> run (primitive_arg a) (primitive_arg b)
  | Ternary (run,a,b,c) -> run (primitive_arg a) (primitive_arg b) (primitive_arg c)
  | Partial (g,arity,ys) -> alloc m; closure_of_iarray (Named g.symbol) arity (Frame.capture vars ys)
  | Apply site -> apply_frame m vars site
  | Make {tag;words;fields;fresh} -> if fresh then alloc m; map_ctor tag fields ~words (Frame.read vars)
  | Field (i,x) -> field vars.(x) i
  | Scalar (off,t,x) -> scalar vars.(x) off t
  | Copy x -> vars.(x)

and[@loop] run m f code vars = match code with
  (* Clearing a dead slot is not a step of the program. *)
  | Clear (x,k) -> vars.(x) <- unit; run m f k vars
  | _ ->
    step m;
    match code with
    | Let (x,e,k) ->
        (* Keep expression dispatch in the binding loop. Tail calls
           enter the same evaluator directly, with no result to store. *)
        vars.(x) <- (expr [@inlined always]) m vars e;
        run m f k vars
    | Jump (moves,k) ->
        Ir_moves.apply vars moves;
        run m f k vars
    | Set (x,i,y,k) -> set_field vars.(x) i (Frame.read vars y); run m f k vars
    | SetTag (x,c,k) -> set_tag vars.(x) c; run m f k vars
    | SSet (x,off,t,y,k) -> set_scalar vars.(x) off t vars.(y); run m f k vars
    | Case (x,tags,bodies,default) ->
        let tag = tag vars.(x) in
        let rec choose i =
          if i = Array.length tags then
            (match default with Some k -> k | None -> fail "%s: missing IR branch" f.name)
          else if tags.(i) = tag then bodies.(i) else choose (i+1) in
        run m f (choose 0) vars
    | Clear _ -> assert false
    | Ret x -> Frame.read vars x
    | Tail e -> expr m vars e
    | Unreachable -> fail "%s: reached unreachable code" f.name

(* Module initialization, as a compiled program does it: the imports
   first, then each [builtin_init] and [init] entry of the module in
   declaration order. An entry with an initializer function gives the
   declaration the function's result; an entry without one is an IO
   action run for its effect. Each module runs once. At startup, before
   main, IO.initializing is true. *)
and initialize_module m ~startup root =
  let p = m.program in
  let fail_with action e =
    if not startup then raise (Ir_os.Lean_error e);
    let text =
      if not (is_ctor e) then "?"
      else try to_string (invoke m (lookup m "IO.Error.toString") [e]) with _ -> "?" in
    fail "initializer %s failed: %s" action text in
  let run ~decl ~action ~stores =
    (* EStateM.Result: ok (tag 0) or error (tag 1). *)
    let r = invoke m (lookup m action) [unit] in
    match if is_ctor r then tag r else -1 with
    | 0 ->
        if stores then publish m decl (field r 0)
    | 1 -> fail_with action (field r 0)
    | _ -> fail "initializer %s returned a %s" action (kind r) in
  (* A plugin can load another plugin inside an initializer. Only the
     same task may reenter. [started] breaks recursive imports. *)
  Ir_sync.protect_recursive p.init_lock (fun () ->
    if startup then Atomic.set Ir_os.initializing true;
    Fun.protect ~finally:(fun () -> if startup then Atomic.set Ir_os.initializing false)
      (fun () -> Ir.iter_initializers ~modules:p.modules ~started:p.started root run))

let call m name args = invoke m (lookup m name) args

(* A call from compiled code to a function it does not define. Generated
   units create their sites once, when they are linked. *)
type site = { id : int; target : string }
(* The context a native port receives from compiled code. *)
let ctx m = match m.ctx with
  | Some c -> c
  | None -> let c = context m in m.ctx <- Some c; c

let sites = Atomic.make 0
let site target = { id = Atomic.fetch_and_add sites 1; target }

let site_fn m s =
  let a = m.sites in
  if s.id < Array.length a && a.(s.id) != unresolved then a.(s.id)
  else begin
    let a = if s.id < Array.length a then a else begin
      let b = Array.make (max (s.id + 1) (2 * Array.length a)) unresolved in
      Array.blit a 0 b 0 (Array.length a); m.sites <- b; b end in
    let f = lookup m s.target in
    a.(s.id) <- f; f
  end

let call_site m s args = invoke m (site_fn m s) args

let initialize m root = initialize_module m ~startup:true root
