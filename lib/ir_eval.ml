(* Evaluator for decoded Lean IR. A program is the immutable union of
   the modules' declarations. Any number of machines can run over one
   program on separate domains. Each machine owns its step budget and its
   cache of evaluated constants. *)
open Ir_value
open Ir_code
module Frame = Ir_frame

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

let resolve m =
  Ir_code.resolve ~lookup:(lookup m) ~arity:(arity m) ~compiled:(Hashtbl.mem compiled)

let rec invoke m f (args:value list) =
  match f.state with
  | Code c -> run m f c.body (Frame.of_list f.name c args)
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
       | Some body ->
           let c = resolve m d body in
           if c.arity = 0 then begin
             let v = run m f c.body (Frame.of_list f.name c []) in
             f.state <- Constant v; v
           end else (f.state <- Code c; invoke m f args)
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

and apply m f args = match args with
  | [] -> f
  | _ ->
      let fn,arity,bound = to_closure f in
      let all = bound @ args in
      let n = List.length all in
      let enter args = match fn with
        | Named name -> invoke m (lookup m name) args
        | Host run -> run args in
      if n < arity then closure fn arity all
      else if n = arity then enter all
      else
        let now = List.filteri (fun i _ -> i < arity) all
        and later = List.filteri (fun i _ -> i >= arity) all in
        apply m (enter now) later

(* Pass the frame directly between expression and instruction dispatch.
   Capturing it in local closures allocates them on every function entry,
   even for a tail call. *)
and expr m vars e =
  let primitive_arg a = view (Frame.read vars a) in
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
  | Partial (g,arity,ys) -> closure (Named g.name) arity (Frame.values vars ys)
  | Apply (x,ys) -> apply m vars.(x) (Frame.values vars ys)
  | Make {tag;words;fields} -> map_ctor tag fields ~words (Frame.read vars)
  | Field (i,x) -> field vars.(x) i
  | Scalar (off,t,x) -> scalar vars.(x) off t
  | Copy x -> vars.(x)

and[@loop] run m f code vars = match code with
  (* Clearing a dead slot is not a step of the program. *)
  | Clear (x,k) -> vars.(x) <- unit; run m f k vars
  | _ ->
    if m.fuel <= 0 then fail "IR step budget exhausted";
    m.fuel <- m.fuel - 1;
    match code with
    | Let (x,e,k) -> vars.(x) <- expr m vars e; run m f k vars
    | Jump (j,ys) ->
        (* Read every argument before assigning any parameter. *)
        let vs = Frame.operands vars ys in
        Array.iteri (fun i v -> vars.(j.base+i) <- v) vs;
        run m f j.body vars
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
    let text =
      if not (is_ctor e) then "?"
      else try to_string (invoke m (lookup m "IO.Error.toString") [e]) with _ -> "?" in
    fail "initializer %s failed: %s" action text in
  let rec start name =
    if not (Hashtbl.mem p.started name) then begin
      Hashtbl.replace p.started name ();
      Option.iter (fun (md:Ir.t) ->
        List.iter start md.imports;
        List.iter (fun (decl,init) ->
          let action = Option.value init ~default:decl in
          (* EStateM.Result: ok (tag 0) or error (tag 1). *)
          let r = invoke m (lookup m action) [unit] in
          match if is_ctor r then tag r else -1 with
          | 0 ->
              let v = field r 0 in
              if init <> None then begin
                Mutex.protect p.values_lock (fun () -> Hashtbl.replace p.initialized decl v);
                (match Hashtbl.find_opt m.fns decl with
                 | Some f -> f.state <- Constant v
                 | None -> ())
              end
          | 1 -> fail_with action (field r 0)
          | _ -> fail "initializer %s returned a %s" action (kind r)) md.inits)
        (Hashtbl.find_opt p.modules name)
    end in
  Mutex.protect p.init_lock (fun () ->
    if startup then Atomic.set Ir_os.initializing true;
    Fun.protect ~finally:(fun () -> if startup then Atomic.set Ir_os.initializing false)
      (fun () -> start root))

let call m name args = invoke m (lookup m name) args

let initialize m root = initialize_module m ~startup:true root
