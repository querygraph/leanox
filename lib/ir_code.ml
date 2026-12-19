(* A machine resolves each function once: names become direct references,
   reference counting disappears, each jump points at its join point's
   code and literals become values. Resolution is lazy and private to the machine,
   so the shared program stays immutable. *)
open Ir_value

type fn = {
  name : string;
  symbol : Ir_symbol.t;
  mutable decl : Ir.decl option;
  mutable state : state;
}
and state =
  | Pending
  | Code of code Ir_frame.layout
  | Constant of value
  | Extern of (value list -> value)
and code =
  | Let of int * expr * code
  | Jump of Ir_moves.t * code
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
(* Only the call site belongs to this machine. A closure passed to
   another domain must resolve its name in that domain's machine. *)
and application = { slot : int; args : Ir.arg array; mutable target : fn or_null }
and expr =
  | Value of value
  | Call of fn * Ir.arg array
  | Unary of (value -> value) * Ir.arg
  | Binary of (value -> value -> value) * Ir.arg * Ir.arg
  | Ternary of (value -> value -> value -> value) * Ir.arg * Ir.arg * Ir.arg
  | Partial of fn * int * Ir.arg array
  | Apply of application
  (* [fresh]: a constructor, not a reuse, so it counts a heartbeat. *)
  | Make of { tag : int; words : int; fields : Ir.arg array; fresh : bool }
  | Field of int * int
  | Scalar of int * Ir.ty * int
  | Copy of int

let relevant (p:Ir.param) = match p.ty with Erased | Void -> false | _ -> true

(* Specialize a known extern at the call site. Erased parameters
   disappear once here. Unresolved names, overrides and mismatched
   arities keep the general call path and its diagnostics. *)
let direct_call ~compiled f args =
  let general () = Call (f,args) in
  match f.decl,f.state with
  | _,Constant _ -> general ()
  | Some {code=None;params;_},_ when Iarray.length params = Array.length args
                                     && not (compiled f.name) ->
      (match Ir_runtime.primitive f.name with
       | None -> general ()
       | Some op ->
           let kept = List.filteri (fun i _ -> relevant (Iarray.get params i)) (Array.to_list args) in
           match op,kept with
           | Ir_primitive.Unary run,[x] -> Unary (run,x)
           | Binary run,[x;y] -> Binary (run,x,y)
           | Ternary run,[x;y;z] -> Ternary (run,x,y,z)
           | _ -> general ())
  | _ -> general ()

(* Variables live in frame slots by lexical depth: a variable bound at
   depth n takes slot n, the branches of a case reuse the same slots,
   and a join point's body starts after its parameters. Lean numbers
   variables across the whole declaration, so a frame sized by the
   numbers would be mostly empty. *)
module Slots = Map.Make (Int)
type join = { base : int; count : int; body : code }
type scope = { slots : int Slots.t; depth : int; joins : (int * join) list }

let resolve ~lookup ~arity ~compiled (d:Ir.decl) body =
  let top = ref 0 in
  let bind sc x =
    let slot = sc.depth in
    if slot + 1 > !top then top := slot + 1;
    slot,{sc with slots = Slots.add x slot sc.slots; depth = slot + 1} in
  let binds sc ps =
    Iarray.fold_left (fun sc (p:Ir.param) -> snd (bind sc p.x)) sc ps in
  let var sc x = match Slots.find_opt x sc.slots with
    | Some slot -> slot
    | None -> fail "%s: variable x_%d out of scope" d.id x in
  let arg sc = function
    | Ir.Var x -> Ir.Var (var sc x)
    | Irrelevant -> Irrelevant in
  let args sc ys = Array.init (Iarray.length ys) (fun i -> arg sc (Iarray.get ys i)) in
  let make sc (c:Ir.ctor) ys ~fresh =
    let fields = args sc ys and words = Ir.scalar_words c in
    if c.size = 0 && words = 0 then Value (of_int c.cidx)
    else Make {tag=c.cidx;words;fields;fresh} in
  let expr sc (t:Ir.ty) = function
    | Ir.Num n -> Value (of_z n)
    | Ir.Str s -> Value (of_string s)
    | Fap (f,ys) -> direct_call ~compiled (lookup f) (args sc ys)
    | Pap (f,ys) -> let f = lookup f in Partial (f,arity f,args sc ys)
    | Ap (x,ys) -> Apply {slot=var sc x;args=args sc ys;target=Null}
    | Ctor (c,ys) -> make sc c ys ~fresh:true
    | Reuse (_,c,_,ys) -> make sc c ys ~fresh:false
    | Proj (i,x) -> Field (i,var sc x)
    | UProj (i,x) -> Scalar (Ir.scalar_byte_offset i 0,USize,var sc x)
    | SProj (n,off,x) -> Scalar (Ir.scalar_byte_offset n off,t,var sc x)
    | Box (ty,x) when needs_box ty -> Unary (box ty,Ir.Var (var sc x))
    | Unbox x when needs_box t -> Scalar (0,t,var sc x)
    | Box (_,x) | Unbox x -> Copy (var sc x)
    (* Every value counts as shared, so a reset never yields a cell. *)
    | IsShared _ -> Value (of_bool true)
    | Reset _ -> Value unit in
  let rec code sc = function
    | Ir.Let (x,t,e,k) when Ir.tail_call x e k -> Tail (expr sc t e)
    | Ir.Let (x,t,e,k) ->
        let e = expr sc t e in
        let slot,sc = bind sc x in
        Let (slot,e,code sc k)
    | Join (j,ps,v,k) ->
        let join = {base=sc.depth;count=Iarray.length ps;body=code (binds sc ps) v} in
        (* The continuation's variables are dead once it jumps, and a
           jump reads its arguments before it sets the parameters. *)
        code {sc with joins = (j,join)::sc.joins} k
    | Jump (j,ys) ->
        (match List.assoc_opt j sc.joins with
         | Some join when join.count = Iarray.length ys ->
             Jump (Ir_moves.plan ~base:join.base (args sc ys),join.body)
         | Some _ -> fail "%s: jump to join point %d has wrong arity" d.id j
         | None -> fail "%s: jump to join point %d out of scope" d.id j)
    | Set (x,i,y,k) -> Set (var sc x,i,arg sc y,code sc k)
    | SetTag (x,c,k) -> SetTag (var sc x,c,code sc k)
    | USet (x,i,y,k) -> SSet (var sc x,Ir.scalar_byte_offset i 0,USize,var sc y,code sc k)
    | SSet (x,n,off,y,t,k) -> SSet (var sc x,Ir.scalar_byte_offset n off,t,var sc y,code sc k)
    | Inc (_,_,k) -> code sc k
    | Dec (x,_,k) | Del (x,k) -> Clear (var sc x,code sc k)
    | Case (_,x,_,alts) ->
        let tags = ref [] and bodies = ref [] and default = ref None in
        Iarray.iter (function
          | Ir.Alt (c,k) -> tags := c.cidx :: !tags; bodies := code sc k :: !bodies
          | Default k -> default := Some (code sc k)) alts;
        Case (var sc x,Array.of_list (List.rev !tags),Array.of_list (List.rev !bodies),!default)
    | Ret x -> Ret (arg sc x)
    | Unreachable -> Unreachable in
  let sc = binds {slots = Slots.empty; depth = 0; joins = []} d.params in
  let body = code sc body in
  {Ir_frame.size=max 1 !top;arity=sc.depth;body}
