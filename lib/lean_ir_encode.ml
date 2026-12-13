(* Lean 4.36 IR.Basic and LCNF.Basic. Object layouts follow the inverse
   of slean-ir/src/decode.rs. All helper names enter extraConstNames. *)
open Compact_write
open Lean_ir
open Lean_layout

let encode e (fn:fn) =
  let h = e.Olean_encode.heap in
  let obj = ctor h and n = Olean_encode.name e in
  let arg = function 0 -> box 1 | x -> obj 0 [box x] in
  let args xs = array h (List.map arg xs) in
  let info c = obj 0 [n c.name;box c.index;box c.size;box 0;box 0] in
  let expr = function
    | Num z -> obj 11 [obj 0 [nat h z]]
    | Str s -> obj 11 [obj 1 [string h s]]
    | Test (x,y) -> obj 6 [n "Nat.beq";args [x;y]]
    | Apply (x,xs) -> obj 8 [box x;args xs]
    | Direct (id,xs,_) -> obj 6 [n id;args xs]
    | Partial (id,xs) -> obj 7 [n id;args xs]
    | Make (c,xs) -> obj 0 [info c;args xs]
    | Project (i,x) -> obj 3 [box i;box x] in
  let tobj = box 8 and u8 = box 1 in
  let rec body = function
    | Let (x,op,rest) ->
        let ty = match op with Test _ -> u8 | _ -> tobj in
        obj 0 [box x;ty;expr op;body rest]
    | Refcount (x,d,rest) ->
        obj (if d>0 then 6 else 7) [box x;box (abs d);body rest] ~extra:"\001\000"
    | Case (s,x,scalar,alts) ->
        let alt (c,b) = obj 0 [info c;body b] in
        obj 9 [n s;box x;(if scalar then u8 else tobj);array h (List.map alt alts)]
    | Return x -> obj 10 [arg x] in
  let params = sequence fn.arity in
  let param i = obj 0 [box i;tobj] ~extra:"\000" in
  let id = n fn.id in
  let decl = obj 0 [id;array h (List.map param params);tobj;body fn.code;
                    obj 0 [box 0;box 0;box fn.max_var]] in
  let tobj = fst (Olean_encode.expr (Olean_encode.create h)
      (Term.make (Term.arena ~shared:false) (Const ("tobj",[])))) in
  let param i = obj 0 [n ("_uniq." ^ string_of_int i);n "_";tobj] ~extra:"\000" in
  let signature = obj 0 [id;box 0;tobj;array h (List.map param params)] ~extra:"\001" in
  fn.id,id,decl,signature

(* MapDeclarationExtension serializes an array sorted by Name.quickLt. *)
let layouts e families =
  let h = e.Olean_encode.heap in
  let obj = ctor h and n = Olean_encode.name e in
  let pair key value = key,obj 0 [n key;value] in
  let sorted entries =
    List.sort (fun (a,_) (b,_) -> Lean_hash.quick_compare a b) entries |> List.map snd in
  let impure = ref [] and mono = ref [] and layouts = ref [] and trivial = ref [] in
  let constant s = fst (Olean_encode.expr (Olean_encode.create h)
      (Term.make (Term.arena ~shared:false) (Const (s,[])))) in
  List.iter (fun (key,(f:family)) ->
    let info = if f.trivial then
        obj 1 [obj 0 [n (List.hd f.ctors).ctor.name;box f.params;box 0]]
      else box 0 in
    trivial := pair key info :: !trivial;
    impure := pair key (constant f.impure) :: !impure;
    mono := pair key (constant "lcErased") :: !mono;
    List.iter (fun l ->
      let c = l.ctor in
      let ty = fst (Olean_encode.expr (Olean_encode.create h)
          ~binders:l.binders ~labels:l.labels l.mono) in
      mono := pair c.name ty :: !mono;
      let info = obj 0 [n c.name;box c.index;box c.size;box 0;box 0] in
      let slot i s = obj 1 [box i;constant s] in
      let data = obj 0 [info;array h (List.mapi slot l.slots)] in
      layouts := pair c.name data :: !layouts) f.ctors) families;
  let prefix = "_private.Lean.Compiler.LCNF." in
  let imp s = prefix ^ "ToImpureType.0.Lean.Compiler.LCNF." ^ s in
  let trivial = sorted !trivial in
  [prefix ^ "MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",trivial;
   imp "impureTrivialStructureInfoExt",trivial;
   imp "impureTypeExt",sorted !impure;
   imp "ctorLayoutExt",sorted !layouts;
   "Lean.Compiler.LCNF.monoTypeExt",sorted !mono]
