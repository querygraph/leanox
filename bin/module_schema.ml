(* Vermod's public schema. Mutual families appear once, with ordered
   constructors. References carry their actual parameters. *)
open Leanox
open Emit

let encode bounded entries =
  let families = ref Env.Names.empty in
  let named n args = obj ["Named",`List [str n;`List args]] in
  let param i = obj ["Parameter",num i] in
  let rec schema : Lower.input -> Yojson.Basic.t = function
    | Natural -> str "Nat" | Boolean -> str "Bool" | StringArg -> str "String"
    | CharArg -> str "Char" | NameArg -> str "Name" | TypeBinder -> str "TypeSlot"
    | ListArg a -> obj ["List",schema a] | ArrayArg a -> obj ["Array",schema a]
    | OptionArg a -> obj ["Option",schema a] | Parameter i -> param i
    | Pair (a,b) -> obj ["Pair",array schema [a;b]]
    | Arrow (a,b) -> obj ["Arrow",array schema [a;b]]
    | FamilyRef (n,count) -> named n (List.init count param)
    | Applied (Named {name;arity;members;_},args) ->
        family name arity members; named name (List.map schema args)
    | Named {name;arity;members;_} -> family name arity members; named name []
    | Applied _ | Enum _ -> failwith "unexpected library schema"
  and family name arity members =
    if not (Env.Names.mem name !families) then begin
      let names = array (fun (n,_) -> str n) members in
      let ctor (n,fields) = obj ["name",str n;"fields",array schema fields] in
      List.iter (fun (n,(shape:Lower.shape)) ->
        let labels,ctors = match shape with
          | Variant cs -> `Null,cs
          | Record (c,fields) -> array (fun (label,_) -> str label) fields,[c,List.map snd fields] in
        let item = obj ["members",names;"parameters",num arity;"labels",labels;
                        "constructors",array ctor ctors] in
        families := Env.Names.add n item !families) members
    end in
  let entry (n,args,result) =
    let ty = if List.mem n bounded then fun _ -> str "MachineNat" else schema in
    obj ["name",str n;"args",array ty args;"result",ty result] in
  let entries = array entry entries in
  obj ["entries",entries;"families",obj (Env.Names.bindings !families)]
