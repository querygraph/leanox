open Leanox
open Olean_extensions

let name = function
  | `List parts -> String.concat "." (List.map (function
      | `String s -> Env.name_part s
      | `Int i -> string_of_int i
      | _ -> failwith "invalid component") parts)
  | _ -> failwith "invalid name"

let positions = function
  | `List xs -> List.map (function `Int i -> i | _ -> failwith "expected index") xs
  | _ -> failwith "expected positions"

let discr_key = function
  | `String "star" -> Env.Star
  | `String "other" -> Env.Other
  | `String "arrow" -> Env.Arrow
  | `List [`String "nat";`String n] -> Env.LitNat (Z.of_string n)
  | `List [`String "str";`String s] -> Env.LitStr s
  | `List [`String "fvar";n;`Int a] -> Env.FVarKey (name n,a)
  | `List [`String "const";n;`Int a] -> Env.ConstKey (name n,a)
  | `List [`String "proj";n;`Int i;`Int a] -> Env.ProjKey (name n,i,a)
  | _ -> failwith "invalid discrimination key"

let read s = match Yojson.Basic.from_string s with
  | `List [`String "unfold";n;`Null] -> Simp (name n,Env.SimpUnfold)
  | `List [`String "simp";n;`List [origin;`Int priority;`Bool post;`Bool perm;`Bool inv;`List keys]] ->
      Simp (name n,Env.SimpTheorem {origin=name origin;priority;post;perm;inv;keys=List.map discr_key keys})
  | `List [`String "inline";n;`Int k] -> Inlining (name n,Env.inline_attr k)
  | `List [`String "match_pattern";n;`Null] -> MatchPattern (name n)
  | `List [`String "protected";n;`Null] -> Protected (name n)
  | `List [`String "alias";n;target] -> Alias (name n,name target)
  | `List [`String "class";n;`List [xs;us]] -> Class (name n,positions xs,positions us)
  | `List [`String "structure";n;`List [`List fields;`List parents]] ->
      let parent = function
        | `List [s;`List [p;`Bool subobject]] ->
            Env.{structure_name=name s;projection=name p;subobject}
        | _ -> failwith "invalid structure parent" in
      Structure (name n,{fields=List.map name fields;parents=List.map parent parents})
  | `List [`String "instance";n;`List [`Int p;order]] -> Instance (name n,p,positions order)
  | _ -> failwith "invalid extension entry"

let tag = function
  | Simp (_,SimpUnfold) -> "unfold"
  | Simp (_,SimpTheorem k) -> Printf.sprintf "simp %s %b %b" k.origin k.post k.inv
  | Inlining _ -> "inline" | MatchPattern _ -> "match_pattern" | Protected _ -> "protected" | Alias (n,_) -> "alias " ^ n | Class _ -> "class" | Structure _ -> "structure" | Instance _ -> "instance"
(* A module containing only exports has no constants to replay.
   Compare the actual registrations on both sides of the boundary. *)
let compare_names ~mode output installed =
  let read file = module_entries (Unix.realpath file) in
  let header,ours,visible = read output and expected,theirs,reference = read installed in
  if header<>expected then failwith "different module imports";
  let names src = List.filter (function
    | Alias _ -> true | Protected _ | MatchPattern _ -> mode<>"--aliases"
    | Instance _ -> mode="--names-instances" | _ -> false)
      src |> List.sort_uniq compare in
  let check label x y =
    let a = names x and b = names y in
    let report side entries = List.iter (fun e ->
      Printf.eprintf "%s %s %s %s\n" label side (tag e) (key e)) entries in
    if a<>b then begin
      report "extra" (List.filter (fun e -> not (List.mem e b)) a);
      report "missing" (List.filter (fun e -> not (List.mem e a)) b);
      failwith (label ^ " name registration mismatch")
    end;
    Printf.printf "%d %s name registrations agree with the installed module\n%!" (List.length a) label in
  check "private" ours theirs;
  check "public" visible reference

let () = if Array.length Sys.argv=4 && List.mem Sys.argv.(1) ["--names";"--aliases";"--names-instances"] then
    compare_names ~mode:Sys.argv.(1) Sys.argv.(2) Sys.argv.(3)
  else
  let path = Unix.realpath Sys.argv.(1) in
  let graph = Olean.closure ~jobs:8 ~dirs:(Olean.search_path path []) [path] in
  let actual = Hashtbl.create 4096 and expected = Hashtbl.create 4096 in
  let insert table e = Hashtbl.replace table (tag e,key e) e in
  Iarray.iter (List.iter (insert actual)) (collect ~jobs:8 graph);
  In_channel.with_open_bin Sys.argv.(2) (fun ic ->
    In_channel.input_lines ic |> List.iter (fun line -> insert expected (read line)));
  let errors = ref 0 in
  let compare left right msg =
    Hashtbl.iter (fun ((kind,n) as k) e ->
      if Hashtbl.find_opt right k <> Some e then begin
        incr errors;
        if !errors < 20 then Printf.eprintf "%s: %s %s\n" msg kind n
      end) left in
  compare expected actual "missing or different";
  compare actual expected "extra or different";
  Printf.printf "%d decoded entries, %d reference entries, %d discrepancies\n%!"
    (Hashtbl.length actual) (Hashtbl.length expected) !errors;
  if !errors <> 0 then exit 1
