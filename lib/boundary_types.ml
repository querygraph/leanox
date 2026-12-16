(* Emit each public type once, in dependency order, with its private codec. *)
open Printf

(* Emit only ASCII identifier characters. The prefix also keeps OCaml
   keywords, generated globals and runtime helpers out of the way. *)
let leaf name =
  let leaf = match String.rindex_opt name '.' with
    | None -> name
    | Some i -> String.sub name (i+1) (String.length name-i-1) in
  if leaf = "" || not (String.for_all (function
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false) leaf)
  then failwith ("expected an ASCII identifier for OCaml entry " ^ name);
  leaf

type t = { names : (string,string) Hashtbl.t; mutable bindings : (string * string) list }

let create () = {names=Hashtbl.create 8;bindings=[]}
let contents t = List.split (List.rev t.bindings)

let identifiers name =
  let id = "lean_" ^ String.uncapitalize_ascii (leaf name) in
  id,"codec_" ^ id

let parameter i = sprintf "'a%d" i,sprintf "param%d" i

let applied_type id = function
  | [] -> id
  | [ty] -> ty ^ " " ^ id
  | ts -> sprintf "(%s) %s" (String.concat ", " ts) id

let apply (id,codec) args =
  let ts,fs = List.split args in
  applied_type id ts, "(" ^ String.concat " " (codec::fs) ^ ")"

let family_ref name arity =
  let id,codec = identifiers name in
  applied_type id (List.init arity (fun i -> fst (parameter i))),codec

(* Tie the recursive knot once per set of argument codecs. Children
   refer directly to the local records, without calling the factory. *)
let factory params codecs body =
  let bind = String.concat " " (List.map (fun (ty,f) -> sprintf "(%s : %s codec)" f ty) params) in
  match codecs with
  | [codec] -> sprintf "let %s %s =\n%s in\n%s" codec bind body codec
  | first::_ ->
      let make = "make_" ^ first in
      let args = String.concat " " (List.map snd params) in
      let project codec =
        let pat = List.map (fun f -> if f=codec then "result" else "_") codecs in
        sprintf "let %s %s = let %s = %s %s in result" codec args (String.concat ", " pat) make args in
      sprintf "let %s %s =\n%s in\n%s\n%s" make bind body
        (String.concat ", " codecs) (String.concat "\n" (List.map project codecs))
  | [] -> assert false

let reserve t name id =
  match Hashtbl.find_opt t.names id with
  | Some other when other <> name -> failwith ("duplicate OCaml type " ^ id)
  | Some _ -> false
  | None -> Hashtbl.add t.names id name; true

(* Reserve the whole family before emitting dependencies. The order
   comes from Lean, independent of which member the client uses first. *)
let register t ~arity ~recursive name members describe =
  let id,codec = identifiers name in
  if reserve t name id then begin
    List.iter (fun (other,_) ->
      if other <> name then ignore (reserve t other (fst (identifiers other)))) members;
    let emit (member,fields) =
      let id,codec = family_ref member arity in
      let shape,into,out = describe member fields in
      sprintf "%s = %s" id shape,
      sprintf "%s : %s codec = { into = (%s); out = (function %s | _ -> failwith %S) }"
        codec id into out ("expected " ^ member) in
    let decls,codecs = List.split (List.map emit members) in
    let group prefix parts = prefix ^ String.concat "\nand " parts in
    let body = group (if recursive then "let rec " else "let ") codecs in
    let code = if arity=0 then body else
      let names = List.map (fun (member,_) -> snd (identifiers member)) members in
      factory (List.init arity parameter) names body in
    t.bindings <- (group "type " decls,code)::t.bindings
  end;
  id,codec

let join sep f xs = String.concat sep (List.map f xs)

let variant ~prefix ctors =
  let tag c =
    let tag = String.capitalize_ascii (prefix ^ leaf c) in
    if tag.[0] < 'A' || tag.[0] > 'Z' then failwith ("invalid constructor " ^ c);
    tag in
  let ctors = List.map (fun (c,fields) -> c,tag c,fields) ctors in
  let tags = List.map (fun (_,name,_) -> name) ctors in
  if List.length (List.sort_uniq String.compare tags) <> List.length tags then
    failwith "duplicate OCaml constructor";
  let shape (_,name,fields) = match fields with
    | [] -> name
    | _ -> name ^ " of " ^ join " * " fst fields in
  let cases (c,name,fields) =
    let vars = List.mapi (fun i _ -> sprintf "x%d" i) fields in
    let public = function
      | [] -> name
      | xs -> sprintf "%s (%s)" name (String.concat ", " xs) in
    let ctor = sprintf "C (%S,[: " c in
    let internal xs = ctor ^ String.concat "; " xs ^ " :])" in
    let convert dir = List.map2 (fun (_,f) x -> sprintf "%s.%s %s" f dir x) fields vars in
    sprintf "| %s -> %s" (public vars) (internal (convert "into")),
    sprintf "| %s -> %s" (internal vars) (public (convert "out")) in
  let write,read = List.split (List.map cases ctors) in
  join " | " shape ctors, "function " ^ String.concat " " write, String.concat " " read

let record ctor fields =
  let fields = List.map (fun (name,ty) -> "lean_" ^ leaf name,ty) fields in
  let field (label,(ty,_)) = sprintf "%s : %s" label ty in
  let write (label,(_,codec)) = sprintf "%s.into x.%s" codec label in
  let read (label,(_,codec)) = sprintf "%s = %s.out %s" label codec label in
  sprintf "{ %s }" (join "; " field fields),
  sprintf "fun x -> C (%S,[: %s :])" ctor (join "; " write fields),
  sprintf "| C (%S,[: %s :]) -> { %s }" ctor (join "; " fst fields) (join "; " read fields)
