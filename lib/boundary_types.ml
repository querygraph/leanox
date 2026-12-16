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

let register ?(recursive=false) t name describe =
  let id,codec = identifiers name in
  (match Hashtbl.find_opt t.names id with
   | Some other when other <> name -> failwith ("duplicate OCaml type " ^ id)
   | Some _ -> ()
   | None ->
       Hashtbl.add t.names id name;
       let shape,into,out = describe () in
       let decl = sprintf "type %s = %s" id shape in
       let adapter = sprintf
         "let %s%s : %s codec = { into = (%s); out = (function %s | _ -> failwith %S) }"
         (if recursive then "rec " else "") codec id into out ("expected " ^ name) in
       t.bindings <- (decl,adapter)::t.bindings);
  id,codec

let join sep f xs = String.concat sep (List.map f xs)

let variant ctors =
  let tag c =
    let tag = String.capitalize_ascii (leaf c) in
    if tag.[0] < 'A' || tag.[0] > 'Z' then failwith ("invalid constructor " ^ c);
    tag in
  let tags = List.map (fun (c,_) -> tag c) ctors in
  if List.length (List.sort_uniq String.compare tags) <> List.length tags then
    failwith "duplicate OCaml constructor";
  let shape (c,fields) = match fields with
    | [] -> tag c
    | _ -> tag c ^ " of " ^ join " * " fst fields in
  let cases (c,fields) =
    let vars = List.mapi (fun i _ -> sprintf "x%d" i) fields in
    let public = function
      | [] -> tag c
      | xs -> sprintf "%s (%s)" (tag c) (String.concat ", " xs) in
    let internal xs = sprintf "C (%S,[: %s :])" c (String.concat "; " xs) in
    let convert dir = List.map2 (fun (_,f) x -> sprintf "%s.%s %s" f dir x) fields vars in
    sprintf "| %s -> %s" (public vars) (internal (convert "into")),
    sprintf "| %s -> %s" (internal vars) (public (convert "out")) in
  let write,read = List.split (List.map cases ctors) in
  join " | " shape ctors, "function " ^ String.concat " " write, String.concat " " read

let record ctor fields =
  let label name = "lean_" ^ leaf name in
  let field (name,(ty,_)) = sprintf "%s : %s" (label name) ty in
  let write (name,(_,codec)) = sprintf "%s.into x.%s" codec (label name) in
  let read (name,(_,codec)) = sprintf "%s = %s.out %s" (label name) codec (label name) in
  sprintf "{ %s }" (join "; " field fields),
  sprintf "fun x -> C (%S,[: %s :])" ctor (join "; " write fields),
  sprintf "| C (%S,[: %s :]) -> { %s }" ctor
    (join "; " (fun (name,_) -> label name) fields) (join "; " read fields)
